import ThorFlow
namespace ThorLink
open ThorFlow ThorAccounting ThorSemantics

structure Check where
  site : Nat
  typ : Nat
  argument : Option String
  result : Words
  generic : Bool
  qualified : Bool

def Check.render (c : Check) : Ledger :=
  let label := "\" [__pure_type_site_" ++ toString c.site ++ "_" ++ toString c.typ ++ "]\""
  let val := if c.generic then "__pure_validate" else ThorProgram.validator
  let actual := match c.argument with
    | some x => (if c.qualified then ["__builtin","."] else []) ++ ["type_of","(",x,")",",","false"]
    | none => c.result ++ [",","true"]
  [⟨.generated,"check-type",[val,"("] ++ actual ++ [",","true",",","false",",","0",",",label,")",";"]⟩]

def erasePermissions : Words → Words
  | "#" :: "ro" :: more | "#" :: "mut" :: more => erasePermissions more
  | ":>" :: "#" :: d :: more => ":=" :: "#" :: d :: erasePermissions more
  | x :: more => x :: erasePermissions more
  | [] => []

def native (dst : Bool) (xs : Words) : Words :=
  if dst then (erasePermissions xs).map (fun s => if s == "fn" then "proc" else s) else xs

-- Membership in a type list is an exact, short-circuiting type test.
-- The input variable and list items here are bare identifiers only.
def typePredicate (x : String) (negative : Bool) (ts : Words) : Words :=
  let cmp := if negative then "!=" else "=="
  let sep := if negative then "&&" else "||"
  let comparisons := ts.map fun t => ["(","(",x,")",cmp,"(",t,")",")"]
  ["("] ++ (comparisons.intersperse [sep]).flatten ++ [")"]

def lowerWhere : Words → Words
  | "where" :: x :: op :: "[" :: rest =>
    ["where"] ++ typePredicate x (op == "not_in") (rest.filter (fun t => t != "," && t != "]"))
  | x :: xs => x :: lowerWhere xs
  | [] => []

structure Procedure where
  name : String
  heading : Words
  code : Body
  checks : List Check
  scratch : Option Nat
  declaration : Bool
  dependent : Bool

-- This must reduce under decide +kernel, including groups of two
-- definitions. The native order is lexical within one helper scope.
private def insertHelper (p : Part) : Ledger → Ledger
  | [] => [p]
  | h::t => if p.words.headD "" ≤ h.words.headD "" then p::h::t else h::insertHelper p t

def Procedure.render (dst : Bool) (p : Procedure) : Ledger :=
  let sig := if dst && p.dependent then p.heading.takeWhile (· != "=") ++
        (if (p.heading.reverse.drop 3).head? == some "," then [","] else []) ++
        [")","->",(p.heading.getLast?.getD "")]
             else p.heading
  let head := [p.name,"::"] ++ match p.code with
    | .comparator c _ => c.heading dst
    | _ => native dst (if dst then lowerWhere sig else sig)
  let beginPart := if p.heading.contains "fn" || p.dependent then ThorFlow.rewrite else same
  if p.declaration && p.heading.isEmpty then p.code.render dst else
  if p.declaration then beginPart "declaration" (head ++ [";"]) else
  (if (match p.code with | .comparator .. => true | _ => false)
   then ThorFlow.rewrite "comparator-signature"
   else if p.heading.contains "where" then ThorFlow.rewrite "type-filter"
   else if p.heading.contains ":>" then ThorFlow.rewrite "caller-heading"
   else if p.heading != erasePermissions p.heading then ThorFlow.rewrite "access-heading" else beginPart "procedure") (head ++ ["{"]) ++
  (match dst,p.code with
   | true,.forward a off site extra => [⟨.generated,"instance-guard",ThorEval.guardWords a.ty site off extra []⟩]
   | true,.genericScalar f => [⟨.generated,"instance-guard",f.guard⟩]
   | true,.stringSwitch k _ _ _ | true,.cloneResult _ k => [⟨.generated,"caller-allocator",["__pure_"++toString k++"_allocator",
      ":=","context",".","allocator",";"]⟩]
   | _,_ => []) ++
  (if dst then p.checks.flatMap Check.render ++
      (match p.scratch with | none => [] | some k => ThorProgram.scratch ⟨k,0,0⟩) ++
      -- The emitter stores helper definitions in a map keyed by scope,
      -- prefix and native name. Initializer and call order are unchanged.
      p.code.helpers.foldr insertHelper [] else []) ++ p.code.render dst ++ same "end" ["}",";"] ++
    (match p.code with | .comparator c _ => if dst then [c.lift] else [] | _ => [])

def defaultHelper : Ledger :=
  [⟨.generated,"default-value",["@","(","private","=","\"file\"",")",";",
  "__default_value","::","proc","\"contextless\"","(","value",":","$","T",")",
  "->","T","{","return","value",";","}",";"]⟩]

inductive Directive where
  | userUsing
  | noAlloc (name : String)
  | unused (name : String) (newline : Bool)
  deriving BEq

def Directive.render (name : String) : Directive → Ledger
  | .noAlloc x => if x == name then rewrite "no-alloc-procedure" ["@","(","no_alloc",")",";"] else []
  | .unused x nl => if x == name then rewrite "unused" (["@","(","unused",")"] ++ if nl then [";"] else []) else []
  | .userUsing => []

structure File where
  pkg : String
  declared : String
  deps : List ThorLibrary.Dep
  procs : List Procedure
  useMeta : Bool
  spareBuiltin : Bool
  runtime : String
  basic : Option Nat
  scopedOwners : Bool
  formatted : Bool
  mode : Mode
  ownedRun : Bool
  root : String
  noAlloc : Bool
  annotations : List Directive
  spareBig : Bool

def File.imports (f : File) := (f.deps.filter ThorLibrary.Dep.localPkg).map fun d =>
  let alias := if d.alias == "" then (ThorLibrary.components d.path).getLast?.getD "" else d.alias
  (alias,d.key f.pkg)

def pureImports : Ledger :=
  [⟨.trusted,"builtin",["import","__builtin","\"base:builtin\"",";"]⟩,
   ⟨.trusted,"pure",["import","__pure","\"__thor_runtime:pure\"",";"]⟩]

def File.pureFns (f : File) := f.procs.any (fun p => !p.checks.isEmpty)

-- Folding a scalar call also requests base:builtin in a caller with
-- no local pure declarations. A dependent type witness alone does not.
def File.folded (f : File) : Bool :=
  f.procs.any fun p => (p.code.render true).any fun part =>
    part.role == "phase" && part.words.contains "__meta"

def File.numbers (f : File) := f.procs.any fun p =>
  (p.code.render false).any fun part => part.role == "integer-literals"

def File.textResult (f : File) := f.procs.any fun p => match p.code with
  | .stringSwitch .. => true | _ => false

-- The generated scalar validator for a project that imports big numbers
-- checks Integer/Rational as well. Keep the two reviewed bodies distinct.
def File.numberTypes (f : File) := f.pureFns && f.deps.any fun dep =>
  dep.path == "thor:big" || dep.path == "thor:basic"

def File.ownedFormat (f : File) := f.procs.any (fun p => p.code.helpers.any (·.role == "owned-format"))
def File.builder (f : File) := f.procs.any (fun p => p.code.helpers.any
    (fun h => h.role == "range-builder" || h.role == "slice-builder"))
def File.optional (f : File) := f.procs.any (fun p => p.code.helpers.any (·.role == "status-helper"))
def File.power (f : File) := f.procs.any fun p => (p.code.render true).any fun a =>
  (a.role == "integer-power" || a.role == "integer-power-update") && a.words.contains "__numeric"

def File.powerCasts (f : File) := f.procs.any fun p => (p.code.render false).any fun a =>
  (a.role == "integer-power" || a.role == "integer-power-update") && a.words.contains "**"

def File.locations (f : File) := f.procs.any fun p => (p.code.render true).any fun a =>
  a.role == "slice-clone" || a.role == "library-location" || a.role == "caller-location" ||
  (a.role == "library-call" && a.words.contains "__source_runtime")
def File.subscript (f : File) := f.procs.any (fun p => (p.code.helpers ++ p.code.render true).any (fun x => x.role == "index-helper" || x.role == "cell-helper" || x.role == "path-helper"))
def File.high (f : File) := f.procs.any (fun p => p.code.helpers.any (·.role == "high-helper"))
def File.array (f : File) := f.procs.any (fun p => (p.code.render false).any (fun a => a.role == "infer-array" || a.role == "iteration-array" || a.role == "indexed-slice"))

def File.textSupport (f : File) : Ledger := f.procs.flatMap fun p =>
  if p.declaration then match p.code with
    | .textLine xs => (xs.flatMap ThorText.Piece.sites).map (·.support true)
    | _ => []
  else []

def File.genericMul (f : File) := f.procs.any (fun p => match p.code with | .genericScalar s => s.squares | _ => false)

-- These helpers occur only for the dynamic generic array path, including
-- when a length from the same declaration appears in the subscript.
def File.instanceHelper (f : File) (word : String) := f.procs.any fun p =>
  p.code.helpers.any fun h => h.role == "path-helper" && h.words.contains word

-- The aggregate branch is unreachable for an array extent, but still
-- account for all its tokens in the probe-free implementation. Folded
-- calls and pure declarations use the pinned core field-probe version.
def extentSubtraction : Part :=
  let numeric := fun ty =>
    ((["integer","float","complex","quaternion","enum","matrix","simd_vector","bit_set"].map
      (fun k => ["__meta",".","type_is_" ++ k,"("] ++ ty ++ [")"])).intersperse ["||"]).flatten
  let sub := ["return","(","(","a",")","-","(","b",")",")",";"]
  let panic := ["{","#","panic","(","Site",")",";","}"]
  ⟨.generated,"aggregate-library",
    ["__struct_generic_sub","::","#","force_inline","proc","\"contextless\"","(","a",":","$","T",",","b",":","$","U",",","$","Site",":","string",")","->","T","{"] ++
    ["when","T","!=","U"] ++ panic ++ ["else","when","__meta",".","type_is_struct","(","T",")","{","when","(","0",")",">","1"] ++
    panic ++ ["else","{","when","__meta",".","type_struct_field_count","(","T",")","!=","(","0",")","{"] ++
    ["when","__meta",".","type_struct_field_count","(","T",")","!=","(","0",")","+","0"] ++ panic ++
    [";","}",";","result",":","T",";","return","result",";","}",";","}","else","when"] ++
    ["__meta",".","type_is_array","(","T",")","||","__meta",".","type_is_enumerated_array","(","T",")","{","when"] ++
    numeric ["__meta",".","type_elem_type","(","T",")"] ++ ["{"] ++ sub ++
    ["}","else","{","result",":","T",";","when","__builtin",".","len","(","T","{","}",")","==","0","{","return","result",";","}",";"] ++
    ["for","_",",","i","in","result","{","result","[","i","]","=","__struct_generic_sub","(","a","[","i","]",",","b","[","i","]",",","Site",")",";","}",";"] ++
    ["return","result",";","}",";","}","else","when"] ++ numeric ["T"] ++ ["{"] ++ sub ++
    ["}","else"] ++ panic ++ [";","}",";"]⟩

-- A using parameter enables the same native feature as a using
-- statement. A promoted field inside a record alone does not.
def File.usingStmt (f : File) : Bool := f.procs.any fun p =>
  (!p.declaration && p.heading.contains "using") ||
    (p.code.render false).any fun a => a.role == "statement" && a.words.head? == some "using"

def File.render (dst : Bool) (f : File) : Ledger :=
  (if f.annotations.contains .userUsing then same "using-feature" ["<using-stmt>"] else
   if dst && f.usingStmt then [⟨.generated,"using-feature",["<using-stmt>"]⟩] else []) ++
  (if f.noAlloc && !dst then rewrite "no-alloc" ["#","+","vet","no_alloc",";"] else []) ++
  same "package" ["package",f.declared,";"] ++
  f.deps.map (fun d => ThorLibrary.Dep.render dst f.root f.runtime d f.pkg) ++
  (f.procs.flatMap fun p =>
    (if dst then [] else f.annotations.flatMap (Directive.render p.name)) ++ p.render dst) ++
  (if dst then ThorLibrary.validate f.deps else []) ++
  (if dst && f.procs.any (fun p => p.checks.any (·.generic)) then
    [⟨.trusted,"generic-library",[
      if f.deps.any (·.path == "core:fmt") then "<generic-library>" else "<generic-core-library>",";"]⟩]
   else []) ++
  (if dst && f.procs.any (fun p => p.checks.any (fun c => !c.generic)) then [⟨.trusted,"type-library",[if f.numberTypes then "<number-library>" else "<pure-library>",";"]⟩] else []) ++
  (if dst && f.instanceHelper "__struct_generic_sub" then
    if f.pureFns || f.folded then [⟨.trusted,"aggregate-library",["<struct-sub-library>",";"]⟩]
    else [extentSubtraction] else []) ++
  (if dst && f.genericMul then [⟨.trusted,"aggregate-library",["<struct-mul-library>",";"]⟩] else []) ++
  (if dst then f.textSupport else []) ++
  (if dst && (f.instanceHelper "type_is_enumerated_array" || f.genericMul || f.procs.any (fun p => p.code.helpers.any (·.role == "fields-helper")) || f.powerCasts || f.high || f.array || f.builder || f.procs.any (fun p => p.code.helpers.any (fun part => part.role == "range-helper" || part.role == "repetition-helper")))
   then defaultHelper else []) ++
  (if dst then f.procs.flatMap (fun p => match p.code with
    | .choice c => c.support | _ => []) else []) ++
  (if dst && f.useMeta then [⟨.trusted,"meta",["import","__meta","\"base:intrinsics\"",";"]⟩] else []) ++
  (if dst && (f.pureFns || f.ownedRun || f.folded || f.high || f.instanceHelper "__struct_generic_sub" || f.spareBuiltin || f.deps.any (·.alias == "*")) then pureImports.take 1 else []) ++
  (if dst then match f.basic with
    | some k => [⟨.generated,"checked-package",["import",ThorLibrary.checkedName k,
        ThorLibrary.quoted ("__thor_project:" ++ f.runtime ++ "/basic"),";"]⟩]
    | none => [] else []) ++
  (if dst && (f.numberTypes || f.numbers || (f.spareBig && f.deps.any (·.path == "thor:big"))) then
    [⟨.trusted,"big-runtime",["import","__big","\"__thor_runtime:big\"",";"]⟩] else []) ++
  (if dst && f.builder then [⟨.trusted,"builder",["import","__comprehension","\"__thor_runtime:comprehension\"",";"]⟩] else []) ++
  (if dst && (f.textResult || f.ownedFormat || f.formatted) then [⟨.trusted,"format",["import","__format","\"__thor_runtime:format\"",";"]⟩] else []) ++
  (if dst then ThorLibrary.aliases f.deps f.root f.runtime f.pkg else []) ++
  (if dst && (f.pureFns || f.ownedRun) then pureImports.drop 1 else []) ++
  (if dst && f.power then [⟨.trusted,"numeric",["import","__numeric","\"__thor_runtime:numeric\"",";"]⟩] else []) ++
  (if dst && f.scopedOwners then [⟨.trusted,"scoped",["import","__scoped","\"__thor_runtime:scoped\"",";"]⟩] else []) ++
  (if dst && (f.high || f.subscript) then [⟨.trusted,"sequence",["import","__sequence","\"__thor_runtime:sequence\"",";"]⟩] else []) ++
  (if dst && f.optional then [⟨.trusted,"optional",["import","__optional","\"__thor_runtime:optional\"",";"]⟩] else []) ++
  (if dst && (f.locations || f.optional) then [⟨.trusted,"source",["import","__source_runtime","\"base:runtime\"",";"]⟩] else []) ++
  (if dst && f.formatted then [⟨.trusted,"temporaries",["import","__temporaries","\"__thor_runtime:temporaries\"",";"]⟩] else [])

def comparisons : Body → List ThorLibrary.Comparator
  | .defaultCall x => [x.comparison]
  | .seq a b | .branch _ a b _ | .scoped a b => comparisons a ++ comparisons b
  | .results _ b | .doIf _ b | .typed _ b | .acquired _ _ _ _ b | .owner _ _ _ b | .block b | .listLoop _ _ b | .loop _ _ b | .comparator _ b => comparisons b
  | _ => []

def Procedure.comparator (p : Procedure) : Option ThorLibrary.Comparator :=
  match p.code with | .comparator c _ => some c | _ => none

def File.ready (f : File) (fs : List File) : Bool :=
  let decls := (fs.filter (fun g => g.pkg == f.pkg)).flatMap File.procs
  let providers := fs.flatMap fun g =>
    g.procs.map fun p => Provider.mk g.pkg g.imports (text (p.render false))
  let lifted := decls.filterMap Procedure.comparator
  (lifted.map (·.helper)).eraseDups.length == lifted.length &&
  f.procs.all (fun p =>
    (match p.comparator with | some c => c.name == p.name && p.heading == c.heading false | none => true) &&
    (comparisons p.code).all (lifted.contains ·) &&
    p.code.importsValid f.deps f.basic && p.code.linked (decls.map (fun q => text (q.render false))) f.mode providers f.imports)

def AcceptedIn (fs : List File) (src out : Words) (f : File) : Prop :=
  (f.procs.map Procedure.name).Nodup ∧
  f.ready fs ∧ (out.contains "__meta" → f.useMeta = true) ∧
  Covers src (f.render false) ∧ Covers out (f.render true)

instance (fs s t f) : Decidable (AcceptedIn fs s t f) := by unfold AcceptedIn; infer_instance

abbrev Accepted (src out : Words) (f : File) := AcceptedIn [f] src out f

-- Call sites may select a declaration and a specialization at runtime.
-- A context receives only the table for smaller call depth. Equality holds
-- for every observation depth, including cycles through other procedures.
abbrev Key := String × String
abbrev Instance := List Nat
abbrev Table := Key → Instance → Cmd
abbrev Resolve := Table → Key → Instance → Context

def lookup (fs : List File) (key : Key) : Option Procedure :=
  ((fs.filter (fun f => f.pkg == key.1)).flatMap File.procs).find?
    (fun p => !p.declaration && p.name == key.2)

def execute (fs : List File) (resolve : Resolve) (dst : Bool) (loops : Nat) : Nat → Table
  | 0 => fun _ _ => stop .limit
  | depth+1 => fun k ty =>
    match lookup fs k with
    | none => stop .rejected
    | some p => p.code.run (resolve (execute fs resolve dst loops depth) k ty) loops dst

theorem calls (fs : List File) (resolve : Resolve) (loops depth : Nat) :
    execute fs resolve true loops depth = execute fs resolve false loops depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext k ty
    simp only [execute,ih]
    cases lookup fs k <;> simp [body]

-- Resolution of exact unary overloads. The lexical environment supplies
-- declaration IDs, never a preselected winner. Erasing aliases must select
-- the same declaration and specialized result. A callback or default
-- argument can itself invoke the smaller table.
open ThorResolve in
def eraseCandidate (c : Candidate) : Candidate :=
  {c with arg := erase c.arg, result := erase c.result}

open ThorResolve in
theorem aliases (ty : Nat) (pure : Bool) (cs : List Candidate) :
    resolve ty pure (cs.map eraseCandidate) = resolve ty pure cs := by
  have h : (cs.map eraseCandidate).filter (matchesArg ty pure) =
      (cs.filter (matchesArg ty pure)).map eraseCandidate := by
    induction cs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons,List.filter_cons,ih]
      simp [eraseCandidate,matchesArg,normalize]
      split <;> rfl
  unfold resolve
  rw [h]
  cases cs.filter (matchesArg ty pure) with
  | nil => rfl
  | cons a tail => cases tail <;> simp [eraseCandidate,normalize]

structure CallSite where
  types : List ThorResolve.Candidate
  actual : Nat
  pure : Bool
  keys : Nat → Key
  argument : Option (Table → Cmd)
  defaultArg : Table → Cmd

def applySite (c : CallSite) (t : Table) (dst : Bool) : Cmd :=
  match ThorResolve.resolve c.actual c.pure (if dst then c.types.map eraseCandidate else c.types) with
  | some (id,ty) => seq ((c.argument.getD c.defaultArg) t) (t (c.keys id) [c.actual,ty])
  | none => stop .rejected

theorem specialize (fs : List File) (r : Resolve) (l d : Nat) (c : CallSite) :
    applySite c (execute fs r true l d) true = applySite c (execute fs r false l d) false := by
  simp [applySite,calls,aliases]

-- Safety is conditional on a source proof in the same resolved context.
-- It can include heap, observed effects, leaks and failure behavior.
def Preserves (a b : Cmd) := ∀ (P : (Except Stop Unit × World) → Prop) s, P (a s) → P (b s)

theorem safety (fs : List File) (r : Resolve) (l d : Nat) (k : Key) (ty : Instance) :
    Preserves (execute fs r false l d k ty) (execute fs r true l d k ty) := by
  rw [calls]
  exact fun _ _ h => h

theorem certify (s t : Words) (f : File) (h : Accepted s t f) :
    Accepted s t f ∧
      (∀ p ∈ f.procs, ∀ e fuel, p.code.run e fuel true = p.code.run e fuel false) ∧
      (∀ r l d, execute [f] r true l d = execute [f] r false l d) :=
  ⟨h,fun _ _ _ _ => body .., calls [f]⟩

structure Bundle where
  source : Words
  target : Words
  file : File

def rank (fs : List File) (pkg : String) : Nat := (fs.map File.pkg).idxOf pkg

-- The host proposes a reverse topological order. The kernel checks that
-- every actual edge decreases and reaches a present package. No cycles,
-- including cycles hidden behind a shared dependency, can be accepted.
def edges (fs : List File) (f : File) : Bool :=
  f.deps.all (ThorLibrary.Dep.wellPlaced f.pkg) &&
  f.imports.all (fun (_,p) => p != "main" && fs.any (fun g => g.pkg == p) &&
    decide (rank fs p < rank fs f.pkg))

theorem decreases (fs : List File) (f : File) (h : edges fs f)
    (a p : String) (mem : (a,p) ∈ f.imports) :
    (∃ g ∈ fs, g.pkg = p) ∧ rank fs p < rank fs f.pkg := by
  simp only [edges,Bool.and_eq_true] at h
  have hit := List.all_eq_true.mp h.2 _ mem
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  exact ⟨hit.1.2,hit.2⟩

def Linked (us : List Bundle) (m : Mode) (root : String) : Prop :=
  let fs := us.map Bundle.file
  us.all (fun u => decide (AcceptedIn (us.map Bundle.file) u.source u.target u.file) &&
    u.file.mode == m && u.file.root == root &&
    decide (u.file.imports.map Prod.fst).Nodup &&
    edges fs u.file) ∧
  (fs.flatMap fun f => f.procs.map fun p => (f.pkg,p.name)).Nodup ∧
  fs.all (fun f => f.pkg == "main" || fs.any (fun a => a.imports.any (fun i => i.2 == f.pkg))) ∧
  (match lookup fs ("main","main") with
   | some p => p.heading = ["proc","(",")"]
   | none => False)

instance (us m root) : Decidable (Linked us m root) := by
  unfold Linked
  dsimp only
  cases lookup (us.map Bundle.file) ("main","main") <;> infer_instance

-- Project evidence entails a real entry and matching streams for every
-- selected file, independently of the semantic equality of two call tables.
theorem entry (us : List Bundle) (m : Mode) (root : String) (h : Linked us m root) :
    (∀ u ∈ us, AcceptedIn (us.map Bundle.file) u.source u.target u.file) ∧
    ∃ p, lookup (us.map Bundle.file) ("main","main") = some p ∧
         p.heading = ["proc","(",")"] := by
  constructor
  · intro u mem
    have all := List.all_eq_true.mp h.1 u mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at all
    exact all.1.1.1.1
  · have main := h.2.2.2
    cases eq : lookup (us.map Bundle.file) ("main","main") with
    | none => simp [eq] at main
    | some p => exact ⟨p,rfl,by simpa [eq] using main⟩

theorem project (us : List Bundle) (m : Mode) (root : String) (h : Linked us m root) :
    Linked us m root ∧
    (∀ u ∈ us, AcceptedIn (us.map Bundle.file) u.source u.target u.file) ∧
    (∃ p, lookup (us.map Bundle.file) ("main","main") = some p ∧
          p.heading = ["proc","(",")"]) ∧
    (∀ r l d, execute (us.map Bundle.file) r true l d = execute (us.map Bundle.file) r false l d) ∧
    (∀ r l d c, applySite c (execute (us.map Bundle.file) r true l d) true =
                applySite c (execute (us.map Bundle.file) r false l d) false) ∧
    (∀ r l d k ty, Preserves (execute (us.map Bundle.file) r false l d k ty)
                            (execute (us.map Bundle.file) r true l d k ty)) :=
  ⟨h,(entry us m root h).1,(entry us m root h).2,calls _,specialize _,safety _⟩

end ThorLink
