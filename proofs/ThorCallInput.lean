import ThorCallParse

/- Reconstruct the whole emitted file. Untrusted hints can rename only
   reserved fresh symbols or diagnostic numbers, never choose a callee. -/
namespace ThorCallInput
open ThorInput (word Bytes decimal Edit applyEdits)
open ThorCalls ThorCallParse ThorFrames

structure Hints where
  salt : Bytes
  imports : Bool
  lifted : List Bytes
  liftSalt : Bytes
  sites : List (Nat × Nat)
  helpers : List Nat

structure Input where
  src : Bytes
  filePath : Bytes
  root : Bytes
  h : Hints

def pre (u : Input) := word "__thor_" ++ u.h.salt ++ [95]

def hex (n : Nat) (s : Bytes) :=
  s.length == n && s.all fun c => ThorInput.digit c || (97 ≤ c && c ≤ 102)

def quoted (s : Bytes) : Option Bytes := do
  guard (s.all fun c => c ≥ 32 && c ≤ 126 && c != 34 && c != 92)
  return [34] ++ s ++ [34]

def location (u : Input) (d : Decl) (s : Span) : Option Bytes := do
  let before := u.src.take s.start
  let line := before.count 10 + 1
  let col := (before.reverse.takeWhile (· != 10)).length + 1
  let path ← quoted u.filePath
  let name ← quoted d.name
  return pre u ++ word "source_runtime.Source_Code_Location{" ++ path ++ word ", " ++
    decimal line ++ word ", " ++ decimal col ++ word ", " ++ name ++ [125]

def text (u : Input) (lo hi : Nat) := (u.src.drop lo).take (hi-lo)

-- #caller_expression uses Odin's normalized spelling of the *source*
-- syntax. Preserve grouping, drop trivia and never print inserted slots.
def original (u : Input) (lo hi : Nat) : Option Bytes := do
  let ts ← ThorInput.scan (text u lo hi) 0 [] []
  quoted (ts.flatMap fun t =>
    if t.text == [59] then []
    else if [[43],[45],[61]].contains t.text then [32] ++ t.text ++ [32]
    else if t.text == [44] then [44,32]
    else t.text)

def metadata (u : Input) (d : Decl) (s : Span) : Mode → Option Bytes
  | .expression => original u s.argStart s.argEnd
  | .whole => original u s.start (s.close+1)
  | .location => location u d s

def returnType (p call : Bytes) (i : Nat) :=
  p ++ word "meta.type_proc_return_type(type_of(" ++ p ++ word "meta.procedure_of(" ++ call ++
    word "))," ++ decimal i ++ [41]

def queryInput (d : Decl) :=
  match d.input with
  | .fixed t => t
  | _ => Kind.wide

def request (p : Program) (q : Request) : Option Slots := do
  let d ← unique (candidates p q.callee)
  let k ← unary p (queryInput d) d.id
  return k.results

def projection (u : Input) (q : Request) (slots : Slots) : Bytes :=
  let call := text u q.callStart q.callStop
  let preName := pre u
  let field := fun ((name,_),i) =>
    (if name == [] then [118] ++ decimal i else name) ++ word ": " ++ returnType preName call i ++ [44]
  if slots.length == 1 then returnType preName call 0
  else word "struct {" ++ (slots.zipIdx.flatMap field) ++ [125]

-- The result is a compile-time list of declared slots. No runtime
-- argument, lookup table or frame is available to this computation.
theorem query_static {p q slots} (h : request p q = some slots) :
    ∃ d k, unique (candidates p q.callee) = some d ∧
      unary p (queryInput d) d.id = some k ∧ k.results = slots := by
  simp only [request,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨d,a,k,b,e⟩ := h
  exact ⟨d,k,a,b,e⟩

abbrev Names := List (Nat × Bytes)

def liftedNames (u : Input) (f : File) : Option Names := do
  let ids := f.headers.filterMap fun h => h.opts.lift.map (fun x => x.decl.id)
  guard (u.h.lifted.all (hex 16) && distinct u.h.lifted && ids.length == u.h.lifted.length)
  -- Rust takes the minimum reserved prefix across package siblings for
  -- lifted declarations. Imports and diagnostic helpers stay file-local.
  guard (hex 12 u.h.liftSalt && decide (u.h.liftSalt ≤ u.h.salt))
  let stem := word "__thor_" ++ u.h.liftSalt ++ word "_default_"
  return ids.zip (u.h.lifted.map fun s => stem ++ s)

def liftEdit (u : Input) (names : Names) (h : Header) : Option (List Edit) := do
  let some l := h.opts.lift | return []
  let start := l.decl.id
  let name ← names.lookup start
  let atEnd := h.close+1
  let header := word ": " ++ text u start l.headerEnd
  let helper := [10] ++ name ++ word " :: " ++ text u start l.firstType ++ [36] ++
    text u l.firstType l.stop ++ [10]
  return [⟨l.start,l.stop,header⟩,⟨atEnd,atEnd,helper⟩]

-- Site numbers in the validator strings are internal diagnostic labels.
-- Keep them consistent within a signature and distinct across declarations.
def guards (u : Input) (h : Header) (numbers : List (Nat × Nat)) : Option (List Edit) := do
  let d := h.decl
  if !d.pureFn then return []
  let names := match d.extra with
    | .single => [d.param]
    | .second n _ | .handler n .. => [d.param,n]
  let (owner,_)::_ := numbers | none
  guard (numbers.length == names.length+1 && numbers.all (fun x => x.1 == owner))
  let check := [10] ++ pre u ++ word "pure_validate_4f53cda18c2baa0c("
  let marker := fun (i : Nat) => word ",true,false,0,\" [" ++ pre u ++ word "pure_type_site_" ++
    decimal owner ++ [95] ++ decimal i ++ word "]\")\n"
  let inputs := (names.zip numbers).flatMap fun (n,site) =>
    check ++ word "type_of(" ++ n ++ [41] ++ word ",false" ++ marker site.2
  let result := check ++ word "int,true" ++ marker (← numbers.getLast?).2
  let brace := h.brace+1
  return [⟨h.kindPos,h.kindPos+2,word "proc"⟩,⟨brace,brace,inputs ++ result⟩]

def dependent (u : Input) (owner : Header) (d : Decl) (s : Span) (id : Nat) :
    Option (List Edit) := do
  let .invoke atSite _ (.localVar x) a := owner.decl.body | none
  guard (s == atSite && !owner.decl.pureFn)
  let p := pre u
  let (callbackName,chosen) ← (do
    match a with
    | .given [] v => return (v,returnType p (v ++ [40] ++ x ++ [41]) 0)
    | .overrideType v t => return (v,spelling t)
    | _ => none)
  let funName := p ++ word "result_call_" ++ decimal id
  let result := p ++ word "Result"
  let arg := p ++ word "arg_"
  let generic := p ++ word "Arg_"
  let output := p ++ word "Output_0"
  let gen := fun (i : Nat) => arg ++ decimal i ++ word ": $" ++ generic ++ decimal i
  let helper := [10] ++ funName ++ word " :: proc($" ++ result ++ word ": typeid," ++
    gen 0 ++ [44] ++ gen 1 ++ word ",$" ++ output ++ word ": typeid) -> (" ++ output ++
    word ") {return " ++ d.name ++ [40] ++ arg ++ word "0," ++ arg ++ word "1," ++ result ++ word ")}\n"
  let callee := d.name ++ [40] ++ x ++ [44] ++ callbackName ++ [44] ++ chosen ++ [41]
  let call := funName ++ [40] ++ chosen ++ word ", " ++ x ++ word ", " ++ callbackName ++
    word ", " ++ returnType p callee 0 ++ [41]
  return [⟨owner.brace+1,owner.brace+1,helper⟩,⟨s.start,s.close+1,call⟩]

def atCall (u : Input) (f : File) (owner : Header) (names : Names) (helper : Option Nat)
    (site : Site) : Option (List Edit) := do
  let s := site.span
  if site.indirect then
    if !owner.decl.pureFn then return []
    let .handler n true _ := owner.decl.extra | none
    return [⟨s.start,s.start+n.length,pre u ++ word "pure.checked_callback(" ++ n ++ [41]⟩]
  let k ← site.selected
  let targetHeader ← f.headers.find? (·.decl.id == k.id)
  let d := targetHeader.decl
  if d.typeDefault then return ← dependent u owner d s (← helper)
  let insert := fun n v => [Edit.mk s.argEnd s.argEnd (word ", " ++ n ++ [61] ++ v)]
  if let some (n,mode) := targetHeader.opts.metadata then
    return insert n (← metadata u owner.decl s mode)
  if let some i := site.lifted then
    let .handler n _ _ := d.extra | none
    return insert n (← names.lookup i)
  return []

-- Stable ordering matters at a shared insertion point (guard before
-- implicit return, then replacement of the original expression).
def insertEdit (e : Edit) : List Edit → List Edit
  | [] => [e]
  | x::xs => if e.start ≤ x.start then e::x::xs else x::insertEdit e xs

def changes (u : Input) (f : File) (p : Program) (g : Graph) : Option (List Edit) := do
  let names ← liftedNames u f
  let mut edits := []
  if let some start := f.intrinsics then
    let path ← quoted (word "__thor_project:" ++ u.root.drop 1 ++ word "/runtime/intrinsics")
    edits := [Edit.mk start (start+(word "\"thor:intrinsics\"").length) path]
  for q in f.requests do
    let slots ← request p q
    edits := ⟨q.start,q.stop,projection u q slots⟩ :: edits
  let mut numbers := u.h.sites
  let mut helpers := u.h.helpers
  let mut owners := []
  for h in f.headers do
    let d := h.decl
    edits := edits ++ h.edits ++ (← liftEdit u names h)
    if let some pos := h.implicitAt then edits := edits ++ [⟨pos,pos,word "return "⟩]
    if d.pureFn then
      let count := if d.extra == .single then 2 else 3
      let owner := (← numbers.head?).1
      guard (!owners.contains owner)
      owners := owner::owners
      edits := edits ++ (← guards u h (numbers.take count))
      numbers := numbers.drop count
    -- Distinct instantiations of this body share a source edit only when
    -- every specialization produces the very same replacement bytes.
    let alternatives ← (g.filter (fun entry => entry.1.id == d.id)).mapM fun (_,b) => do
      let perCall ← (uses b).mapM (atCall u f h names helpers.head?)
      return perCall.flatten
    let first ← alternatives.head?
    guard (alternatives.all fun xs => xs.map (fun e => (e.start,e.stop,e.replacement)) ==
      first.map (fun e => (e.start,e.stop,e.replacement)))
    if first.any (fun e => e.start == h.brace+1) then helpers := helpers.drop 1
    edits := edits ++ first
  guard (numbers.isEmpty && helpers.isEmpty && u.h.helpers.eraseDups.length == u.h.helpers.length)
  return edits.foldr insertEdit []

structure Unit where
  graph : Graph
  expected : Bytes
  linkedGraph : closed graph

-- Determine whether this file has a call production without looking
-- at any proposed names or target bytes. In particular, a missing helper
-- is a mismatch whereas a dependency in a nested call needs another rule.
def supported (raw : Bytes) : Bool :=
  match read raw with
  | none => false
  | some (f,p,g) =>
    (f.requests.all fun q => (request p q).isSome) &&
    (evidence g).all fun s =>
      let dep := s.selected.any fun k => p.defs.any fun d => d.id == k.id && d.typeDefault
      !dep || f.headers.any fun h => h.decl.id == s.owner.id && !h.decl.pureFn &&
        match h.decl.body with
        | .invoke site _ (.localVar _) (.given [] _) |
          .invoke site _ (.localVar _) (.overrideType ..) => site == s.span
        | _ => false

def reconstruct (u : Input) : Option Unit := do
  let (f,p,g) ← read u.src
  guard (hex 12 u.h.salt)
  let textOut ← applyEdits u.src 0 (← changes u f p g)
  let fn := f.headers.any (·.decl.pureFn)
  let hasLoc := f.headers.any fun h => h.opts.metadata.any (·.2 == .location)
  let endLoc := if hasLoc then word "\nimport " ++ pre u ++ word "source_runtime \"base:runtime\"\n" else []
  guard (u.h.imports || (!fn && f.intrinsics.isNone))
  let trailer := ThorStructured.trailer (pre u) { intrinsics := u.h.imports } fn
  if h : closed g then return ⟨g,textOut ++ trailer ++ endLoc,h⟩
  none

def accepts (u : Input) (dst : Bytes) : Bool :=
  match reconstruct u with
  | some unit => decide (unit.expected = dst)
  | none => false

theorem checked {u dst} (h : accepts u dst = true) :
    ∃ a, reconstruct u = some a ∧ a.expected = dst ∧ closed a.graph ∧ agrees a.graph (compile a.graph) := by
  unfold accepts at h
  split at h
  · rename_i a ha
    exact ⟨a,ha,of_decide_eq_true h,a.linkedGraph,recursion (by simp [check])⟩
  · contradiction

def packageCheck (c : ThorPackage.Config) (fs : List ThorPackage.File)
    (out : List ThorPackage.Output) (hints : List ThorPackage.Hint)
    (obs : List (Bytes × Bytes)) (root : Bytes) (info : Bytes → Hints) : Bool :=
  match fs,out,hints,obs with
  | [f],[o],[h],[] =>
    f.dir.isEmpty && !f.native && f.selected && ThorPackage.classify c f == some (true,0) &&
      f.dst == o.path && ((info h).liftSalt == (info h).salt && accepts ⟨f.raw,c.root ++ [47] ++ f.stem ++ word ".thor",root,info h⟩ o.raw)
  | _,_,_,_ => false

theorem package_checked {c f o h root hints}
    (ok : packageCheck c [f] [o] [h] [] root hints = true) :
    f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
    ThorPackage.classify c f = some (true,0) ∧ f.dst = o.path ∧
    ∃ a, reconstruct ⟨f.raw,c.root ++ [47] ++ f.stem ++ word ".thor",root,hints h⟩ = some a ∧
      a.expected = o.raw ∧ closed a.graph ∧ agrees a.graph (compile a.graph) := by
  simp [packageCheck] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,checked (u := ⟨f.raw,c.root ++ [47] ++ f.stem ++ word ".thor",root,hints h⟩) (dst := o.raw) (by simpa using ok.2.2)⟩

end ThorCallInput
