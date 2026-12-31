import ThorEval

/- Library interfaces. Package implementations are shared primitives. A
   selection is local to one file. The target private aliases are numbered
   by selections, not by the position among all imports. -/
namespace ThorLibrary
open ThorAccounting ThorSemantics
abbrev Words := List String

structure Dep where
  path : String
  alias : String
  slash : Nat
  selected : List (String × Nat)

def Dep.exposes (d : Dep) := d.alias == "*" || !d.selected.isEmpty
def Dep.localPkg (d : Dep) := !d.path.toList.contains ':'
-- A package key is its complete path from the project root. Resolve
-- relative imports independently of the path proposed by the emitter.
def climb : List String → List String → Option (List String)
  | _, [] => none
  | [], ".." :: _ => none
  | _ :: stack, ".." :: more => climb stack more
  | stack, x :: xs =>
    if (x :: xs).all (fun part => part != "" && !(part.toList.contains '.')) then
      some (stack.reverse ++ x :: xs)
    else none

-- Keep the definition reducible by the kernel (String.splitOn is opaque).
def components (s : String) : List String :=
  let split := s.toList.foldl (fun (st : List String × List Char) c =>
    if c == '/' then (String.ofList st.2.reverse :: st.1, [])
    else (st.1, c :: st.2)) ([], [])
  (String.ofList split.2.reverse :: split.1).reverse

def Dep.key (d : Dep) (pkg : String) : String :=
  let stack := if pkg == "main" then [] else (components pkg).reverse
  String.intercalate "/" ((climb stack (components d.path)).getD [])

def Dep.wellPlaced (pkg : String) (d : Dep) : Bool :=
  !d.localPkg || (d.key pkg != "" && d.key pkg != "main")

def Dep.destination (d : Dep) (root runtime pkg : String) : String :=
  if d.localPkg then "__thor_project:" ++ root ++ "/" ++ d.key pkg
  else if d.path == "thor:basic" then "__thor_project:" ++ runtime ++ "/basic"
  else if d.path == "thor:intrinsics" then "__thor_project:" ++ runtime ++ "/intrinsics"
  else d.path

def quoted (s : String) := "\"" ++ s ++ "\""
def qual (i : Nat) := "__import_" ++ toString i
def sep (xs : List Words) : Words := (xs.intersperse [","]).flatten

def Dep.render (dst : Bool) (root runtime : String) (d : Dep) (pkg : String) : Part :=
  let a := if !dst then d.alias else
    if d.alias == "_" && d.exposes then qual d.slash else if d.alias == "*" then "" else d.alias
  let tail := if dst || d.selected.isEmpty then [] else
    ["/"] ++ sep (d.selected.map fun p => [p.1])
  ⟨if d.localPkg || d.exposes then .rewrite else .trusted,"import",
    ["import"] ++ (if a == "" then [] else [a]) ++
    [quoted (if dst then d.destination root runtime pkg else d.path)] ++ tail ++ [";"]⟩

def selections (ds : List Dep) := (ds.filter Dep.exposes).zipIdx

-- Keep this executable by kernel reduction. Private helper keys have
-- lexical order (e.g. 103 precedes 97), even for ascending byte offsets.
abbrev Site := String × Nat × String
def insertSite (s : Site) : List Site → List Site
  | [] => [s]
  | t::ts => if s.1 ≤ t.1 then s::t::ts else t::insertSite s ts

def validate (ds : List Dep) : Ledger :=
  let sites := (selections ds).flatMap fun (d,i) =>
    d.selected.map fun (x,k) => ("__validate_import_" ++ toString k, i,x)
  (sites.foldr insertSite []).map fun (key,i,x) =>
    ⟨.generated,"validate-import",["@","(","private","=","\"file\"",",","init",")",";",key,
    "::","proc","\"contextless\"","(",")","{","checked","::",qual i,".",x,";","}",";"]⟩

def aliases (ds : List Dep) (root runtime pkg : String) : Ledger :=
  (selections ds).map fun (d,i) =>
    ⟨.generated,"qualify-import",["import",qual i,quoted (d.destination root runtime pkg),";"]⟩

def exports (path : String) : Words :=
  match path with
  | "thor:basic" => ["print","sorted","sum","deepclone","deepfree","_int","_i64","_uint","_u64","_i32","_f64","_bool"]
  | "core:time" => ["now","since","duration_seconds"]
  | "core:strings" => ["has_prefix","has_suffix","contains","index","last_index"]
  | "core:fmt" => ["print","println","printf","eprint","eprintln","eprintf"]
  | "core:math" => ["sqrt","sin","cos","tan","round","hypot","to_radians"]
  | _ => []

def owners (ds : List Dep) (x : String) :=
  -- A local selection is explicit. The project reader additionally resolves
  -- it to a public definition in the paired source and destination workspaces.
  (selections ds).filter fun (d,_) =>
    if d.localPkg then d.alias != "*" && (d.selected.map Prod.fst).contains x
    else (exports d.path).contains x && (d.alias == "*" || (d.selected.map Prod.fst).contains x)

-- An imported declaration has a unique source package and the generated
-- qualifier selects exactly that package, including across blank imports.
def resolves (ds : List Dep) (i : Nat) (x : String) (path : String) :=
  ((owners ds x).map fun (d,j) => (j,d.path)) == [(i,path)] &&
  (((ds.filter Dep.exposes)[i]?).map Dep.path == some path)

theorem unique (ds : List Dep) (i : Nat) (x p : String) (h : resolves ds i x p) :
    ((owners ds x).map fun (d,j) => (j,d.path)) = [(i,p)] ∧
    ((ds.filter Dep.exposes)[i]?).map Dep.path = some p := by
  simpa [resolves] using h

-- A direct package call retains its qualifier. A blank selection
-- contributes no namespace. Wildcard imports retain the package name.
def namespacePath (ds : List Dep) (a : String) : Option String :=
  let found := ds.filter fun d =>
    let key := ((components d.path).getLast?.getD "").splitOn ":"
    let alias := if d.alias == "" || d.alias == "*" then key.getLast?.getD "" else d.alias
    alias != "_" && alias == a
  match found with
  | [d] => some d.path
  | _ => none

def locArg (dst : Bool) (whereAt : Words) : Words :=
  if dst then [",","loc","=","__source_runtime",".","Source_Code_Location","{"] ++ whereAt ++ [";","}"] else []

inductive Piece where
  | native (xs : Words)
  | graph (i : Nat) (x : String) (arg loc : Words)
  | member (i : Nat) (path x : String)
  | sorted (i packageId : Nat) (arg : Words)
  | qualifiedSorted (a : String) (packageId : Nat) (arg : Words)

def Piece.valid (ds : List Dep) (basic : Option Nat) : Piece → Bool
  | .native _ => true
  | .member i p x => resolves ds i x p && !(p == "thor:basic" && ["sorted","deepclone","deepfree"].contains x)
  | .graph i x _ _ => resolves ds i x "thor:basic" && (x == "deepclone" || x == "deepfree")
  | .qualifiedSorted a k _ => namespacePath ds a == some "thor:basic" && basic == some k
  | .sorted i k _ => resolves ds i "sorted" "thor:basic" && basic == some k

def checkedName (k : Nat) := "__checked_package_" ++ toString k
def Piece.render (dst : Bool) : Piece → Words
  | .native xs => xs
  | .graph i x arg loc =>
    (if dst then [qual i,"."] else []) ++ [x,"("] ++ arg ++ locArg dst loc ++ [")"]
  | .member i _ x => if dst then [qual i,".",x] else [x]
  | .qualifiedSorted a k arg =>
    [a,".","sorted","("] ++ arg ++
    (if dst then [",","less","=",checkedName k,".","<basic-less>"] else []) ++ [")"]
  | .sorted i k arg =>
    (if dst then [qual i,"."] else []) ++ ["sorted","("] ++ arg ++
    (if dst then [",","less","=",checkedName k,".","<basic-less>"] else []) ++ [")"]

-- Resolve the source name through the file-local export table, and the
-- target through a private import ordinal. Both must identify the same
-- external declaration even if another file uses the same spelling.
def resolvePath (ds : List Dep) (dst : Bool) (i : Nat) (x : String) : Option String :=
  if dst then ((ds.filter Dep.exposes)[i]?).map Dep.path
  else match (owners ds x).map fun (d,j) => (j,d.path) with
    | [(_,p)] => some p
    | _ => none

theorem qualify (ds : List Dep) (i : Nat) (x p : String) (h : resolves ds i x p) :
    resolvePath ds true i x = some p ∧ resolvePath ds false i x = some p := by
  obtain ⟨a,b⟩ := unique ds i x p h
  simp [resolvePath,a,b]

def Piece.key : Piece → Words
  | .native xs => xs
  | .graph _ x arg loc => ["thor:basic",".",x,"("] ++ arg ++ locArg true loc ++ [")"]
  | .member _ p x => [p,".",x]
  | .qualifiedSorted _ _ arg | .sorted _ _ arg => ["thor:basic",".","sorted","("] ++ arg ++
    [",","less","=","<basic-less>",")"]

-- Reconstruct the input to the shared primitive independently, using
-- lexical selection on the source side and ordinal lookup on the target.
-- A missed or ambiguous lookup must not become a call to an empty path.
def Piece.resolve (ds : List Dep) (dst : Bool) : Piece → Option Words
  | .native xs => some xs
  | .graph i x arg loc => (resolvePath ds dst i x).map fun path =>
      [path,".",x,"("] ++ arg ++ locArg true loc ++ [")"]
  | .member i _ x => (resolvePath ds dst i x).map fun path => [path,".",x]
  | .qualifiedSorted a _ arg => (namespacePath ds a).map fun path =>
      [path,".","sorted","("] ++ arg ++ [",","less","=","<basic-less>",")"]
  | .sorted i _ arg => (resolvePath ds dst i "sorted").map fun path =>
      [path,".","sorted","("] ++ arg ++ [",","less","=","<basic-less>",")"]

theorem resolved (ds : List Dep) (basic : Option Nat) (dst : Bool) (p : Piece)
    (h : p.valid ds basic) : p.resolve ds dst = some p.key := by
  cases p with
  | native => rfl
  | graph i x arg loc =>
    simp only [Piece.valid,Bool.and_eq_true] at h
    have eq := qualify ds i x "thor:basic" h.1
    cases dst <;> simp [Piece.resolve,Piece.key,eq]
  | member i path x =>
    simp only [Piece.valid,Bool.and_eq_true] at h
    have eq := qualify ds i x path h.1
    cases dst <;> simp [Piece.resolve,Piece.key,eq]
  | qualifiedSorted a k arg =>
    simp only [Piece.valid,Bool.and_eq_true,beq_iff_eq] at h
    simp [Piece.resolve,Piece.key,h.1]
  | sorted i k arg =>
    simp only [Piece.valid,Bool.and_eq_true] at h
    have eq := qualify ds i "sorted" "thor:basic" h.1
    cases dst <;> simp [Piece.resolve,Piece.key,eq]

theorem resolved_call (ds : List Dep) (basic : Option Nat) (dst : Bool) (xs : List Piece)
    (h : xs.all (Piece.valid ds basic)) :
    xs.map (Piece.resolve ds dst) = xs.map (fun p => some p.key) := by
  apply List.map_congr_left
  exact fun p mem => resolved ds basic dst p (List.all_eq_true.mp h p mem)

-- Each Int below is a resolved value identity. That lets a successful
-- tuple carry strings or structures without imposing an integer layout.
def capture (s : String) (ref : Bool) : Words := if ref then ["&","(",s,")"] else [s]
def fetch (s : String) (ref : Bool) : Words := ["(",s] ++ (if ref then ["^"] else []) ++ [")"]

def builtinPrefix (qualified : Bool) : Words := if qualified then ["__builtin","."] else []

structure Fallback where
  site : Nat
  lhs : Words
  assign : String
  call : Words
  slots : List (Option Words)
  qualified : Bool

def Fallback.helper (f : Fallback) := "__fallback_shape_" ++ toString f.site
def field (i : Nat) := "v" ++ toString i
def ty (i : Nat) := "T" ++ toString i

def Fallback.support (f : Fallback) : Part :=
  let ids := List.range f.slots.length
  ⟨.generated,"optional-helper",[f.helper,"::","proc","\"contextless\"","("] ++
    ids.flatMap (fun i => ["_",":","$",ty i,","]) ++ ["_",":","$","Status",")","->","struct","{"] ++
    sep (ids.map fun i => [field i,":",ty i]) ++ [";","}","{","return","{","}",";","}",";"]⟩

def Fallback.headWords (f : Fallback) (dst : Bool) :=
  f.lhs ++ (if f.assign == "" then [] else [if dst && f.assign == ":>" then ":=" else f.assign])

def Fallback.tokens (dst : Bool) (f : Fallback) : Words :=
  f.headWords dst ++ f.call ++ ["or_else"] ++
  if !dst then ["("] ++ sep (f.slots.map (·.getD ["_"])) ++ [")",";"] else
    builtinPrefix f.qualified ++ ["expand_values","("] ++ builtinPrefix f.qualified ++ ["type_of","(",f.helper,"("] ++ f.call ++ [")",")","{"] ++
    f.slots.zipIdx.flatMap (fun (v,i) => match v with
      | none => [] | some xs => [field i,"="] ++ xs ++ [","]) ++ [";","}",")",";"]

def Fallback.run (attempt : Words → Action (Option (List Int))) (value : Words → Action Int)
    (use : Words → List Int → Cmd) (f : Fallback) (dst : Bool) : Cmd :=
  let atSlot := fun i => value ((f.slots[i]?.join).getD [])
  let kept := f.slots.zipIdx.filterMap fun (o,i) => o.map (fun _ => i)
  let finish := use (f.headWords true)
  let success := fun xs : List Int => kept.filterMap (fun i => xs[i]?)
  if dst then
    ThorSemantics.bind (ThorSemantics.bind (attempt f.call) fun r =>
      match r with
      | some xs => done (success xs)
      | none => ThorExpr.push atSlot [] kept) finish
  else
    ThorSemantics.bind (attempt f.call) fun r =>
      match r with
      | some xs => finish (success xs)
      | none => ThorSemantics.bind (ThorExpr.values atSlot kept) finish

theorem fallback (attempt value use f) :
    Fallback.run attempt value use f true = Fallback.run attempt value use f false := by
  simp only [Fallback.run,ite_true,Bool.false_eq_true,ite_false,ThorExpr.ordered]
  rw [funext (associate _ _ _)]
  congr 1
  funext r
  cases r <;> rfl

-- A single variable high bound, with the base header saved first.
structure High where
  start : Nat
  finish : Nat
  base : String
  high : String
  before : Words
  after : Words
  location : Words

def High.key (h : High) := "__access_" ++ toString h.start
def High.helper (h : High) := h.key ++ "_" ++ toString h.finish
def High.support (h : High) : Part :=
  let b := h.key ++ "_base"
  let n := h.key ++ "_bound_1"
  ⟨.generated,"high-helper",[h.helper,"::","proc","\"odin\"","(","__capture_0",":","$","__Capture_0",",",
    "__capture_1",":","$","__Capture_1",",","$","__Result",":","typeid",")","->","__Result","{",
    b,":=","&","(","(","__capture_0","^",")",")",";",n,":=","(","__capture_1","^",")",";",
    "return","(",b,"^",")","[",":","__sequence",".","normalize","(","__builtin",".","len","(",b,"^",")",",",n,",","{"] ++
    h.location ++ [";","}",",","checked","=","true",")","]",";","}",";"]⟩

def High.tokens (dst : Bool) (h : High) :=
  h.before ++ (if dst then
    [h.helper,"(","&","(",h.base,")",",","&","(",h.high,")",",","__builtin",".","type_of","(",
      "__default_value","(","(",h.base,")","[",":","0","]",")",")",")"]
    else [h.base,"[",":",h.high,"]"]) ++ h.after ++ [";"]

def High.run (slot : String → Nat) (getInt : Words → Action Int)
    (use : Words → View → Words → Cmd) (h : High) (dst : Bool) : Cmd :=
  ThorSemantics.bind (ThorHeap.view (slot h.base)) fun v =>
  ThorSemantics.bind (getInt [h.high]) fun n =>
  ThorSemantics.bind (if dst then ThorTranslation.nativeSlice v (ThorTranslation.widen v.size 0)
    (ThorTranslation.widen v.size n) else project v 0 n) fun portion => use h.before portion h.after

theorem high (slot getInt use h) :
    High.run slot getInt use h true = High.run slot getInt use h false := by
  simp [High.run,ThorTranslation.slicing]

def arrayWords (dst : Bool) (x : String) (xs : Words) : Words :=
  let items := xs.intersperse ","
  [x,":="] ++ (if dst then ["(","[",toString xs.length,"]","type_of","(","__default_value",
    "(",xs.headD "",")",")","{"] ++ items ++ [";","}",")"] else ["["] ++ items ++ ["]"]) ++ [";"]

def array (eval : Words → Action Int) (store : Words → List Int → Cmd)
    (dst : Bool) (x : String) (xs : Words) : Cmd :=
  let read := fun i => eval [xs[i]?.getD ""]
  let ids := List.range xs.length
  ThorSemantics.bind (if dst then ThorExpr.push read [] ids else ThorExpr.values read ids) (store [x,":="])

theorem array_order (eval store x xs) :
    array eval store true x xs = array eval store false x xs := by simp [array,ThorExpr.ordered]


-- A scoped initializer can call into a sibling procedure or materialize
-- a list. The target saves the allocator before the initializer and
-- registers the final slot only after the initializer succeeds.
structure RangeMap where
  start : Nat
  finish : Nat
  variableName : String
  lo : Nat
  hi : Nat
  op : String
  operand : String
  produceAt : Words
  finishAt : Words

def RangeMap.key (r : RangeMap) := "__comprehension_" ++ toString r.start
def RangeMap.helper (r : RangeMap) := r.key ++ "_" ++ toString r.finish
def RangeMap.joinType (r : RangeMap) :=
  ["type_of","(","__default_value","(","true","?","(",toString r.lo,")",":","(",toString r.hi,")",")",")"]

def RangeMap.expr (r : RangeMap) (x : Words) :=
  x ++ [r.op] ++ if r.operand == r.variableName then x else [r.operand]

-- Both range forms bind their endpoints before entering the loop.
private def rangeSupport (helper v binder : String) (params joinTy lo hi expr produceAt finishAt : Words) : Part :=
  let l := v ++ "_low"
  let h := v ++ "_high"
  ⟨.generated,"range-builder",[helper,"::","proc","\"odin\"","("] ++ params ++ ["$","__Result",":","typeid",")","->",
    "__Result","{",v,":","[","dynamic","]","__meta",".","type_elem_type","(","__Result",")",";",l,":"] ++
    joinTy ++ ["="] ++ lo ++ [";",h,":"] ++ joinTy ++ ["="] ++ hi ++ [";",
    "for",binder,"in",l,"..<",h,"{","__comprehension",".","append_one","(","&",v,","] ++
    expr ++ [",","{"] ++ produceAt ++ [";","}",")",";","}",";","return","__Result","(",
    "__comprehension",".","finish_slice","(","&",v,",","{"] ++ finishAt ++ [";","}",")",")",";","}",";"]⟩

def RangeMap.support (r : RangeMap) : Part :=
  rangeSupport r.helper r.key r.variableName [] r.joinType [toString r.lo] [toString r.hi]
    (r.expr [r.variableName]) r.produceAt r.finishAt

-- A visit binding is a value even when its zero literal would be constant.
-- This witness occurs only inside the result type query.
private def visitWitness (ty : Words) : Words :=
  ["__default_value","(","("] ++ ty ++ [")","{","}",")"]

def RangeMap.tokens (dst : Bool) (r : RangeMap) :=
  if dst then [r.helper,"(","[","]","type_of","(","__default_value","("] ++
    r.expr (visitWitness r.joinType) ++ [")",")",")"]
  else ["["] ++ r.expr [r.variableName] ++ ["for",r.variableName,"in",toString r.lo,"..<",toString r.hi,"]"]

def RangeMap.run (r : RangeMap) (dst : Bool) (slot : Nat) (eval : Words → Action Int) : Cmd :=
  let f := fun i : Int => ThorSemantics.bind (eval (r.expr [toString i])) (fun n => done (some n))
  let xs := (List.range' r.lo (r.hi - r.lo)).map Int.ofNat
  ThorSemantics.bind (if dst then ThorControl.builder f [] xs else ThorControl.comprehension f xs)
    (allocate slot)

theorem range_finish (r : RangeMap) (slot eval) : r.run true slot eval = r.run false slot eval := by
  simp [RangeMap.run,ThorControl.finished]

-- A repeated expression with no use of the iteration variable. A
-- runtime bound is captured by value or by place, according to its
-- source declaration. Type queries do not evaluate the body.
structure FilledRange where
  start : Nat
  finish : Nat
  lo : Nat
  high : String
  ref : Bool
  qualified : Bool
  left : String
  op : String
  produceAt : Words
  finishAt : Words

def FilledRange.key (r : FilledRange) := "__comprehension_" ++ toString r.start
def FilledRange.helper (r : FilledRange) := r.key ++ "_" ++ toString r.finish

def FilledRange.support (r : FilledRange) : Part :=
  let hi := fetch "__capture_0" r.ref
  let lo := toString r.lo
  let ty := builtinPrefix r.qualified ++ ["type_of","(","__default_value","(","true","?","(",lo,")",":","("] ++
    hi ++ [")",")",")"]
  rangeSupport r.helper r.key "_" ["__capture_0",":","$","__Capture_0",","] ty [lo] hi
    ([r.left,r.op] ++ hi) r.produceAt r.finishAt

def FilledRange.expr (r : FilledRange) := [r.left,r.op,r.high]
def FilledRange.tokens (dst : Bool) (r : FilledRange) :=
  if dst then [r.helper,"("] ++ capture r.high r.ref ++ [",","[","]"] ++ builtinPrefix r.qualified ++
    ["type_of","(","__default_value","("] ++ r.expr ++ [")",")",")"]
  else ["["] ++ r.expr ++ ["for","_","in",toString r.lo,"..<",r.high,"]"]

def FilledRange.run (r : FilledRange) (dst : Bool) (slot : Nat) (eval : Words → Action Int) : Cmd :=
  ThorSemantics.bind (eval [r.high]) fun bound =>
    let f := fun _ : Int => ThorSemantics.bind (eval r.expr) (fun n => done (some n))
    let xs := (List.range' r.lo (bound.toNat - r.lo)).map Int.ofNat
    ThorSemantics.bind (if dst then ThorControl.builder f [] xs else ThorControl.comprehension f xs)
      (allocate slot)

theorem filled_finish (r : FilledRange) (slot eval) : r.run true slot eval = r.run false slot eval := by
  simp [FilledRange.run,ThorControl.finished]

theorem filled_empty (r : FilledRange) (slot eval s t bound) (dst : Bool)
    (h : eval [r.high] s = (.ok bound, t)) (empty : bound.toNat ≤ r.lo) :
    r.run dst slot eval s = allocate slot [] t := by
  cases dst <;> simp [FilledRange.run, ThorSemantics.bind,h,Nat.sub_eq_zero_of_le empty,
    ThorControl.builder,ThorControl.comprehension,done]

inductive Acquire where
  | call (fn : String)
  | invoke (fn arg : String)
  | build (r : RangeMap)
  | fill (r : FilledRange)

def Acquire.run (eval : Words → Action Int) (use : Words → Cmd) (slot : Nat)
    (x : String) (dst : Bool) : Acquire → Cmd
  | .invoke fn arg => use [x,":=",fn,"(",arg,")"]
  | .call fn => use [x,":=",fn,"(",")"]
  | .build r => r.run dst slot eval
  | .fill r => r.run dst slot eval

theorem acquire (eval use slot x a) :
    Acquire.run eval use slot x true a = Acquire.run eval use slot x false a := by
  cases a <;> simp [Acquire.run,range_finish,filled_finish]

def Acquire.render (dst : Bool) (i : Nat) (x : String) (constant : Bool) (a : Acquire) : Ledger :=
  let rhs := match a with
    | .invoke fn arg => [fn,"(",arg,")"]
    | .call fn => [fn,"(",")"]
    | .build r => r.tokens dst
    | .fill r => r.tokens dst
  let frame := ThorHeap.scopedTokens true i x (.fresh x 0 false)
  if dst then frame.take 1 ++ [⟨.rewrite,"acquire",[x,":="] ++ rhs ++ [";"]⟩] ++ frame.drop 2
  else [⟨.rewrite,"acquire",[x,"~",if constant then ":>" else ":="] ++ rhs ++ [";"]⟩]


-- Plain owned interpolations. Capture arguments are addresses, the
-- helper reads them in field order and returns an independent string.
structure Hole where
  text : String
  name : String
  castString : Bool
  capture : Option Nat

def Hole.source (h : Hole) :=
  h.text ++ "{" ++ (if h.castString then "string(" ++ h.name ++ ")" else h.name) ++ "}"

def Hole.expr (h : Hole) (v : Words) :=
  if h.castString then ["string","("] ++ v ++ [")"] else v

def Hole.write (buf : String) (h : Hole) (i : Nat) (byRef := true) (grouped := false) :=
  let id := "__owned_value_" ++ toString (i+1)
  let v := match h.capture with
    | some n => ["(","__capture_" ++ toString n] ++ (if byRef then ["^"] else []) ++ [")"]
    | none => [h.name]
  ["__format",".","buffer_write_string","(","&",buf,",",quoted h.text,")",";",id,":="] ++
  h.expr v ++ [";","__format",".","write_spec","(","&",buf,".","builder",",",id,",",
   "grouping","=",toString grouped,",","width","=","0",",","align","=",".","Right",",","fill","=","' '",",",
   "verb","=","'v'",",","precision","=","-","1",",","plus","=","false",",","space","=","false",",",
   "zero","=","false",",","alternate","=","false",")",";"]

structure Format where
  start : Nat
  finish : Nat
  result : String
  fields : List Hole
  tail : String

def Format.key (f : Format) := "__format_" ++ toString f.start
def Format.helper (f : Format) := f.key ++ "_" ++ toString f.finish
def Format.captured (f : Format) := f.fields.filter (·.capture.isSome)
def Format.valid (f : Format) :=
  !f.fields.isEmpty && f.fields.filterMap Hole.capture == List.range f.captured.length &&
    (f.captured.map Hole.name).eraseDups.length == f.captured.length

def Format.support (f : Format) : Part :=
  let buf := f.key ++ "_builder"
  ⟨.generated,"owned-format",[f.helper,"::","proc","\"odin\"","("] ++
    sep (f.captured.zipIdx.map fun (_,i) =>
      ["__capture_" ++ toString i,":","$","__Capture_" ++ toString i]) ++
    [")","->","string","{",buf,":","__format",".","Buffer","=","---",";",
     "__format",".","buffer_init","(","&",buf,")",";","defer","__format",".","buffer_destroy","(",
     "&",buf,")",";"] ++ f.fields.zipIdx.flatMap (fun (h,i) => h.write buf i) ++
    ["__format",".","buffer_write_string","(","&",buf,",",quoted f.tail,")",";","return","__format",".",
     "buffer_owned_text","(","&",buf,")",";","}",";"]⟩

def Format.tokens (dst : Bool) (f : Format) :=
  [f.result,":="] ++ if dst then [f.helper,"("] ++
    sep (f.captured.map fun h => ["&","(",h.name,")"]) ++ [")",";"]
  else ["f",quoted (String.join (f.fields.map Hole.source) ++ f.tail),";"]

def Format.run (eval : Words → Action Int) (format : List String → List Int → Action (List Int))
    (slot : Nat) (dst : Bool) (f : Format) : Cmd :=
  let read := fun i => match f.fields[i]? with
    | some h => eval (h.expr [h.name])
    | none => stop .rejected
  let ids := List.range f.fields.length
  ThorSemantics.bind (if dst then ThorExpr.push read [] ids else ThorExpr.values read ids)
    fun xs => ThorSemantics.bind (format (f.fields.map Hole.text ++ [f.tail]) xs) (allocate slot)

theorem format_order (eval format slot f) :
    Format.run eval format slot true f = Format.run eval format slot false f := by
  simp [Format.run,ThorExpr.ordered]


-- Parallel updates to distinct local Integer slots. Source evaluation
-- snapshots all right sides before any publication. The emitted helpers
-- clone existing values, evaluate binary operators into independent
-- temporaries and only then destroy and replace the destination values.
-- Exact arithmetic and independent copies are runtime interface premises.
inductive NumberValue where
  | literal (digits : String)
  | clone (name : String)
  | binary (start finish : Nat) (left op right : String)

def NumberValue.source : NumberValue → Words
  | .literal digits => [digits]
  | .clone name => [name]
  | .binary _ _ x op y => [x,op,y]

def numberHelper (k h : Nat) := "__big_operator_" ++ toString k ++ "_" ++ toString h

def NumberValue.emit (ty : Words) : NumberValue → Words
  | .literal digits => ["__big",".","literal_integer","(",quoted digits,")"]
  | .clone name => ["__big",".","compiler_clone","(",name,")"]
  | .binary k h x _ y => [numberHelper k h,"(","&","(",x,")",",","&","(",y,")",","] ++ ty ++ [")"]

def NumberValue.helper : NumberValue → Ledger
  | .binary k h _ op _ =>
    let operand := fun (i : String) => "__big_operand_" ++ toString k ++ "_" ++ i
    let save := fun i => [operand i,":","__Result","=","__big",".","compiler_clone","(","(",
      "__capture_" ++ i,"^",")",")",";","defer","__big",".","compiler_destroy","(","&",operand i,")",";"]
    [⟨.generated,"integer-operator",[numberHelper k h,"::","proc","\"odin\"","(","__capture_0",":",
       "$","__Capture_0",",","__capture_1",":","$","__Capture_1",",","$","__Result",":","typeid",")",
       "->","__Result","{","when","__Result","==","__big",".","Integer","||","__Result","==","__big",
       ".","Rational","{"] ++ save "0" ++ save "1" ++ ["return","__big",".","binary","(",operand "0",
       ",",operand "1",",",quoted op,")",";","}","else","{","return","(","__capture_0","^",")",op,
       "(","__capture_1","^",")",";","}",";","}",";"]⟩]
  | _ => []

structure NumberUpdate where
  site : Nat
  initial : Bool
  entries : List (String × NumberValue)

def NumberUpdate.valid (u : NumberUpdate) :=
  let names := u.entries.map Prod.fst
  !names.isEmpty && names.eraseDups.length == names.length && u.entries.all fun (_,v) =>
    match v with
    | .literal s => u.initial && !s.isEmpty && s.toList.all Char.isDigit
    | .clone _ => !u.initial
    | .binary k h _ op _ => !u.initial && k < h && ["+","-","*"].contains op

def NumberUpdate.tokens (dst : Bool) (u : NumberUpdate) : Words :=
  let names := (u.entries.map Prod.fst).intersperse ","
  if !dst then names ++ (if u.initial then [":","Integer"] else []) ++ ["="] ++
    sep (u.entries.map fun (_,v) => v.source) ++ [";"]
  else if u.initial then names ++ [":","__big",".","Integer","="] ++
    sep (u.entries.map fun (_,v) => v.emit []) ++ [";"]
  else
    let id := fun (role : String) (i : Nat) =>
      "__big_" ++ role ++ "_" ++ toString u.site ++ "_" ++ toString i
    let lhs := id "target"
    let rhs := id "rhs"
    ["{"] ++ u.entries.zipIdx.flatMap (fun ((x,_),i) => [lhs i,":=","&","(",x,")",";"]) ++
    u.entries.zipIdx.flatMap (fun ((_,v),i) =>
      let ty := ["type_of","(",lhs i,"^",")"]
      [rhs i,":"] ++ ty ++ ["="] ++ v.emit ty ++ [";"]) ++
    u.entries.zipIdx.flatMap (fun (_,i) => ["__big",".","compiler_destroy","(","&","(",lhs i,"^",")",")",
      ";",lhs i,"^","=",rhs i,";"]) ++ ["}",";"]

def commitNumbers (put : String → Int → Cmd) : List String → List Int → Cmd
  | [], [] => done ()
  | x::xs, v::vs => ThorSemantics.seq (put x v) (commitNumbers put xs vs)
  | _, _ => stop .rejected

def NumberUpdate.run (eval : Words → Action Int) (put : String → Int → Cmd)
    (dst : Bool) (u : NumberUpdate) : Cmd :=
  let read := fun i => match u.entries[i]? with
    | some (_,v) => eval v.source
    | none => stop .rejected
  let ids := List.range u.entries.length
  ThorSemantics.bind (if dst then ThorExpr.push read [] ids else ThorExpr.values read ids)
    (commitNumbers put (u.entries.map Prod.fst))

theorem snapshot_before_commit (eval put u) :
    NumberUpdate.run eval put true u = NumberUpdate.run eval put false u := by
  simp [NumberUpdate.run,ThorExpr.ordered]

-- Temporary interpolations distinguish a value iterator capture from an
-- address capture. The scope owns the formatted string through the print.
structure PrintField where
  text : String
  name : String
  byRef : Bool
  grouped : Bool

structure PrintSite where
  start : Nat
  finish : Nat
  a : Nat
  b : Nat
  ordinal : Nat
  fields : List PrintField
  tail : String
  ending : String

def PrintSite.fn (p : PrintSite) :=
  "__fstring_expression_" ++ toString p.start ++ "_" ++ toString p.finish

def PrintSite.content (p : PrintSite) :=
  String.join (p.fields.map fun h => h.text ++ "{" ++ h.name ++ (if h.grouped then ":," else "") ++ "}") ++ p.tail

def PrintSite.tokens (dst : Bool) (p : PrintSite) : Words :=
  if dst then [p.fn,"("] ++ sep (p.fields.map fun h =>
    if h.byRef then ["&","(",h.name,")"] else [h.name]) ++ [")",";"]
  else ["print","(","f",quoted p.content,",","end","=",p.ending,")",";"]

def PrintSite.support (p : PrintSite) : Part :=
  let id := "__format_" ++ toString p.a
  let fn := id ++ "_" ++ toString p.b ++ "_temporary"
  let buf := id ++ "_builder"
  let scopeName := "__fstrings_" ++ toString p.start
  let capture := fun (i : Nat) => "__capture_" ++ toString i
  let args := sep (p.fields.zipIdx.map fun (_,i) => [capture i,":","$","__Capture_" ++ toString i])
  ⟨.generated,"print-scope",[fn,"::","proc","\"odin\"","("] ++ args ++
    [",","__fstring_scope",":","^","__temporaries",".","Scope",")","->","string","{",
     buf,":","__format",".","Buffer","=","---",";","__format",".","buffer_init","(","&",buf,")",";",
     "defer","__format",".","buffer_destroy","(","&",buf,")",";"] ++
    p.fields.zipIdx.flatMap (fun (h,i) =>
      Hole.write buf ⟨h.text,h.name,false,some i⟩ i h.byRef h.grouped) ++
    ["__format",".","buffer_write_string","(","&",buf,",",quoted p.tail,")",";","return","__format",".",
     "buffer_owned_text","(","&",buf,")",";","}",";",p.fn,"::","proc","\"odin\"","("] ++ args ++
    [")","{",scopeName ++ "_entries",":","[","1","]","__temporaries",".","Entry",";",
     scopeName ++ "_scope",":","__temporaries",".","Scope","=","{","entries","=",scopeName ++ "_entries",
     "[",":","]",";","}",";","__fstring_scope",":=","&",scopeName ++ "_scope",";","defer","__temporaries",
     ".","destroy","(","__fstring_scope",")",";",qual p.ordinal,".","print","(","__temporaries",".","capture",
     "(","__fstring_scope",",",fn,"("] ++
    sep (p.fields.zipIdx.map fun (h,i) => if h.byRef then [capture i] else ["(",capture i,")"]) ++
    [",","__fstring_scope",")",")",",","end","=",p.ending,")",";","}",";"]⟩

def PrintSite.run (eval : Words → Action Int) (send : Words → List Int → Cmd)
    (dst : Bool) (p : PrintSite) : Cmd :=
  let read := fun i => match p.fields[i]? with
    | some h => eval [h.name]
    | none => stop .rejected
  let ids := List.range p.fields.length
  ThorSemantics.bind (if dst then ThorExpr.push read [] ids else ThorExpr.values read ids)
    (send ["thor:basic","print",p.content,p.ending])

theorem print_order (eval send p) :
    PrintSite.run eval send true p = PrintSite.run eval send false p := by
  simp [PrintSite.run,ThorExpr.ordered]

end ThorLibrary

/- A compile-time string is a byte sequence. Its length and the emission
   limit are byte counts, independent of the number of Unicode scalars.
   Source operands here are closed constants. No runtime effects may be
   dropped or moved to make the rewrite applicable. -/
namespace ThorText
open ThorAccounting
abbrev Bytes := List UInt8
abbrev Words := List String

def copies (xs : Bytes) : Nat → Bytes
  | 0 => []
  | n+1 => xs ++ copies xs n

theorem copies_size (xs : Bytes) (n : Nat) :
    (copies xs n).length = xs.length * n := by
  induction n <;> simp_all [copies,Nat.mul_succ,Nat.add_comm]

theorem twice (xs : Bytes) (n : Nat) :
    copies (xs ++ xs) n = copies xs (2*n) := by
  induction n <;> simp_all [copies,Nat.mul_succ,List.append_assoc]

-- At bit i the remaining count has already been shifted right by i.
-- The low bit selects this chunk. Do not double the chunk after the
-- last set bit, even in a full-width 128-round helper.
def chunks : Nat → Bytes → Nat → Bytes
  | 0, _, _ => []
  | k+1, xs, n =>
    (if n % 2 = 1 then xs else []) ++
    chunks k (if n / 2 = 0 then [] else xs ++ xs) (n / 2)

theorem binary_exact (bits : Nat) (xs : Bytes) (n : Nat) (fits : n < 2^bits) :
    chunks bits xs n = copies xs n := by
  induction bits generalizing xs n with
  | zero =>
    simp at fits
    simp [fits,copies,chunks]
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    have sub : n/2 < 2^k := by omega
    rw [chunks,ih _ _ sub]
    have even : copies (if n / 2 = 0 then [] else xs ++ xs) (n/2) = copies xs (2*(n/2)) := by
      split
      · rename_i h; simp [h,copies]
      · exact twice _ _
    rw [even]
    split
    · rw [← copies]; congr 1; omega
    · rw [List.nil_append]; congr 1; omega

theorem quota (size n limit : Nat) :
    (size = 0 ∨ n ≤ limit / max size 1) ↔ size * n ≤ limit := by
  by_cases h : size = 0
  · simp [h]
  have positive : 0 < size := by omega
  simp [h,Nat.max_eq_left positive,Nat.le_div_iff_mul_le positive,Nat.mul_comm]

structure Site where
  id : String
  base : Words
  count : Words
  swapped : Bool
  digits : Nat
  countOffset : Nat
  literal : Option Nat
  deriving DecidableEq

def Site.valid (s : Site) : Bool :=
  0 < s.digits && s.digits ≤ 128 && match s.literal with
    | none => s.digits == 128
    | some n => s.count == [toString n] && n < 2 ^ s.digits

def Site.source (s : Site) :=
  if s.swapped then s.count ++ ["*"] ++ s.base else s.base ++ ["*"] ++ s.count

-- The input reader has checked each private chunk, bit test, diagnostic,
-- declaration, fallback and accumulator. The compact form retains the
-- observed bit count, operands, scope and final helper name.
def Site.support (s : Site) (global : Bool) : Part :=
  ⟨.generated,"repetition-helper",[if global then "<constant-repeat>" else "<local-repeat>",
     s.id,toString s.digits,toString s.countOffset,"<base>"] ++ s.base ++ ["<count>"] ++ s.count ++ ["<end>",";"]⟩

structure Environment where
  text : Words → Bytes
  number : Words → Int

def Site.eval (s : Site) (e : Environment) (dst : Bool) : Option Bytes :=
  let xs := e.text s.base
  let raw := (s.literal.map Int.ofNat).getD (e.number s.count)
  let n := raw.toNat
  if 0 ≤ raw ∧ raw < 2^128 then
    if dst then
      if xs.length = 0 ∨ n ≤ 16777216 / max xs.length 1 then some (chunks s.digits xs n) else none
    else if xs.length * n ≤ 16777216 then some (copies xs n) else none
  else none

theorem checked (s : Site) (e : Environment) (ok : s.valid) :
    s.eval e true = s.eval e false := by
  have small (r : Int) (h : r = (s.literal.map Int.ofNat).getD (e.number s.count))
      (bound : r < 2^128) : r.toNat < 2^s.digits := by
    cases lit : s.literal with
    | none =>
      have full : s.digits = 128 := by simp [Site.valid,lit] at ok; exact ok.2
      rw [full]; simp only [Nat.reducePow,Int.reducePow] at bound ⊢; omega
    | some n =>
      simp [lit] at h
      rw [h,Int.toNat_natCast]
      simp [Site.valid,lit] at ok
      exact ok.2.2
  unfold Site.eval
  generalize eq : (s.literal.map Int.ofNat).getD (e.number s.count) = r
  by_cases h : 0 ≤ r ∧ r < 2^128
  · simp only [ite_eq_left h,ite_true, Bool.false_eq_true, ite_false,quota,binary_exact _ _ _ (small r eq.symm h.2)]
  · simp only [ite_eq_right h]

-- Render the helper for a parent only after all the helpers used in
-- its base. Reuse their values rather than asking an oracle to assign a
-- meaning to a generated identifier.
inductive Constant where
  | leaf (token : String)
  | group (value : Constant)
  | join (a b : Constant)
  | repeatOf (site : Site) (value : Constant)

def Constant.tokens (dst : Bool) : Constant → Words
  | .leaf x => [x]
  | .group x => ["("] ++ x.tokens dst ++ [")"]
  | .join x y => x.tokens dst ++ ["+"] ++ y.tokens dst
  | .repeatOf s x => if dst then [s.id] else ({s with base := x.tokens dst} : Site).source

def Constant.dependencies : Constant → List Site
  | .leaf _ => []
  | .group x => x.dependencies
  | .join x y => x.dependencies ++ y.dependencies
  | .repeatOf s x => x.dependencies ++ [{s with base := x.tokens true}]

def Constant.eval (e : Environment) (dst : Bool) : Constant → Option Bytes
  | .leaf x => some (e.text [x])
  | .group x => x.eval e dst
  | .join x y => do
      let a ← x.eval e dst
      let b ← y.eval e dst
      return a ++ b
  | .repeatOf s x => do
      let base ← x.eval e dst
      if s.valid then s.eval {e with text := fun _ => base} dst else none

theorem composed (e : Environment) (x : Constant) : x.eval e true = x.eval e false := by
  induction x with
  | leaf => rfl
  | group x ih => exact ih
  | join x y a b => simp only [Constant.eval,a,b]
  | repeatOf s x ih =>
    simp only [Constant.eval,ih]
    cases x.eval e false with
    | none => rfl
    | some base =>
      change (if s.valid then s.eval {e with text := fun _ => base} true else none) = _
      by_cases h : s.valid
      · exact (ite_eq_left h).trans ((checked s _ h).trans (ite_eq_left h).symm)
      · simp [h]

inductive Piece where
  | native (xs : Words)
  | constant (x : Constant)

def Piece.sites : Piece → List Site
  | .native _ => []
  | .constant x => x.dependencies

def Piece.tokens (dst : Bool) : Piece → Words
  | .native xs => xs
  | .constant x => x.tokens dst

def observations (e : Environment) (dst : Bool) (xs : List Piece) :=
  xs.flatMap fun p => match p with
    | .native _ => []
    | .constant x => [x.eval e dst]

theorem preserved (e : Environment) (xs : List Piece) :
    observations e true xs = observations e false xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    cases p <;> simp_all [observations,composed]

end ThorText

namespace ThorLibrary
open ThorAccounting ThorSemantics

-- The input header is read once. Index order, early errors and the
-- contents of every successful read are observable. The synthetic
-- type_of and first witnesses below do not read element zero.
structure SliceMap where
  start : Nat
  finish : Nat
  result : String
  immutable : Bool
  source : String
  variableName : String
  op : String
  operand : String
  produceAt : Words
  finishAt : Words

def SliceMap.key (r : SliceMap) := "__comprehension_" ++ toString r.start
def SliceMap.helper (r : SliceMap) := r.key ++ "_" ++ toString r.finish
def SliceMap.expr (r : SliceMap) (x : Words) :=
  x ++ [r.op] ++ if r.operand == r.variableName then x else [r.operand]

def captureFormal := ["__capture_0",":","$","__Capture_0"]
def capturedValue := ["(","__capture_0","^",")"]

def SliceMap.support (r : SliceMap) : Part :=
  let v := r.key
  ⟨.generated,"slice-builder",[r.helper,"::","proc","\"odin\"","("] ++ captureFormal ++
    [",","$","__Result",":","typeid",")","->","__Result","{",v,":","[","dynamic","]",
     "__meta",".","type_elem_type","(","__Result",")",";","for",r.variableName,"in"] ++
    capturedValue ++ ["{","__comprehension",".","append_one","(","&",v,","] ++
    r.expr [r.variableName] ++ [",","{"] ++ r.produceAt ++ [";","}",")",";","}",";","return","__Result","(",
    "__comprehension",".","finish_slice","(","&",v,",","{"] ++ r.finishAt ++ [";","}",")",")",";","}",";"]⟩

def SliceMap.tokens (dst : Bool) (r : SliceMap) : Words :=
  if dst then [r.result,":=",r.helper,"(","&","(",r.source,")",",","[","]","type_of","(","__default_value","("] ++
    r.expr (visitWitness ["type_of","(","__comprehension",".","first","(",r.source,")",")"]) ++ [")",")",")",";"]
  else [r.result,if r.immutable then ":>" else ":=","["] ++ r.expr [r.variableName] ++
    ["for",r.variableName,"in",r.source,"]",";"]

def SliceMap.run (r : SliceMap) (slot : String → Nat) (eval : Words → Action Int) (dst : Bool) : Cmd :=
  ThorSemantics.bind (ThorHeap.view (slot r.source)) fun view =>
    let ids := (List.range view.size).map Int.ofNat
    let read := fun i => ThorSemantics.bind (readAt view i) fun x =>
      ThorSemantics.bind (eval (r.expr [toString x])) fun v => done (some v)
    ThorSemantics.bind (if dst then ThorControl.builder read [] ids else ThorControl.comprehension read ids)
      (allocate (slot r.result))

theorem slice_finish (r : SliceMap) (slot eval) : r.run slot eval true = r.run slot eval false := by
  simp [SliceMap.run,ThorControl.finished]

-- Success carries the ordered value identities of every non-status
-- result. One captured argument and a final Boolean status.
structure PanicResult where
  start : Nat
  finish : Nat
  lhs : Words
  bindOp : String
  callee : String
  argument : String
  parens : Bool
  message : String
  location : Words

def PanicResult.helper (p : PanicResult) := "__or_panic_" ++ toString p.start ++ "_" ++ toString p.finish
def PanicResult.ids (p : PanicResult) := List.range ((p.lhs.length + 1) / 2)
def PanicResult.call (p : PanicResult) (value : Words) := [p.callee,"("] ++ value ++ [")"]
def PanicResult.support (p : PanicResult) : Part :=
  let ty := fun i : Nat => "__Result_" ++ toString i
  let k := "__optional_" ++ toString p.start
  let values := sep (p.ids.map fun i => [k ++ "_value_" ++ toString i])
  let status := k ++ "_status"
  ⟨.generated,"status-helper",[p.helper,"::","proc","\"odin\"","("] ++ captureFormal ++
   p.ids.flatMap (fun i => [",","$",ty i,":","typeid"]) ++ [")","->","("] ++
   sep (p.ids.map fun i => [ty i]) ++ [")","{"] ++ values ++ [",",status,":="] ++
   p.call capturedValue ++ [";","if","!","__optional",".","succeeded","(",status,")","{","__optional",".",
   "failure","(",status,",",p.message,",","{"] ++ p.location ++ [";","}",",","false",")",";","}",";","return"] ++
   values ++ [";","}",";"]⟩

def PanicResult.tokens (dst : Bool) (p : PanicResult) :=
  p.lhs ++ [if dst && p.bindOp == ":>" then ":=" else p.bindOp] ++ (if p.parens then ["("] else []) ++
  (if dst then [p.helper,"(","&","(",p.argument,")"] ++ p.ids.flatMap (fun i =>
    [",","__meta",".","type_proc_return_type","(","type_of","(","__meta",".","procedure_of","("] ++
    p.call [p.argument] ++ [")",")",",",toString i,")"]) ++ [")"]
   else p.call [p.argument] ++ ["or_panic"]) ++ (if p.parens then [")"] else []) ++ [";"]

def PanicResult.run (p : PanicResult) (attempt : Words → Action (Option (List Int)))
    (use : Words → List Int → Cmd) (dst : Bool) : Cmd :=
  let result := attempt (p.call [p.argument])
  let store := use (p.lhs ++ [if p.bindOp == ":>" then ":=" else p.bindOp])
  if dst then ThorSemantics.bind (ThorSemantics.bind result fun o =>
     match o with | none => stop .trap | some xs => done xs) store
  else ThorSemantics.bind result fun o =>
     match o with | none => stop .trap | some xs => store xs

theorem status_once (p : PanicResult) (attempt use) :
    p.run attempt use true = p.run attempt use false := by
  simp only [PanicResult.run,ite_true,Bool.false_eq_true,ite_false]
  rw [funext (associate _ _ _)]
  congr 1
  funext r
  cases r <;> rfl

end ThorLibrary

namespace ThorLibrary
open ThorAccounting ThorSemantics

/-- A noncapturing comparator whose element type is bound by an
    enclosing constrained slice argument. Its only free name is the
    type variable. A different operator, reversed operands, or calling
    the default when an explicit argument is supplied is observable. -/
structure Comparator where
  name : String
  dataName : String
  collection : String
  element : String
  formal : String
  left : String
  right : String
  op : String
  helper : String
  trailing : Bool
  deriving DecidableEq

def Comparator.signature (c : Comparator) (generic : Bool) : Words :=
  ["proc","(",c.left,",",c.right,":"] ++ (if generic then ["$"] else []) ++ [c.element,")","->","bool"]

def Comparator.code (c : Comparator) := ["{","return",c.left,c.op,c.right,";","}"]

def Comparator.heading (c : Comparator) (dst : Bool) : Words :=
  ["proc","(",c.dataName,":","$",c.collection,"/","[","]","$",c.element,",",c.formal,
   if dst then ":" else ":="] ++ c.signature false ++ (if dst then [] else c.code) ++
    (if c.trailing then [","] else []) ++ [")","->","[","]",c.element]

def Comparator.lift (c : Comparator) : Part :=
  ⟨.generated,"default-comparator",[c.helper,"::"] ++ c.signature true ++ c.code ++ [";"]⟩

def Comparator.close (c : Comparator) (dst : Bool) (specialize : String → String → α)
    (provided : Option α) : α :=
  if dst then
    match provided with
    | some op => op
    | none => specialize c.element c.op
  else provided.getD (specialize c.element c.op)

theorem comparator_default (c : Comparator) (f : String → String → α) (explicit : Option α) :
    c.close true f explicit = c.close false f explicit := by cases explicit <;> rfl

theorem explicit_replaces (c : Comparator) (f g : String → String → α) (x : α) :
    c.close true f (some x) = c.close false g (some x) := rfl

structure DefaultCall where
  comparison : Comparator
  dest : String
  arg : Words

def DefaultCall.tokens (x : DefaultCall) (dst : Bool) :=
  [x.dest,":=",x.comparison.name,"("] ++ x.arg ++
    (if dst then [",",x.comparison.formal,"=",x.comparison.helper] else []) ++ [")",";"]

def DefaultCall.run (x : DefaultCall) (dst : Bool) (evaluate : Words → Action Int)
    (invoke : Words → List Int → Cmd) : Cmd :=
  let c := x.comparison
  let op := c.close dst (fun a b => [c.name,c.formal,a,b]) none
  let call := fun v => invoke (x.dest :: op) [v]
  if dst then fun s => match evaluate x.arg s with
    | (.error r,t) => (.error r,t)
    | (.ok v,t) => call v t
  else ThorSemantics.bind (evaluate x.arg) call

theorem default_once (x : DefaultCall) (evaluate invoke) :
    x.run true evaluate invoke = x.run false evaluate invoke := by
  funext s
  simp only [DefaultCall.run,comparator_default,ThorSemantics.bind,ite_true,Bool.false_eq_true,ite_false]
  rcases evaluate x.arg s with ⟨r,t⟩
  cases r <;> rfl

end ThorLibrary

namespace ThorLibrary
open ThorAccounting ThorSemantics

-- The two operands are simple references. A parameter is captured by
-- value. A mutable local is captured by address and read in the helper.
structure Subscript where
  start : Nat
  finish : Nat
  base : String
  bound : String
  baseRef : Bool
  boundRef : Bool
  result : String
  location : Words

def Subscript.key (h : Subscript) := "__access_" ++ toString h.start
def Subscript.helper (h : Subscript) := h.key ++ "_" ++ toString h.finish

def Subscript.support (h : Subscript) : Part :=
  let b := h.key ++ "_base"
  let i := h.key ++ "_bound_0"
  ⟨.generated,"index-helper",[h.helper,"::","proc","\"odin\"","(","__capture_0",":","$","__Capture_0",",",
    "__capture_1",":","$","__Capture_1",",","$","__Result",":","typeid",")","->","__Result","{",
    b,":="] ++ fetch "__capture_0" h.baseRef ++ [";",i,":="] ++ fetch "__capture_1" h.boundRef ++
    [";","return","(",b,")","[","__sequence",".","normalize","(","len","(",b,")",",",i,",","{"] ++
    h.location ++ [";","}",",","checked","=","true",")","]",";","}",";"]⟩

def Subscript.tokens (dst : Bool) (h : Subscript) :=
  (if h.result == "" then ["return"] else [h.result,":="]) ++
  (if dst then [h.helper,"("] ++ capture h.base h.baseRef ++ [","] ++ capture h.bound h.boundRef ++
    [",","type_of","(","__sequence",".","element","(",h.base,")",")",")"]
   else [h.base,"[",h.bound,"]"]) ++ [";"]

def Subscript.atIndex (v : View) (n : Int) : Action Int :=
  ThorSemantics.bind (ThorTranslation.nativeLocation v (ThorTranslation.widen v.size n) false)
    fun j s => match (contents s v.header)[j]? with
      | some x => (.ok x,s)
      | none => (.error .invalid,s)

theorem numeric_access (v : View) (n : Int) : Subscript.atIndex v n = readAt v n := by
  simp only [Subscript.atIndex,readAt,ThorTranslation.location] <;> rfl

def Subscript.load (h : Subscript) (slot : String → Nat) (eval : Words → Action Int) (dst : Bool) : Action Int :=
  if dst then
    ThorSemantics.bind (ThorHeap.view (slot h.base)) fun saved =>
    ThorSemantics.bind (eval [h.bound]) (atIndex saved)
  else index (ThorHeap.view (slot h.base)) (eval [h.bound])

theorem subscript_once (h : Subscript) (slot eval) :
    h.load slot eval true = h.load slot eval false := by
  simp only [Subscript.load,index,ite_true,Bool.false_eq_true,ite_false]
  have eq : Subscript.atIndex = readAt := by funext v n; exact numeric_access v n
  rw [eq]

def Subscript.run (h : Subscript) (slot : String → Nat) (eval : Words → Action Int)
    (store : Words → List Int → Cmd) (dst : Bool) : Cmd :=
  ThorSemantics.bind (h.load slot eval dst) fun n =>
    if h.result == "" then stop (.returned [.num n]) else store [h.result] [n]

theorem subscript (h : Subscript) (slot eval store) :
    h.run slot eval store true = h.run slot eval store false := by
  simp only [Subscript.run,subscript_once]

end ThorLibrary
