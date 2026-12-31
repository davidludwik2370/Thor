import ThorCompose

/- Compositional translation of resolved statement contexts. Inherited
   expressions and primitive statements denote arbitrary actions. The same
   syntax in the same environment must have the same meaning. In particular
   a primitive may modify the world, trap, or use the current call table. -/
namespace ThorFlow
open ThorSemantics ThorAccounting
abbrev Words := List String
abbrev Calls := String → Cmd

-- Named value results occupy fresh local places. Flattening here describes
-- the order of logical values, never ABI offsets or padding. An aggregate
-- member has a path that cannot be an identifier at the root of a frame.
abbrev ResultSlots := List (String × Ty)

def valueType : ThorIdentity.TypeTerm → Bool
  | .alias _ t | .named _ _ t | .specialization _ t => valueType t
  | .atom n _ _ => ["bool","int","uint","rune","u8","u16","u32","u64","u128",
      "i8","i16","i32","i64","i128"].contains n
  | .enumeration _ _ => true
  | .fixed _ t | .structureOf t => valueType t
  | .field n t tail => n != "" && n != "_" && valueType t && valueType tail
  | .empty => true
  | _ => false

def resultSlots (root : String) : ThorIdentity.TypeTerm → ResultSlots
  | .alias _ t | .named _ _ t | .specialization _ t | .structureOf t => resultSlots root t
  | .atom n _ _ => [(root, if n == "bool" then .boolean else .integer)]
  | .enumeration _ _ => [(root,.integer)]
  | .fixed n t => (List.range n).flatMap fun i => resultSlots (root ++ "." ++ toString i) t
  | .field n t tail =>
      resultSlots (if root == "" then n else root ++ "." ++ n) t ++ resultSlots root tail
  | _ => []

def zeroValue : Ty → Scalar
  | .integer => .num 0
  | .boolean => .bit false

def initResults (slot : String → Nat) (xs : ResultSlots) : Cmd := fun s =>
  (.ok (), {s with vars := xs.map (fun x => (slot x.1, zeroValue x.2)) ++ s.vars})

theorem initialized (slot : String → Nat) (xs : ResultSlots) (s : World)
    (x : String) (t : Ty) :
    load (slot x) t (initResults slot ((x,t)::xs) s).2 =
      (.ok (zeroValue t), (initResults slot ((x,t)::xs) s).2) := by
  cases t <;> simp [initResults, load, zeroValue, Scalar.ty]

-- Thor takes a single snapshot at the exit. Native Odin loads slots
-- successively. Reading cannot change a later slot or trigger cleanup.
def snapshot (slot : String → Nat) (s : World) : ResultSlots → Option (List Scalar)
  | [] => some []
  | (x,t)::xs => do
      let v ← s.vars.lookup (slot x)
      if v.ty = t then return v :: (← snapshot slot s xs) else none

def copyValues (slot : String → Nat) : ResultSlots → Action (List Scalar)
  | [] => done []
  | (x,t)::xs => ThorSemantics.bind (load (slot x) t) fun v =>
      ThorSemantics.bind (copyValues slot xs) fun vs => done (v::vs)

theorem copies_snapshot (slot : String → Nat) (s : World) (xs : ResultSlots) :
    copyValues slot xs s =
      (match snapshot slot s xs with
       | none => (.error .rejected, s)
       | some vs => (.ok vs, s)) := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    simp only [copyValues, ThorSemantics.bind, load, snapshot]
    cases s.vars.lookup (slot x) with
    | none => rfl
    | some v =>
      by_cases h : v.ty = t <;> cases h' : snapshot slot s tail <;> simp [h, ih, h', done]

def nativeExit (slot : String → Nat) (xs : ResultSlots) (dst : Bool) : Cmd :=
  if dst then ThorSemantics.bind (copyValues slot xs) fun vs => stop (.returned vs)
  else fun s => match snapshot slot s xs with
    | none => (.error .rejected,s)
    | some vs => (.error (.returned vs),s)

theorem named_exit (slot : String → Nat) (xs : ResultSlots) :
    nativeExit slot xs true = nativeExit slot xs false := by
  funext s
  simp only [nativeExit, Bool.false_eq_true, ↓reduceIte, ThorSemantics.bind, copies_snapshot]
  cases snapshot slot s xs <;> rfl

theorem result_before_cleanup (slot : String → Nat) (xs : ResultSlots) (s t : World)
    (vs : List Scalar) (cleanup : Cmd) (dst : Bool)
    (h : snapshot slot s xs = some vs) (ok : cleanup s = (.ok (),t)) :
    scope (nativeExit slot xs dst) cleanup s = (.error (.returned vs),t) := by
  cases dst <;> simp [nativeExit,scope,unwind,ThorSemantics.bind,h,ok,copies_snapshot,stop]

-- A [dynamic; N]T owns its elements inline. A logical value observes its
-- length and only the live prefix. Do not turn this into an ordinary [N]T
-- or apply it to [dynamic]T, whose storage can escape through a header.
-- This separate exit lemma does not authorize operations in a body.
namespace InlineResult

def supported : ThorIdentity.TypeTerm → Bool
  | .alias _ t | .named _ _ t | .specialization _ t | .structureOf t
  | .fixed _ t | .inlineBuffer _ t => supported t
  | .field n t tail => n != "" && n != "_" && supported t && supported tail
  | other => valueType other

def length (slot : String → Nat) (s : World) (root : String) (cap : Nat) : Option Nat :=
  match s.vars.lookup (slot (root ++ ".#len")) with
  | some (.num n) => if 0 ≤ n ∧ n.toNat ≤ cap then some n.toNat else none
  | _ => none

def places (slot : String → Nat) (s : World) (root : String) :
    ThorIdentity.TypeTerm → Option ResultSlots
  | .alias _ t | .named _ _ t | .specialization _ t | .structureOf t => places slot s root t
  | .field n t rest => do
      let first ← places slot s (if root == "" then n else root ++ "." ++ n) t
      return first ++ (← places slot s root rest)
  | .fixed n t => do
      let rows ← (List.range n).mapM fun i => places slot s (root ++ "." ++ toString i) t
      return rows.flatten
  | .inlineBuffer cap t => do
      let size ← length slot s root cap
      let rows ← (List.range size).mapM fun i => places slot s (root ++ "." ++ toString i) t
      return (root ++ ".#len", .integer) :: rows.flatten
  | other => if valueType other then some (resultSlots root other) else none

def exit (slot : String → Nat) (ty : ThorIdentity.TypeTerm) (dst : Bool) : Cmd := fun s =>
  if supported ty then
    match places slot s "" ty with
    | some xs => nativeExit slot xs dst s
    | none => (.error .rejected, s)
  else (.error .rejected, s)

theorem copy (slot : String → Nat) (ty : ThorIdentity.TypeTerm) :
    exit slot ty true = exit slot ty false := by
  funext s
  simp only [exit, named_exit]

theorem bounded (slot : String → Nat) (s : World) (root : String) (cap n : Nat)
    (h : length slot s root cap = some n) : n ≤ cap := by
  unfold length at h
  split at h
  · split at h
    · injection h
      omega
    · contradiction
  · contradiction

end InlineResult

structure Context where
  heap : ThorHeap.Context
  effect : Words → Cmd
  int : Words → Action Int
  test : Words → Action Bool
  init : Words → Cmd
  post : Words → Cmd
  label : String → Nat
  callback : String → Option (Int → Action Int)
  nearest : Nat := 0
  outputs : ResultSlots := []
  assertions : Bool := true
  attempt : Words → Action (Option (List Int)) := fun _ => stop .rejected
  store : Words → List Int → Cmd := fun _ _ => stop .rejected
  format : List String → List Int → Action (List Int) := fun _ _ => stop .rejected
  constants : ThorText.Environment := ⟨fun _ => [], fun _ => 0⟩
  withText : Words → List (Option ThorText.Bytes) → Cmd := fun _ _ => stop .rejected
  record : String → Action (List Int) := fun _ => stop .rejected
  consumeView : Words → View → Words → Cmd := fun _ _ _ => stop .rejected

def Context.slot (e : Context) := e.heap.slot

-- Fixed integer arrays use the same logical member paths as named
-- results. The checked backend widens first, accepts the endpoint for a
-- slice bound, then excludes that endpoint for an element access.
def elementIndex (n : Nat) (x : Int) (dst : Bool) : Option Nat :=
  let j := ThorTranslation.widen n x
  if dst then
    if ThorTranslation.outside n j || j.toNat >= n then none else some j.toNat
  else if 0 ≤ j ∧ j < n then some j.toNat else none

theorem element_index (n : Nat) (x : Int) : elementIndex n x true = elementIndex n x false := by
  simp only [elementIndex, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
    ThorTranslation.element_guard, ite_not]

-- Each step consumes the previous place. A type query describes that place
-- without evaluating its bound again. Captures are deduplicated by binding,
-- but two occurrences in the expression still perform two reads.
inductive IndexTerm where
  | ref (var : String) (byRef : Bool) (negated : Bool) (offset : Words)
  | call (proc : String)
  | literal (value : Int)

def IndexTerm.tokens (get : String → Bool → Words) : IndexTerm → Words
  | .ref x r neg off => (if neg then ["-"] else []) ++ get x r ++ off
  | .call fn => [fn,"(",")"]
  | .literal v => ThorProgram.number v

structure ReadStep where
  fields : Words
  finish : Nat
  index : IndexTerm
  count : Option Nat
  location : Words

structure ReadPath where
  start : Nat
  root : String
  byRef : Bool
  steps : List ReadStep
  fields : Words
  bit : Bool
  builtin : Bool

def selectors (fs : Words) := fs.flatMap fun f => [".",f]
def memberName (s : String) (fs : Words) := fs.foldl (fun a f => a ++ "." ++ f) s
def ReadStep.operand (s : ReadStep) := s.index.tokens (fun x _ => [x])

def ReadStep.direct (s : ReadStep) : Option (Nat × Int) :=
  match s.count,s.index with
  | some n,.literal i => some (n,i)
  | _,_ => none

def ReadStep.eval (e : Context) (s : ReadStep) : Action Int :=
  match s.index with
  | .literal i => done i
  | _ => e.int s.operand

def ReadPath.source (p : ReadPath) : Words :=
  [p.root] ++ p.steps.flatMap (fun s => selectors s.fields ++ ["["] ++ s.operand ++ ["]"]) ++ selectors p.fields

private structure Emission where
  captures : List (String × Bool)
  outer : Words
  inner : Words
  query : Words
  parts : Ledger := []

private def captureName (n : Nat) := "__capture_" ++ toString n

-- The production helper takes a pointer to mutable fixed storage, a value
-- for a fixed parameter, and a snapshot of the header for a dynamic view.
private def ReadPath.extend (p : ReadPath) (a : Emission) (s : ReadStep)
    (remaining : Nat) : Emission :=
  let qual := if p.builtin then ["__builtin","."] else []
  let k := toString p.start ++ "_" ++ toString s.finish
  let fn := "__access_" ++ k
  let addr := "__address_" ++ k
  let stem := "__access_" ++ toString p.start
  let base := stem ++ "_base"
  let index := stem ++ "_bound_0"
  let names := a.captures.map Prod.fst
  let captures := match s.index with
    | .ref x r .. => if names.contains x then a.captures else a.captures ++ [(x,r)]
    | _ => a.captures
  let positions := List.range captures.length
  let formal := positions.flatMap fun n =>
    [captureName n,":","$","__Capture_" ++ toString n,","]
  let bound := s.index.tokens fun x r => ThorLibrary.fetch (captureName (names.idxOf x)) r
  let fields := selectors s.fields
  let helper := fun (label : String) (expr : Words) (address : Bool) =>
    let fixed := s.count.isSome
    let save := !fixed || p.byRef
    let setup := if save then [base,":="] ++
      (if fixed then ["&","("] ++ expr ++ [")"] else expr) ++ [";"] else []
    let use := if !save then ["("] ++ expr ++ [")"] else
               if fixed then [base,"^"] else [base]
    (⟨.generated,"path-helper",[label,"::","proc","\"odin\"","("] ++ formal ++
     ["$","__Result",":","typeid",")","->","__Result","{"] ++ setup ++ [index,":="] ++
     bound ++ [";","return"] ++ (if address then ["&"] else []) ++ ["("] ++ use ++
     [")","[","__sequence",".","normalize","("] ++ qual ++ ["len","("] ++ use ++
     [")",",",index,",","{"] ++ s.location ++
     [";","}",",","checked","=","true",")","]",";","}",";"]⟩ : Part)
  let actual := captures.flatMap fun (v,r) => ThorLibrary.capture v r ++ [","]
  let ty := fun arg => qual ++ ["type_of","(","__sequence",".","element","("] ++ arg ++ fields ++ [")",")"]
  let outer := [if remaining == 0 then fn else fn ++ "_query","("] ++ actual ++ ty a.outer ++ [")"]
  let place := fun label => ["(",label,"("] ++
    positions.flatMap (fun n => [captureName n,","]) ++ ["^"] ++ ty a.query ++ [")",")","^"]
  let runtime := a.inner ++ fields
  let query := a.query ++ fields
  let parts := [helper fn runtime false] ++
    (if remaining > 0 then [helper (fn ++ "_query") query false,helper addr runtime true] else []) ++
    (if remaining > 1 then [helper (addr ++ "_query") query true] else [])
  ⟨captures,outer,place addr,place (addr ++ "_query"),a.parts ++ parts⟩

private def ReadPath.emit (p : ReadPath) : Emission :=
  let base := ThorLibrary.fetch "__capture_0" p.byRef
  let count := (p.steps.filter (·.direct.isNone)).length
  let start : Emission := ⟨[(p.root,p.byRef)],[p.root],base,base,[]⟩
  let advance := fun ((a,left) : Emission × Nat) (s : ReadStep) =>
    match s.direct with
    | none => (p.extend a s (left-1),left-1)
    | some (n,i) =>
      let access := fun xs =>
        let arg := xs ++ selectors s.fields
        (if i < 0 then ["("] ++ arg ++ [")"] else arg) ++
          ["[",toString (ThorTranslation.widen n i),"]"]
      ({a with outer := access a.outer, inner := access a.inner, query := access a.query},left)
  (p.steps.foldl advance (start,count)).1

def ReadPath.tokens (dst : Bool) (p : ReadPath) :=
  if dst then p.emit.outer ++ selectors p.fields else p.source
def ReadPath.helpers (p : ReadPath) := p.emit.parts

-- Fixed arrays and fields use the same projected places as named results.
-- A view is terminal. Its header must be captured before the index action.
def readSteps (e : Context) (dst bit : Bool) (fields : Words) (root : String) :
    List ReadStep → Action Int
  | [] => ThorSemantics.bind (load (e.slot (memberName root fields))
      (if bit then .boolean else .integer)) fun v =>
        match v with | .num n => done n | .bit b => done (if b then 1 else 0)
  | s::rest =>
    let base := memberName root s.fields
    match s.count with
    | none =>
      if rest.isEmpty && fields.isEmpty && !bit then
        ThorSemantics.bind (ThorHeap.view (e.slot base)) fun v =>
        ThorSemantics.bind (s.eval e) (if dst then ThorLibrary.Subscript.atIndex v else readAt v)
      else stop .rejected
    | some n =>
      ThorSemantics.bind (s.eval e) fun x =>
        match elementIndex n x dst with
        | none => stop .trap
        | some j => readSteps e dst bit fields (base ++ "." ++ toString j) rest

theorem folded_index (n : Nat) (i : Int) (within : -(n : Int) ≤ i ∧ i < n) :
    elementIndex n i false = some (ThorTranslation.widen n i).toNat := by
  simp only [elementIndex, Bool.false_eq_true, ↓reduceIte, ThorTranslation.widen]
  split <;> simp_all <;> omega

theorem read_steps (e : Context) (bit : Bool) (fields : Words) (root : String) (ss : List ReadStep) :
    readSteps e true bit fields root ss = readSteps e false bit fields root ss := by
  have loads : ThorLibrary.Subscript.atIndex = readAt := by
    funext v n
    exact ThorLibrary.numeric_access v n
  induction ss generalizing root with
  | nil => rfl
  | cons s rest ih => simp only [readSteps, element_index, loads, ih, ite_self]

inductive Operand where
  | plain (xs : Words)
  | path (p : ReadPath)

def Operand.tokens (dst : Bool) : Operand → Words
  | .plain xs => xs
  | .path p => p.tokens dst

def Operand.helpers : Operand → Ledger
  | .plain _ => []
  | .path p => p.helpers

def Operand.run (e : Context) (dst : Bool) : Operand → Action Int
  | .plain xs => e.int xs
  | .path p => readSteps e dst p.bit p.fields p.root p.steps

theorem operand (e : Context) : Operand.run e true = Operand.run e false := by
  funext x
  cases x <;> simp only [Operand.run,read_steps]

inductive Guard where
  | flag (value : Operand)
  | compare (op : ThorTranslation.Rel) (left right : Operand)
  | atom (xs : Words)
  | imported (xs : List ThorLibrary.Piece)
  | negate (g : Guard)
  | paren (g : Guard)
  | both (l r : Guard)
  | either (l r : Guard)
  | interval (start finish : Nat) (closed : Bool) (item low high : String)

def name (lo hi : Nat) := "__range_contains_" ++ toString lo ++ "_" ++ toString hi
def invoke (n : String) := [n,"(",")"]

def Guard.tokens (dst : Bool) : Guard → Words
  | .flag a => a.tokens dst
  | .compare op a b => a.tokens dst ++ [ThorProgram.symbol op] ++ b.tokens dst
  | .atom xs => xs
  | .imported xs => xs.flatMap (ThorLibrary.Piece.render dst)
  | .negate g => ["!"] ++ g.tokens dst
  | .paren g => ["("] ++ g.tokens dst ++ [")"]
  | .both l r => l.tokens dst ++ ["&&"] ++ r.tokens dst
  | .either l r => l.tokens dst ++ ["||"] ++ r.tokens dst
  | .interval a b closed x lo hi =>
    if dst then [name a b,"(","true",")"] else
    invoke x ++ ["in"] ++ invoke lo ++ [if closed then "..=" else "..<"] ++ invoke hi

-- The default_type witness for the three saved arguments never calls them.
def helper (a b : Nat) (closed : Bool) (x lo hi : String) : Words :=
  let save := fun n f => [n,":","type_of","(","__default_value","(","(","true","?","("] ++
    invoke x ++ [")",":","(","true","?","("] ++ invoke lo ++ [")",":","("] ++
    invoke hi ++ [")",")",")",")",")","="] ++ invoke f ++ [";"]
  [name a b,"::","proc","\"odin\"","(","$","__Site",":","bool",")","->","bool","{"] ++
    save "__owned_value_1" x ++ save "__owned_value_2" lo ++ save "__owned_value_3" hi ++
    ["__owned_range_result_4",":=","(","(","__owned_value_1",")",">=","(","__owned_value_2",")","&&",
     "(","__owned_value_1",")",if closed then "<=" else "<","(","__owned_value_3",")",")",";",
     "return","__owned_range_result_4",";","}",";"]

def Guard.support : Guard → Ledger
  | .flag a => a.helpers
  | .compare _ a b => a.helpers ++ b.helpers
  | .atom _ | .imported _ => []
  | .negate g | .paren g => g.support
  | .both l r | .either l r => l.support ++ r.support
  | .interval a b c x l h => [⟨.generated,"range-helper",helper a b c x l h⟩]

def Guard.run (e : Context) (dst : Bool) : Guard → Action Bool
  | .flag a => ThorSemantics.bind (a.run e dst) fun x => done (x != 0)
  | .compare op a b =>
    ThorSemantics.bind (a.run e dst) fun x =>
    ThorSemantics.bind (b.run e dst) fun y => done
      (if dst then ThorTranslation.compareInt op x y else decide (ThorTranslation.holds op x y))
  | .atom xs => e.test xs
  | .imported xs => e.test (xs.flatMap ThorLibrary.Piece.key)
  | .negate g => ThorSemantics.bind (g.run e dst) fun v => done (!v)
  | .paren g => g.run e dst
  | .both l r => ThorCore.both (l.run e dst) (r.run e dst)
  | .either l r => ThorCore.either (l.run e dst) (r.run e dst)
  | .interval _ _ c x lo hi =>
    ThorSemantics.bind (e.int (invoke x)) fun v =>
    ThorSemantics.bind (e.int (invoke lo)) fun l =>
    ThorSemantics.bind (e.int (invoke hi)) fun h =>
      done (if dst then ThorTranslation.predicate (ThorTranslation.upperOp c) false v l h
            else ThorTranslation.inside c false v l h)

theorem guard (e : Context) (g : Guard) : g.run e true = g.run e false := by
  have cmp (op : ThorTranslation.Rel) (x y : Int) :
      ThorTranslation.compareInt op x y = decide (ThorTranslation.holds op x y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ThorTranslation.comparison]
  induction g <;> simp_all [Guard.run, ThorTranslation.endpoints, operand]

def dispatch (e : Context) (dst : Bool) (op x : String) : Action Int :=
  match e.callback op with
  | none => stop .trap
  | some f => if dst then fun s => match e.int [x] s with
      | (.ok n,t) => f n t
      | (.error r,t) => (.error r,t)
    else ThorSemantics.bind (e.int [x]) f

theorem dispatch_once (e : Context) (op x : String) :
    dispatch e true op x = dispatch e false op x := by
  unfold dispatch
  cases e.callback op with
  | none => rfl
  | some f =>
    funext s
    simp only [ThorSemantics.bind,ite_true,Bool.false_eq_true,ite_false]
    rcases e.int [x] s with ⟨r,t⟩
    cases r <;> rfl

def witness (call : Words) : Words :=
  ["__meta",".","type_proc_return_type","(","type_of","(","__meta",".","procedure_of","("] ++
    call ++ [")",")",",","0",")"]

def dependentHelper (id : Nat) (fn : String) (generic : Bool) : Part :=
  let cb := if generic then ["$","__Callback_1",":","typeid",",","__arg_1",":","__Callback_1"]
            else ["__arg_1",":","$","__Arg_1"]
  ⟨.generated,"result-helper",["__result_call_" ++ toString id,"::","proc","(",
   "$","__Result",":","typeid",",","__arg_0",":","$","__Arg_0",","] ++ cb ++ [",",
   "$","__Output_0",":","typeid",")","->","(","__Output_0",")","{","return",fn,"(",
   "__arg_0",",","__arg_1",",","__Result",")",";","}",";"]⟩

-- Type-only uses of jobs and callback in these witnesses perform no
-- runtime evaluation. Field ordinals come from the selected signature.
structure PackedCall where
  id : Nat
  output : String
  fn : String
  jobs : Words
  callback : String
  labels : List String

  spread : Bool
  generic : Bool

def PackedCall.query (p : PackedCall) : Words :=
  let ty := ["type_of","(","("] ++ p.jobs ++ [")"] ++
    (if p.spread then ["[","0","]"] else []) ++ [")","{","}"]
  [p.callback,"("] ++ (if p.spread then ["**"] else []) ++ ty ++ [")"]

def PackedCall.inferred (p : PackedCall) : Words :=
  let ty := witness p.query
  if p.labels.isEmpty then ty else
  ["struct","{"] ++ (p.labels.zipIdx.flatMap fun (label,i) =>
    [label,":"] ++ ty.dropLast.dropLast ++ [toString i,")",","]) ++ [";","}"]

def PackedCall.tokens (p : PackedCall) (dst : Bool) : Words :=
  let ty := ["type_of","(","__meta",".","procedure_of","("] ++ p.query ++ [")",")"]
  let args := p.jobs ++ [","]
  let supplied := if p.generic then ty ++ [",",p.callback] else [p.callback]
  let check := if p.generic then ["cast","("] ++ ty ++ [")","nil"] else [p.callback]
  let typ := p.inferred
  [p.output,":="] ++ (if dst then
    ["__result_call_" ++ toString p.id,"("] ++ typ ++ [","] ++ args ++ supplied ++ [","] ++
      witness ([p.fn,"("] ++ args ++ check ++ [","] ++ typ ++ [")"]) ++ [")"]
    else [p.fn,"("] ++ args ++ [p.callback,")"]) ++ [";"]

def PackedCall.run (p : PackedCall) (e : Context) (dst : Bool) : Cmd :=
  let eval := e.int p.jobs
  let submit := fun (job : Int) => e.effect [p.output,":=",p.fn,"(",toString job,",",p.callback,")"]
  if dst then fun s => match eval s with
    | (.ok x,t) => submit x t
    | (.error e,t) => (.error e,t)
  else ThorSemantics.bind eval submit

theorem unevaluated_witness (p : PackedCall) (e : Context) :
    p.run e true = p.run e false := by
  funext s
  rcases h : e.int p.jobs s with ⟨out,t⟩
  cases out <;> simp [PackedCall.run,ThorSemantics.bind,h]

-- Labels route arguments but do not change their evaluation order. A
-- parameter-specific capture denotes the supplied value, without its label.
-- The admitted expressions are flat, space-delimited infix expressions.
structure Written where
  label : Words
  expr : Words

inductive Capture where
  | whole
  | actual (index : Option Nat)
  | location
  deriving DecidableEq

structure CallerSite where
  initial : Words
  callee : String
  args : List Written
  captures : List (String × Capture)
  location : Words

def CallerSite.print (p : CallerSite) : String :=
  p.callee ++ "(" ++ String.intercalate ", "
    (p.args.map fun a => String.intercalate " " (a.label ++ a.expr)) ++ ")"

def staticText (s : String) :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' || c == '\\' then ['\\',c] else [c]) ++ "\""

def CallerSite.value (p : CallerSite) : Capture → Words
  | .whole => [staticText p.print]
  | .actual none => [staticText ""]
  | .actual (some i) => [staticText (String.intercalate " " ((p.args[i]?).map (·.expr) |>.getD []))]
  | .location => ["__source_runtime",".","Source_Code_Location","{"] ++ p.location ++ [";","}"]

def CallerSite.defaults (p : CallerSite) : List Words :=
  p.captures.map fun (x,c) => [x,"="] ++ p.value c

def CallerSite.tokens (p : CallerSite) (dst : Bool) : Words :=
  let supplied := p.args.map fun a => a.label ++ a.expr
  p.initial ++ [p.callee,"("] ++
    ((supplied ++ if dst then p.defaults else []).intersperse [","]).flatten ++ [")",";"]

-- The evaluation context gives an abstract handle to each supplied value.
-- In source semantics only the explicit arguments run. In Odin the extra
-- named arguments are static data. They introduce no new actions, even
-- when a captured expression would trap if evaluated a second time.
def supply (e : Context) (dst : Bool) (k : List Int → Cmd) : List Written → Cmd
  | [] => k []
  | a :: rest =>
    let next := fun x => supply e dst (fun tail => k (x :: tail)) rest
    if dst then fun s => match e.int a.expr s with
      | (.error err,t) => (.error err,t)
      | (.ok x,t) => next x t
    else ThorSemantics.bind (e.int a.expr) next

theorem supplied_once (e : Context) (xs : List Written) (k : List Int → Cmd) :
    supply e true k xs = supply e false k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a rest ih =>
    funext s
    simp [supply,ThorSemantics.bind,ih]
    cases e.int a.expr s with
    | mk out t => cases out <;> rfl

def CallerSite.run (p : CallerSite) (e : Context) (dst : Bool) :=
  supply e dst (e.store (p.initial ++ [p.callee] ++ (p.args.map (·.label)).flatten ++ p.defaults.flatten)) p.args

-- An annotation after a colon already supplies the destination type.
-- The source separator is therefore a single ">", rather than ":>".
def bindingSeparator (lhs : Words) (dst : Bool) :=
  if lhs.contains ":" then (if dst then "=" else ">") else (if dst then ":=" else ":>")

-- A closed, qualified integer call may be folded through multiple
-- packages. Each step is an ordinary, monomorphic, side-effect-free
-- return, checked against the exact declaration in its provider file.
abbrev Aliases := List (String × String)
structure Provider where
  pkg : String
  aliases : Aliases
  source : Words

inductive Route where
  | leaf (q fn arg : String) (op : ThorEval.Calc)
  | pass (q fn arg : String) (op : Option ThorEval.Calc) (next : Route)

def Route.head : Route → String × String
  | .leaf q fn .. | .pass q fn .. => (q,fn)

def Route.apply (dst : Bool) (x : Nat) : Option ThorEval.Calc → Nat
  | none => x
  | some c =>
    let f : ThorEval.Formula := ⟨"","",c,false,false,false⟩
    if dst then ThorEval.nativeCalc f x else f.eval x

theorem route_step (x : Nat) (c) : Route.apply true x c = Route.apply false x c := by
  cases c <;> simp [Route.apply,ThorEval.specialize]

def Route.eval (dst : Bool) (x : Nat) : Route → Nat
  | .leaf _ _ _ op => Route.apply dst x (some op)
  | .pass _ _ _ op next => next.eval dst (Route.apply dst x op)

theorem route_eval (r : Route) (x) : r.eval true x = r.eval false x := by
  induction r generalizing x <;> simp_all [Route.eval,route_step]

def Route.syntaxOf (fn arg : String) (c : Option ThorEval.Calc) (next : Option Route) :=
  let value := match c with
    | none => [arg]
    | some op => (((ThorEval.Formula.mk fn arg op false false false).expr false).drop 1).dropLast
  let rhs := match next with
    | none => value
    | some r => [r.head.1,".",r.head.2,"("] ++ value ++ [")"]
  [fn,"::","proc","(",arg,":","int",")","->","int","{","return"] ++ rhs ++ [";","}",";"]

def Route.small (n : Nat) (op : Option ThorEval.Calc) : Bool :=
  decide (n < 2^31) && decide (Route.apply false n op < 2^31) &&
  match op with
  | some (.genericSquare _) => false
  | some (.add k) | some (.mul k) | some (.leftAdd k) | some (.leftMul k) => decide (k < 2^31)
  | _ => true

def Route.bound (env : Aliases) (p : Provider) (q fn arg : String)
    (op : Option ThorEval.Calc) (next : Option Route) :=
  env.contains (q,p.pkg) && p.source == syntaxOf fn arg op next

def Route.check (ps : List Provider) (env : Aliases) (n : Nat) : Route → Bool
  | .leaf q fn arg op => small n (some op) && ps.any (bound env · q fn arg (some op) none)
  | .pass q fn arg op next => small n op && next.head.1 != arg &&
    ps.any fun p => bound env p q fn arg op (some next) &&
      next.check ps p.aliases (Route.apply false n op)

structure Fold where
  path : Route
  value : Nat

def Fold.render (dst : Bool) (f : Fold) : Words :=
  let source := [f.path.head.1,".",f.path.head.2,"(",toString f.value,")"]
  if dst then ThorEval.witness source ++ ["(",toString (f.path.eval true f.value),")"] else source

def Fold.arguments (dst : Bool) (xs : List Fold) :=
  ThorLibrary.sep (xs.map fun f => ["int","(",toString (f.path.eval dst f.value),")"])

theorem folded_arguments (xs : List Fold) : Fold.arguments true xs = Fold.arguments false xs := by
  simp [Fold.arguments,route_eval]

-- A binder denotes the current element, or its place for &x. The native
-- iterator supplies the action for this exact header, including the
-- optional index. Its init is outside the recursive test/post cycle.
structure Iteration where
  place : Bool
  value : String
  index : Option String
  collection : Words

def Iteration.header (it : Iteration) :=
  (if it.place then ["&"] else []) ++ [it.value] ++
  (match it.index with | none => [] | some i => [",",i]) ++ ["in"] ++ it.collection

-- The empty label on a jump denotes the nearest loop, even if that loop
-- has an explicit name. A named jump keeps the enclosing label lookup.
def Context.loopId (e : Context) (k : String) :=
  if k = "" then 0 else e.label k + 1

def Context.enter (e : Context) (k : String) : Context :=
  {e with nearest := e.loopId k}

def Context.jumpTo (e : Context) (k : String) :=
  if k = "" then e.nearest else e.loopId k

theorem enter_nearest (e : Context) (k : String) :
    (e.enter k).jumpTo "" = e.loopId k := by simp [Context.enter,Context.jumpTo]

theorem enter_named (e : Context) (k name : String) (h : name ≠ "") :
    (e.enter k).jumpTo name = e.loopId name := by simp [Context.enter,Context.jumpTo,Context.loopId,h]

theorem through_unnamed (e : Context) (name : String) (h : name ≠ "") :
    (e.enter "").jumpTo name ≠ e.loopId "" := by
  rw [enter_named e "" name h]
  simp [Context.loopId,h]

-- Only literal bounds. Evaluating a selector is a single action outside
-- the search. Ranges lower to two tests on the same saved value.
inductive Pattern where
  | cmp (op : ThorTranslation.Rel) (limit : Int)
  | halfOpen (lo hi : Int)

def Pattern.hit (dst : Bool) (x : Int) : Pattern → Bool
  | .cmp op b => if dst then ThorTranslation.compareInt op x b else decide (ThorTranslation.holds op x b)
  | .halfOpen a b => if dst then decide (x >= a) && decide (x < b) else decide (a ≤ x ∧ x < b)

theorem pattern_hit (x : Int) : Pattern.hit true x = Pattern.hit false x := by
  funext p
  apply Bool.eq_iff_iff.mpr
  cases p <;> simp [Pattern.hit,ThorTranslation.comparison]

def Pattern.source : Pattern → Words
  | .cmp op b => [ThorProgram.symbol op] ++ ThorProgram.number b
  | .halfOpen a b => ThorProgram.number a ++ ["..<"] ++ ThorProgram.number b

def Pattern.target (xs : Words) : Pattern → Words
  | .cmp op b => ["(","("] ++ xs ++ [")",ThorProgram.symbol op,"("] ++ ThorProgram.number b ++ [")",")"]
  | .halfOpen a b => ["(","("] ++ xs ++ [")",">=","("] ++ ThorProgram.number a ++
      [")","&&","("] ++ xs ++ [")","<","("] ++ ThorProgram.number b ++ [")",")"]

structure Alternatives (α : Type) where
  arms : List (List Pattern × α)
  other : α

-- Source first-match traversal vs the nested "when" / tagless case chain.
def Alternatives.first (a : Alternatives α) (x : Int) :=
  ((a.arms.find? fun p => p.1.any (Pattern.hit false x)).map Prod.snd).getD a.other

def Alternatives.lowered (a : Alternatives α) (x : Int) :=
  a.arms.foldr (fun p rest => if p.1.any (Pattern.hit true x) then p.2 else rest) a.other

theorem first_match (a : Alternatives α) (x : Int) : a.lowered x = a.first x := by
  rcases a with ⟨arms,other⟩
  unfold Alternatives.lowered Alternatives.first
  simp only [pattern_hit]
  induction arms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons,List.find?_cons]
    cases p.1.any (Pattern.hit false x)
    · exact ih
    · rfl

def Alternatives.tokens (a : Alternatives α) (xs : Words) (arm : α → Words) :=
  a.arms.flatMap (fun (ts,v) => ["case"] ++ ThorLibrary.sep
    (ts.map (if xs.isEmpty then Pattern.source else Pattern.target xs)) ++ [":"] ++ arm v ++ [";"]) ++
  ["case",":"] ++ arm a.other ++ [";","}",";"]

def Alternatives.switch (a : Alternatives α) (id : Nat) (subject : Words) (arm : α → Words) :=
  let saved := "__owned_switch_selector_" ++ toString id
  let ranges := a.arms.flatMap fun (ts,_) => ts.filter fun t => match t with
    | .halfOpen .. => true | _ => false
  [saved,":="] ++ subject ++ [";","if","false","{","switch",saved,"{"] ++
  ranges.flatMap (fun t => ["case"] ++ t.source ++ [":"]) ++
  ["case",":","}",";","}",";","switch","{"] ++ a.tokens [saved] arm

def compileText (dst : Bool) (name : String) (offset : Nat) (x : Int) (a : Alternatives String) :=
  let value := ThorProgram.number x
  if !dst then [name,"::","#","switch"] ++ value ++ ["{"] ++ a.tokens [] (fun s => [s]) else
  [name,"::","("] ++ (a.arms.foldr (fun (ts,s) rest => ["(",s,"when","(","true","when","("] ++
    ((ts.map (Pattern.target value)).intersperse ["||"]).flatten ++
    [")","else","false",")","else"] ++ rest ++ [")"]) [a.other]) ++
  ["when","true","else","__expression_error_" ++ toString offset ++ "_0_end",")",";"]

structure TextArm where
  start : Nat
  finish : Nat
  literal : String

def TextArm.format (t : TextArm) : ThorLibrary.Format := ⟨t.start,t.finish,"",[],t.literal⟩

def TextArm.helper (t : TextArm) : Part :=
  let support := t.format.support
  {support with words := support.words.take 5 ++ ["$","__Site",":","bool"] ++ support.words.drop 5}

def textReturn (dst : Bool) (offset id : Nat) (x : String) (a : Alternatives TextArm) : Ledger :=
  if !dst then [⟨.rewrite,"text-switch",["return","switch",x,"{"] ++
    a.tokens [] (fun t => ["f",ThorLibrary.quoted t.literal])⟩] else
  let z := "__pure_" ++ toString offset
  let alloc := z ++ "_allocator"
  let r := z ++ "_result_0"
  let s := z ++ "_slot_0"
  let value := s ++ "_value"
  let fn := z ++ "_body"
  [⟨.generated,"promotion-frame",[fn,"::","proc","(",s,":","^","$",s++"_T",",",z++"_procedure",":",
      "string",",",alloc,":","$",alloc++"_T",",",x,":","int",")","->","(",r,":","string",")","{"]⟩,
   ⟨.trusted,"promote-result",["defer","{",s,"^","=","__pure",".","promote","(",r,",",alloc,")",";","}",";"]⟩] ++
  (a.arms.map Prod.snd ++ [a.other]).map TextArm.helper ++
  [⟨.rewrite,"text-switch",a.switch id [x] (fun t =>
     ["{",r,"=",t.format.helper,"(","true",")",";","return","transmute","(",
       "type_of","(",r,")",")",r,";","}"]) ++ ["}",";"]⟩,
   ⟨.generated,"return-owner",[value,":","string",";",fn,"(","&",value,",","#","procedure",
     ",",alloc,",",x,")",";","return",value,";"]⟩]

def listHeader (dst : Bool) (x : String) (values : List Int) : Words :=
  let items := ThorLibrary.sep (values.map ThorProgram.number)
  [x,"in"] ++ if !dst then ["["] ++ items ++ ["]"] else
  ["(","[",toString values.length,"]","type_of","(","__default_value","("] ++
  ThorProgram.number (values.headD 0) ++ [")",")","{"] ++ items ++ [";","}",")"]

structure Element where
  start : Nat
  finish : Nat
  root : String
  bound : String
  count : Nat
  baseRef : Bool
  indexRef : Bool
  builtin : Bool
  loc : Words

def Element.key (h : Element) (address : Bool) :=
  (if address then "__address_" else "__access_") ++ toString h.start ++ "_" ++ toString h.finish

def Element.qualifier (h : Element) := if h.builtin then ["__builtin","."] else []

def Element.helper (h : Element) (address : Bool) : Part :=
  let k := "__access_" ++ toString h.start
  let b := k ++ "_base"
  let i := k ++ "_bound_0"
  let setup := if h.baseRef then [b,":=","&","(","(","__capture_0","^",")",")",";"] else []
  let use := if h.baseRef then [b,"^"] else ["(","(","__capture_0",")",")"]
  ⟨.generated,"cell-helper",[h.key address,"::","proc","\"odin\"","(","__capture_0",":","$","__Capture_0",",",
   "__capture_1",":","$","__Capture_1",",","$","__Result",":","typeid",")","->","__Result","{"] ++
   setup ++ [i,":="] ++ ThorLibrary.fetch "__capture_1" h.indexRef ++ [";","return"] ++
   (if address then ["&"] else []) ++ ["("] ++ use ++ [")","[","__sequence",".","normalize","("] ++
   h.qualifier ++ ["len","("] ++ use ++ [")",",",i,",","{"] ++ h.loc ++
   [";","}",",","checked","=","true",")","]",";","}",";"]⟩

def Element.tokens (dst address : Bool) (h : Element) : Words :=
  if !dst then [h.root,"[",h.bound,"]"] else
  (if address then ["("] else []) ++ [h.key address,"("] ++ ThorLibrary.capture h.root h.baseRef ++ [","] ++
    ThorLibrary.capture h.bound h.indexRef ++ [","] ++ (if address then ["^"] else []) ++ h.qualifier ++
    ["type_of","(","__sequence",".","element","(",h.root,")",")",")"] ++ (if address then [")","^"] else [])

def Element.place (h : Element) (e : Context) (dst : Bool) : Action Nat :=
  ThorSemantics.bind (e.int [h.bound]) fun x =>
    match elementIndex h.count x dst with
    | some i => done (e.slot (h.root ++ "." ++ toString i))
    | none => stop .trap

def Element.read (h : Element) (e : Context) (dst : Bool) : Action Int :=
  ThorSemantics.bind (h.place e dst) fun p =>
    ThorSemantics.bind (load p .integer) fun v =>
      match v with | .num n => done n | _ => stop .rejected

theorem element_place (h : Element) (e : Context) : h.place e true = h.place e false := by
  simp only [Element.place, element_index]

theorem element_read (h : Element) (e : Context) : h.read e true = h.read e false := by
  simp only [Element.read, element_place]

inductive Arm where
  | simple (value : Words)
  | test (left : String) (rel : ThorTranslation.Rel) (right : Element)

def Arm.helpers : Arm → Ledger
  | .simple _ => []
  | .test _ _ h => [h.helper false]

def Arm.tokens (dst : Bool) : Arm → Words
  | .simple v => v
  | .test x r h => [x,ThorProgram.symbol r] ++ h.tokens dst false

def Arm.run (e : Context) (dst : Bool) (lhs : Words) : Arm → Cmd
  | .simple v => e.effect (lhs ++ v)
  | .test x r h =>
    ThorSemantics.bind (e.int [x]) fun a =>
    ThorSemantics.bind (h.read e dst) fun b =>
    assign (e.slot (lhs.headD "")) .boolean
      (.bit (if dst then ThorTranslation.compareInt r a b else decide (ThorTranslation.holds r a b)))

theorem arm_result (e : Context) (lhs : Words) (a : Arm) :
    a.run e true lhs = a.run e false lhs := by
  have cmp (r x y) : ThorTranslation.compareInt r x y = decide (ThorTranslation.holds r x y) :=
    Bool.eq_iff_iff.mpr (by simp [ThorTranslation.comparison])
  cases a <;> simp [Arm.run,element_read,cmp]

def conditional (e : Context) (dst : Bool) (lhs g : Words) (a b : Arm) : Cmd :=
  if dst then fun s =>
    match e.test g s with
    | (.error err,t) => (.error err,t)
    | (.ok yes,t) => (if yes then a else b).run e true lhs t
  else choose (e.test g) (a.run e false lhs) (b.run e false lhs)

theorem selected_once (e : Context) (lhs g : Words) (a b : Arm) :
    conditional e true lhs g a b = conditional e false lhs g a b := by
  funext s
  simp only [conditional, choose, ThorSemantics.bind, Bool.false_eq_true, ↓reduceIte, arm_result]
  rcases e.test g s with ⟨r,t⟩
  cases r with
  | error => rfl
  | ok yes => cases yes <;> rfl

def choiceWords (dst : Bool) (lhs g : Words) (a b : Arm) :=
  if dst then [lhs.headD "",if lhs.getLast? == some ":>" then ":=" else lhs.getLast?.getD "=", "(", "("] ++
    g ++ [")","?","("] ++ a.tokens true ++ [")",":","("] ++ b.tokens true ++ [")",")",";"]
  else lhs ++ g ++ ["?"] ++ a.tokens false ++ [":"] ++ b.tokens false ++ [";"]

-- Keep the source permission separate from the runtime cleanup action.
structure OwnerSite where
  index : Nat
  immutable : Bool

instance (n : Nat) : OfNat OwnerSite n := ⟨⟨n, false⟩⟩

inductive Body where
  | checkElement (h : Element) (pat : Pattern)
  | putElement (h : Element) (v : String)
  | selectValue (lhs g : Words) (a b : Arm)
  | constantSwitch (name : String) (offset : Nat) (value : Int) (a : Alternatives String)
  | stringSwitch (offset id : Nat) (x : String) (a : Alternatives TextArm)
  | statementSwitch (id : Nat) (x : Operand) (a : Alternatives Words)
  | listLoop (x : String) (values : List Int) (b : Body)
  | folded (pre post : Words) (args : List Fold)
  | fields (p : ThorFields.Site)
  | power (p : ThorNumeric.Site)
  | caller (p : CallerSite)
  | textLine (xs : List ThorText.Piece)
  | fallback (f : ThorLibrary.Fallback)
  | subscript (h : ThorLibrary.Subscript)
  | high (h : ThorLibrary.High)
  | defaultCall (x : ThorLibrary.DefaultCall)
  | comparator (c : ThorLibrary.Comparator) (body : Body)
  | mapSlice (r : ThorLibrary.SliceMap)
  | panicResults (p : ThorLibrary.PanicResult)
  | readArray (x : String) (xs : Words)
  | readBinding (lhs rhs : Words) (rodata : Bool)
  | array (x : String) (xs : Words)
  | acquired (i : Nat) (x : String) (immutable : Bool) (a : ThorLibrary.Acquire) (rest : Body)
  | returnClone (x : String) (loc : Words)
  | grow (x : String) (val : Words)
  | format (f : ThorLibrary.Format)
  | located (call loc : Words)
  | imported (xs : List ThorLibrary.Piece)
  | block (b : Body)
  | empty
  | atom (xs : Words)
  | numbers (u : ThorLibrary.NumberUpdate)
  | numberDelete (name : String)
  | printSite (p : ThorLibrary.PrintSite)
  | localConst (name : String) (rhs : Words)
  | ret (implicitRet : Bool) (xs : Words)
  | named
  | results (shape : ThorIdentity.TypeTerm) (b : Body)
  | memory (op : ThorHeap.Op)
  | formula (f : ThorEval.Formula)
  | row (r : ThorEval.Row)
  | choice (c : ThorEval.Choice)
  | phase (result : String) (constant : Bool) (m : Mode) (x : ThorEval.Expr)
  | rebuild (c : ThorEval.Reconstruction)
  | owner (site : OwnerSite) (x : String) (op : ThorHeap.Op) (rest : Body)
  | cloneResult (x : String) (loc : Nat)
  | packedCall (p : PackedCall)
  | forward (a : ThorEval.Forward) (off site extra : Nat)
  | genericScalar (f : ThorEval.GenericScalar)
  | callback (impl : Bool) (op x : String)
  | jump (brk : Bool) (label : String)
  | panic (message : String)
  | seq (l r : Body)
  | scoped (cleanup rest : Body)
  | guardLoop (k : String) (init : Words) (test : Guard) (post : Words) (b : Body)
  | readValue (result : String) (value : Operand)
  | doIf (g : Guard) (action : Body)
  | branch (g : Guard) (yes no : Body) (hasElse : Bool)
  | typed (r : ThorCompose.Range) (body : Body)
  | unpack (names : Words) (arg : String)
  | loop (label : String) (header : Words) (body : Body)
  | classify (fn : ThorProgram.Function) (param : String) (loc : ThorProgram.Locations)

def Body.iterate (label : String) (it : Iteration) (b : Body) : Body :=
  .loop label it.header b

def cellHelper (p : Part) := p.role == "cell-helper" || p.role == "path-helper"

private def insertLocal (p : Part) : Ledger → Ledger
  | [] => [p]
  | h::t => if p.words.headD "" ≤ h.words.headD "" then p::h::t else h::insertLocal p t

def localCells (xs : Ledger) := (xs.filter cellHelper).foldr insertLocal []

def insideLoop (p : Part) := cellHelper p || p.role == "integer-operator" || p.role == "print-scope"

def localHelpers (ps : Ledger) : Ledger :=
  localCells ps ++ ps.filter (·.role == "integer-operator") ++ ps.filter (·.role == "print-scope")

def Body.helpers : Body → Ledger
  | .checkElement h _ => [h.helper false]
  | .putElement h _ => [h.helper true]
  | .selectValue _ _ a b => a.helpers ++ b.helpers
  | .numbers u => u.entries.flatMap fun (_,v) => v.helper
  | .printSite p => [p.support]
  | .fields p => [p.helper]
  | .textLine xs => (xs.flatMap ThorText.Piece.sites).map (·.support false)
  | .comparator _ b => b.helpers
  | .mapSlice r => [r.support]
  | .panicResults p => [p.support]
  | .fallback f => [f.support]
  | .subscript h => [h.support]
  | .high h => [h.support]
  | .acquired _ _ _ a rest => (match a with
      | .build r => [r.support] | .fill r => [r.support] | _ => []) ++ rest.helpers
  | .format f => [f.support]
  | .results _ b | .block b => b.helpers
  | .memory m => ThorHeap.support m
  | .rebuild c => c.support
  | .owner _ _ _ rest => rest.helpers
  | .packedCall p => [dependentHelper p.id p.fn p.generic]
  | .seq a b | .scoped a b => a.helpers ++ b.helpers
  | .statementSwitch _ a _ | .readValue _ a => a.helpers
  | .guardLoop _ _ g _ b => g.support ++ b.helpers.filter (fun p => !insideLoop p)
  | .doIf g b => g.support ++ b.helpers
  | .branch g a b _ => g.support ++ (a.helpers ++ b.helpers).filter (fun p => !cellHelper p)
  | .typed r _ => [r.helper]
  | .listLoop _ _ b | .loop _ _ b => b.helpers.filter (fun p => !insideLoop p)
  | _ => []

def Body.run (e : Context) (fuel : Nat) (dst : Bool) : Body → Cmd
  | .checkElement h pat => if e.assertions then
      ThorSemantics.bind (h.read e dst) fun v => if pat.hit dst v then done () else stop .trap
    else done ()
  | .putElement h v => ThorSemantics.bind (h.place e dst) fun i =>
      ThorSemantics.bind (e.int [v]) fun x => assign i .integer (.num x)
  | .selectValue lhs g a b => conditional e dst lhs g a b
  | .empty => done ()
  | .textLine xs => e.withText (xs.flatMap (ThorText.Piece.tokens false)) (ThorText.observations e.constants dst xs)
  | .caller p => p.run e dst
  | .fields p => p.run e.record e.store dst
  | .power p => p.run e.int e.store dst
  | .folded pre post xs => e.effect (pre ++ Fold.arguments dst xs ++ post)
  -- Compile-time bindings contribute to resolution, never runtime events.
  | .localConst _ _ => done ()
  | .constantSwitch _ _ _ _ => done ()
  | .statementSwitch _ x a => ThorSemantics.bind (x.run e dst) fun n =>
      e.effect (if dst then a.lowered n else a.first n)
  | .stringSwitch _ _ x a => ThorSemantics.bind (e.int [x]) fun n =>
      let t := if dst then a.lowered n else a.first n
      ThorSemantics.seq (e.effect ["promote","f",ThorLibrary.quoted t.literal]) (stop (.returned []))
  | .listLoop x values b =>
      let xs := listHeader false x values
      ThorSemantics.seq (e.init xs) ((if dst then ThorCompose.loweredLoop else ThorSemantics.loop)
        (e.loopId "") (e.test xs) (b.run (e.enter "") fuel dst) (e.post xs) fuel)
  | .numbers u => u.run e.int (fun x n =>
      let put := e.store [x] [n]
      if u.initial then put else ThorSemantics.seq (e.effect ["destroy",x]) put) dst
  | .numberDelete x => e.effect ["delete",x]
  | .printSite p => p.run e.int e.store dst
  | .atom xs => e.effect xs
  | .defaultCall x => x.run dst e.int e.store
  | .comparator _ b => b.run e fuel dst
  | .mapSlice r => r.run e.slot e.int dst
  | .panicResults p => p.run e.attempt e.store dst
  | .fallback f => f.run e.attempt e.int e.store dst
  | .subscript h => h.run e.slot e.int e.store dst
  | .high h => h.run e.slot e.int e.consumeView dst
  | .readBinding lhs rhs rodata => e.effect
      ((if rodata then ["@","(","static",",","rodata",")",";"] else []) ++ lhs ++ [bindingSeparator lhs true] ++ rhs)
  | .readArray x xs | .array x xs => ThorLibrary.array e.int e.store dst x xs
  | .acquired _ x _ a rest =>
    ThorSemantics.seq (a.run e.int e.effect (e.slot x) x dst) ((if dst then ThorStorage.deferred else scope)
      (rest.run e fuel dst) (ThorHeap.cleanupSlot (e.slot x)))
  | .returnClone x _ =>
    ThorSemantics.seq ((ThorHeap.Op.clone x "" "__return").run e.heap dst) (stop (.returned []))
  | .grow x val => ThorSemantics.bind (e.int val) fun v =>
      ThorHeap.grow (e.slot x) v (e.heap.relocate x)
  | .format f => f.run e.int e.format (e.slot f.result) dst
  | .located call loc => e.effect (call ++ ThorLibrary.locArg true loc ++ [")"])
  | .imported xs => e.effect (xs.flatMap ThorLibrary.Piece.key)
  | .block b => b.run e fuel dst
  | .ret _ xs => ThorCore.ret (e.int xs)
  | .genericScalar f =>
    if !f.squares then ThorCore.ret (e.int [f.arg]) else
    let scalar := e.int [f.arg,"*",f.arg]
    ThorCore.ret (if dst then ThorEval.mulPath false false (e.int ["__struct_generic_mul"]) scalar else scalar)
  | .forward a _ _ _ => ThorCore.ret (dispatch e dst a.cb a.arg)
  | .callback _ op x => ThorCore.ret (dispatch e dst op x)
  | .packedCall p => p.run e dst
  | .memory op => op.run e.heap dst
  | .row _ => stop .rejected -- type-only dependency of a reconstructed result
  | .formula f => ThorCore.ret (e.int ((f.expr true).drop 1).dropLast)
  | .phase y _ m x => if x.valid m then
        ThorCore.letInt (e.slot y) (done (Int.ofNat (if dst then x.emitted m else x.value)))
      else stop .rejected
  | .choice c => ThorCore.letInt (e.slot c.name) (done (Int.ofNat (if dst then
      ThorPhase.emitted c.input else ThorPhase.eval c.input)))
  | .rebuild c => c.run dst (e.heap.slot c.dst)
  | .owner _ x op b =>
    ThorSemantics.seq (op.run e.heap dst) ((if dst then ThorStorage.deferred else scope)
      (b.run e fuel dst) (ThorHeap.cleanupSlot (e.heap.slot x)))
  | .cloneResult x _ =>
    ThorSemantics.seq ((ThorHeap.Op.clone x "" "__return").run e.heap dst) (stop (.returned []))
  | .named => nativeExit e.slot e.outputs dst
  | .results shape b =>
    let xs := resultSlots "" shape
    ThorSemantics.seq (initResults e.slot xs) (b.run {e with outputs := xs} fuel dst)
  | .jump b k => stop (if b then .brk (e.jumpTo k) else .cont (e.jumpTo k))
  | .panic _ => stop .trap
  | .seq l r => ThorSemantics.seq (l.run e fuel dst) (r.run e fuel dst)
  | .scoped c b => if dst then ThorStorage.deferred (b.run e fuel dst) (c.run e fuel dst)
      else scope (b.run e fuel dst) (c.run e fuel dst)
  | .readValue x a => ThorSemantics.bind (a.run e dst) fun v =>
      if x == "" then stop (.returned [.num v]) else e.store [x,":="] [v]
  | .guardLoop k i g p b =>
    ThorSemantics.seq (if i.isEmpty then done () else e.init i)
      ((if dst then ThorCompose.loweredLoop else ThorSemantics.loop) (e.loopId k) (g.run e dst)
        (b.run (e.enter k) fuel dst) (if p.isEmpty then done () else e.post p) fuel)
  | .doIf g b => choose (g.run e dst) (b.run e fuel dst) (done ())
  | .branch g a b other => choose (g.run e dst) (a.run e fuel dst)
      (if other then b.run e fuel dst else done ())
  | .typed r b => r.run dst (e.slot r.var) (e.loopId r.label) fuel (b.run (e.enter r.label) fuel dst)
  | .unpack names arg => ThorSemantics.bind
      ((ThorCompose.Plan.unpacked names.length (.shared (e.record arg))).run dst)
      (e.store ((names.intersperse ",") ++ [":="]))
  | .loop k xs b => ThorSemantics.seq (if xs.isEmpty then done () else e.init xs) ((if dst then ThorCompose.loweredLoop else ThorSemantics.loop) (e.loopId k)
      (if xs.isEmpty then done true else e.test xs) (b.run (e.enter k) fuel dst) (if xs.isEmpty then done () else e.post xs) fuel)
  | .classify f x _ =>
    ThorCore.ret (ThorCore.call 0 (ThorCore.integer (e.slot x))
      (if dst then ThorProgram.emitted f else ThorProgram.spec f))

-- On a match, a continue advances exactly once. A break, a return
-- or a jump to a different loop cannot execute the current post action.
theorem continue_here (e : Context) (k : String) (n : Nat) (d : Bool)
    (next : Cmd) : ThorCompose.resumeAt (e.loopId k)
      ((Body.jump false "").run (e.enter k) n d) next = next := by
  funext s
  simp [ThorCompose.resumeAt,Body.run,stop,enter_nearest]

theorem break_here (e : Context) (k : String) (n : Nat) (d : Bool)
    (next : Cmd) : ThorCompose.resumeAt (e.loopId k)
      ((Body.jump true "").run (e.enter k) n d) next = done () := by
  funext s
  simp [ThorCompose.resumeAt,Body.run,stop,enter_nearest,done]

theorem break_outer (e : Context) (k : String) (h : k ≠ "") (n : Nat)
    (d : Bool) (next : Cmd) : ThorCompose.resumeAt (e.loopId "")
      ((Body.jump true k).run (e.enter "") n d) next = stop (.brk (e.loopId k)) := by
  funext s
  simp [ThorCompose.resumeAt,Body.run,stop,enter_named e "" k h,Context.loopId,h]

theorem body (e : Context) (n : Nat) (b : Body) : b.run e n true = b.run e n false := by
  induction b generalizing e <;> simp_all [Body.run,operand,element_read,element_place,pattern_hit,selected_once,named_exit,first_match,ThorLibrary.snapshot_before_commit,ThorLibrary.print_order,folded_arguments,ThorCompose.compose,ThorCompose.loop_steps,ThorCompose.range_preserved,ThorFields.preserve,ThorNumeric.preserve,CallerSite.run,supplied_once,guard,ThorLibrary.format_order,ThorLibrary.acquire,ThorLibrary.fallback,ThorLibrary.high,unevaluated_witness,ThorLibrary.subscript,ThorLibrary.array_order,ThorLibrary.default_once,ThorLibrary.slice_finish,ThorLibrary.status_once,dispatch_once,ThorHeap.preserve,ThorStorage.lexical,
    ThorProgram.function_call,ThorPhase.choice,ThorEval.int_path,ThorText.preserved]
  case phase y c m x => by_cases h : x.valid m <;> simp [h,ThorEval.evaluate]
  case rebuild c => exact (ThorEval.fresh c _ {}).2.2.2

-- Equality for every finite observation includes arbitrarily long traces.
-- A limit is not silently converted into a completed execution.
theorem incomplete (e : Context) (b : Body) (s : World) :
    (∀ n, (b.run e n true s).1 = .error .limit) ↔
      (∀ n, (b.run e n false s).1 = .error .limit) := by simp [body]

def same (role : String) (xs : Words) : Ledger := [⟨.inherited,role,xs⟩]
def rewrite (role : String) (xs : Words) : Ledger := [⟨.rewrite,role,xs⟩]

-- Use the same classifier productions as the initial certificate. Locations
-- affect the spelling of the generated helper only.
def classifier (dst : Bool) (f : ThorProgram.Function) (x : String)
    (l : ThorProgram.Locations) : Ledger :=
  let p : ThorProgram.UnitPlan := ⟨"",x,f,0,none,.assertion "" 0⟩
  if dst then
    let terms := ((ThorProgram.odin p .required l).drop 9).take (f.arms.length+7)
    (terms.dropLast.map fun t => if t.role == "unreachable-check" then
      {t with words := t.words.dropLast.dropLast ++ [";","}",";"]} else t) ++ rewrite "switch-return"
      ["return","__switch_"++toString l.switchStart++"_"++toString l.switchEnd,"(",x,",","int",")",";"]
  else
    ((ThorProgram.thor p).drop 2).take (f.arms.length+2) ++ same "switch-end" ["}",";"]

def Body.render (dst : Bool) : Body → Ledger
  | .checkElement h pat => rewrite "cell-check" (["assert","("] ++ h.tokens dst false ++ pat.source ++ [")",";"])
  | .putElement h v => rewrite "cell-store" (h.tokens dst true ++ ["=",v,";"])
  | .selectValue lhs g a b => rewrite "select-value" (choiceWords dst lhs g a b)
  | .empty => []
  | .fields p => rewrite "fields" (p.tokens dst)
  | .power p => rewrite (if p.updateAt.isSome then "integer-power-update" else "integer-power") (p.tokens dst)
  | .caller p => rewrite (if p.captures.any (fun a => a.2 == .location) then "caller-location" else "caller-text") (p.tokens dst)
  | .fallback f => rewrite "optional-list" (f.tokens dst)
  | .subscript h => rewrite "subscript" (h.tokens dst)
  | .high h => rewrite "slice-high" (h.tokens dst)
  | .defaultCall x => rewrite "supply-comparator" (x.tokens dst)
  | .comparator _ b => b.render dst
  | .mapSlice r => rewrite "slice-map" (r.tokens dst)
  | .panicResults p => rewrite "status-bind" (p.tokens dst)
  | .readBinding lhs rhs rodata => rewrite (if rodata then "static-literal" else "immutable")
      ((if dst && rodata then ["@","(","static",",","rodata",")",";"] else []) ++
       lhs ++ [bindingSeparator lhs dst] ++ rhs ++ [";"])
  | .readArray x xs => rewrite "infer-array" (if dst then ThorLibrary.arrayWords dst x xs
      else [x,":>","["] ++ xs.intersperse "," ++ ["]",";"])
  | .array x xs => rewrite "infer-array" (ThorLibrary.arrayWords dst x xs)
  | .acquired i x c a rest => a.render dst i x c ++ rest.render dst
  | .returnClone x loc => rewrite "slice-clone" (["return","slice",".","clone","(",x] ++
      ThorLibrary.locArg dst loc ++ [")",";"])
  | .grow x val => same "append" (["append","(","&",x,","] ++ val ++ [")",";"])
  | .format f => rewrite "formatted-result" (f.tokens dst)
  | .located call loc => rewrite "library-location" (call ++ ThorLibrary.locArg dst loc ++ [")",";"])
  | .imported xs => rewrite "library-call" (xs.flatMap (ThorLibrary.Piece.render dst) ++ [";"])
  | .block b => same "block" ["{"] ++ b.render dst ++ same "end-block" ["}",";"]
  | .textLine xs => rewrite "constant-text" (xs.flatMap (ThorText.Piece.tokens dst) ++ [";"])
  | .folded pre post xs =>
    rewrite "qualified-fold" (pre ++ ThorLibrary.sep (xs.map (Fold.render dst)) ++ post ++ [";"])
  | .numbers u => rewrite (if u.initial then "integer-literals" else "integer-update") (u.tokens dst)
  | .numberDelete x => rewrite "integer-delete" (if dst then
      ["__big",".","compiler_delete","(","&","(",x,")",")",";"] else ["delete","(",x,")",";"])
  | .printSite p => rewrite "temporary-print" (p.tokens dst)
  | .localConst name rhs => same "local-constant" ([name,"::"] ++ rhs ++ [";"])
  | .atom xs => same "statement" (xs ++ [";"])
  | .ret impl xs => if impl then rewrite "implicit-return" ((if dst then ["return"] else []) ++ xs ++ [";"])
      else same "return" (["return"] ++ xs ++ [";"])
  | .genericScalar f => rewrite (if f.squares then "scalar-square" else "scalar-identity") (if dst then f.emitted else f.body)
  | .forward a off _ _ => rewrite "forward" (if dst then a.emitted off else a.body)
  | .callback impl op x =>
    rewrite "callback" ((if dst || !impl then ["return"] else []) ++
      (if dst then ["__pure",".","checked_callback","(",op,")"] else [op]) ++ ["(",x,")",";"])
  | .row r => same "row-constructor" r.decl
  | .formula f => rewrite "formula" (f.expr dst)
  | .stringSwitch k i x a => textReturn dst k i x a
  | .constantSwitch x k n a => rewrite "constant-switch" (compileText dst x k n a)
  | .statementSwitch i x a => rewrite "statement-switch"
      (if dst then ["{"] ++ a.switch i (x.tokens true) id ++ ["}",";"] else ["switch"] ++ x.tokens false ++ ["{"] ++ a.tokens [] id)
  | .listLoop x vs b => rewrite "iteration-array" (["for"] ++ listHeader dst x vs ++ ["{"]) ++
      (if dst then localHelpers b.helpers else []) ++ b.render dst ++ same "end-loop" ["}",";"]
  | .choice c => rewrite "compile-switch" (c.render dst)
  | .phase y const m x =>
    rewrite "phase" ([y,if const then "::" else ":="] ++ x.render dst m ++ [";"])
  | .rebuild c => rewrite "reconstruction" (c.tokens dst)
  | .memory m => rewrite "storage" (m.tokens dst)
  | .owner i x op rest => (if !dst && i.immutable then
      rewrite "owner" ([x,"~",":>"] ++ (op.tokens false).drop 2)
    else ThorHeap.scopedTokens dst i.index x op) ++ rest.render dst
  | .cloneResult x k =>
    if !dst then rewrite "clone" ["return","pure",".","clone","(",x,")",";"] else
    let z := "__pure_" ++ toString k
    let a := z ++ "_allocator"
    let r := z ++ "_result_0"
    let s := z ++ "_slot_0"
    let value := s ++ "_value"
    let fn := z ++ "_body"
    [⟨.generated,"promotion-frame",[fn,"::","proc","(",s,":","^","$",s++"_T",",",z++"_procedure",":",
        "string",",",a,":","$",a++"_T",",",x,":","[","]","int",")","->","(",r,":","[","]","int",")","{"]⟩,
     ⟨.trusted,"promote-result",["defer","{",s,"^","=","__pure",".","promote","(",r,",",a,")",";","}",";"]⟩,
     ⟨.rewrite,"clone",["{",r,"=","pure",".","clone","(",x,")",";","return","transmute","(",
       "type_of","(",r,")",")",r,";","}",";","}",";"]⟩,
     ⟨.generated,"return-owner",[value,":","[","]","int",";",fn,"(","&",value,",","#","procedure",
       ",",a,",",x,")",";","return",value,";"]⟩]
  | .packedCall p => rewrite (if p.spread then "packed-call" else "dependent-call") (p.tokens dst)
  | .results _ b => b.render dst
  | .named => same "named-return" ["return",";"]
  | .jump br k => same "jump" ([if br then "break" else "continue"] ++
      (if k == "" then [] else [k]) ++ [";"])
  | .panic msg => same "panic" ["panic","(",msg,")",";"]
  | .seq a b => a.render dst ++ b.render dst
  | .scoped c b => same "register" ["defer"] ++ c.render dst ++ b.render dst
  | .readValue x a => rewrite "value-read" ((if x == "" then ["return"] else [x,":="]) ++ a.tokens dst ++ [";"])
  | .guardLoop k i g p b => rewrite "loop-test"
      ((if k == "" then [] else [k,":"]) ++ ["for"] ++ i ++ g.tokens dst ++ p ++ ["{"]) ++
      (if dst then localHelpers b.helpers else []) ++ b.render dst ++ same "end-loop" ["}",";"]
  | .doIf g b =>
    [⟨if g.tokens false == g.tokens true then .inherited else .rewrite,"condition",["if"] ++ g.tokens dst ++ ["do"]⟩] ++
      b.render dst
  | .branch g a b hasElse =>
    [⟨if g.tokens false == g.tokens true then .inherited else .rewrite,"condition",["if"] ++ g.tokens dst ++ ["{"]⟩] ++
      (if dst then localCells a.helpers else []) ++ a.render dst ++
      (if hasElse then
         match b with
         | .branch .. | .doIf .. => same "else-if" ["}","else"] ++ b.render dst
         | _ => same "else" ["}","else","{"] ++
           (if dst then localCells b.helpers else []) ++ b.render dst ++ same "end-if" ["}",";"]
       else same "end-if" ["}",";"])
  | .unpack names arg => same "unpack" (names.intersperse "," ++ [":=","**",arg,";"])
  | .typed r b => rewrite "typed-loop" (r.tokens dst) ++
      (if dst then b.helpers else []) ++ b.render dst ++
      rewrite "typed-end" (if dst then ["}",";","}",";","}",";"] else ["}",";"])
  | .loop k xs b => same "loop" ((if k == "" then [] else [k,":"]) ++ ["for"] ++ xs ++ ["{"]) ++
      (if dst then localHelpers b.helpers else []) ++ b.render dst ++ same "end-loop" ["}",";"]
  | .classify f x l => classifier dst f x l

def Guard.importsValid (ds : List ThorLibrary.Dep) (k : Option Nat) : Guard → Bool
  | .imported xs => xs.all (ThorLibrary.Piece.valid ds k)
  | .negate g | .paren g => g.importsValid ds k
  | .both l r | .either l r => l.importsValid ds k && r.importsValid ds k
  | _ => true

def Body.importsValid (ds : List ThorLibrary.Dep) (k : Option Nat) : Body → Bool
  | .printSite p => ThorLibrary.resolves ds p.ordinal "print" "thor:basic"
  | .imported xs => xs.all (ThorLibrary.Piece.valid ds k)
  | .results _ b => b.importsValid ds k
  | .guardLoop _ _ g _ b | .doIf g b => g.importsValid ds k && b.importsValid ds k
  | .branch g l r _ => g.importsValid ds k && l.importsValid ds k && r.importsValid ds k
  | .seq l r | .scoped l r => l.importsValid ds k && r.importsValid ds k
  | .typed _ b | .comparator _ b | .acquired _ _ _ _ b | .block b | .listLoop _ _ b | .loop _ _ b | .owner _ _ _ b => b.importsValid ds k
  | _ => true

-- The shared external effect used in Body.run must be the one reached
-- by actually resolving every projected call in this file, on either side.
theorem imported_effect (ds : List ThorLibrary.Dep) (k : Option Nat) (xs : List ThorLibrary.Piece)
    (e : Context) (fuel : Nat) (dst : Bool) (valid : (Body.imported xs).importsValid ds k) :
    e.effect ((xs.map (ThorLibrary.Piece.resolve ds dst)).flatMap (fun x => x.getD [])) =
      (Body.imported xs).run e fuel dst := by
  rw [ThorLibrary.resolved_call ds k dst xs valid]
  simp [Body.run,List.flatMap_map]

theorem imported_guard (ds : List ThorLibrary.Dep) (k : Option Nat) (xs : List ThorLibrary.Piece)
    (e : Context) (dst : Bool) (valid : (Guard.imported xs).importsValid ds k) :
    e.test ((xs.map (ThorLibrary.Piece.resolve ds dst)).flatMap (fun x => x.getD [])) =
      (Guard.imported xs).run e dst := by
  rw [ThorLibrary.resolved_call ds k dst xs valid]
  simp [Guard.run,List.flatMap_map]

def Body.linked (defs : List Words) (m : Mode) (ps : List Provider) (env : Aliases) : Body → Bool
  | .folded _ _ xs => (m == .aggressive || m == .override) && !xs.isEmpty &&
    xs.all (fun x => x.path.check ps env x.value)
  | .seq l r | .scoped l r | .branch _ l r _ => l.linked defs m ps env && r.linked defs m ps env
  | .owner _ x op rest => rest.linked defs m ps env && match op with
    | .fresh y .. | .clone _ _ y => x == y
    | _ => false
  | .results shape b => valueType shape && b.linked defs m ps env
  | .guardLoop _ _ _ _ rest | .doIf _ rest | .typed _ rest | .comparator _ rest | .acquired _ _ _ _ rest | .block rest | .listLoop _ _ rest | .loop _ _ rest => rest.linked defs m ps env
  | .textLine xs => (xs.flatMap ThorText.Piece.sites).all ThorText.Site.valid
  | .numbers u => u.valid
  | .printSite p => !p.fields.isEmpty && (p.fields.map (·.name)).eraseDups.length == p.fields.length
  | .format f => f.valid
  | .phase _ constant mode x =>
    mode == m && x == x.demanded constant true && x.valid m && x.deps.all defs.contains
  | .rebuild c => defs.contains c.row.decl && !c.row.offsets.isEmpty &&
      c.row.offsets.all (fun x => x + c.n < 2^31)
  | _ => true

end ThorFlow
