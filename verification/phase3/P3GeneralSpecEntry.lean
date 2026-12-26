import P3GeneralSpecComposition
import P3GeneralSourceLifecycle
import P3GeneralAgenda
import P3GeneralChecking

/- Abstract declarations at a resolved specialization. Registration is
   finite. Calls, including recursive calls, consult the project table.
   No traversal algorithm or elaboration of raw source files is required. -/
namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Sequence.Fold
set_option autoImplicit false

inductive Hook where
  | ordinary | init | fini
  deriving DecidableEq

structure Procedure where
  header : Linking.Head Ground
  enclosing : List Callee
  captured : Locals
  path : Catalog.Path
  hook : Hook
  annotations : Attributes.Policy
  contract : Incoming.Clauses
  tree : Syntax
  -- Result indices still open when the declaration's result convention
  -- was chosen. Specializing T to int later does not undo promotion.
  unresolvedResults : List Nat := []

def Procedure.key (d : Procedure) := d.header.key

def parameters (m : Machine) (h : Linking.Head Ground) : List (String × Local) :=
  h.inputs.filterMap fun f =>
    if f.name == "_" || f.name == "" then none else
      let ro := h.pureFn || f.param.permission == .readOnly
      let a : Authority := fun path =>
        if ro && (.backing ∈ path || sliceValue m.types f.param.type && path.isEmpty)
        then some f.binder else none
      some (f.name,⟨slot (f.binder,h.key.2) false 0,f.param.type,a,false⟩)

def named (h : Linking.Head Ground) : List (String × Local) :=
  h.outputs.filterMap fun r => do
    let (name,atName) ← r.binder
    if name == "_" then none else
      some (name,⟨slot (atName,h.key.2) false 0,r.type,clear,false⟩)

def Procedure.frame (d : Procedure) (m : Machine) :=
  parameters m d.header ++ named d.header

-- Parameters and zero-initialized result slots share one activation.
-- There is no cell for an unnamed result. Preserve such a position
-- from the captured value when reloading named positions after defer.
def cells (m : Machine) : List (Slot × Ground × Value) → Env → Eval → Code
  | [],e,k => k e
  | (s,t,v)::rest,e,k => .bind (m.cell s t v) fun
    | [a] => cells m rest ((s,a)::e) k
    | _ => Choice.bad

def resultCell (m : Machine) (h : Linking.Head Ground) (e : Env)
    (pair : Result Ground × Value) : Code :=
  let (r,v) := pair
  if r.binder.isNone then values [v] else match address h e r with
    | none => Choice.bad
    | some a => m.actions.read r.type a

def returnPack (m : Machine) (h : Linking.Head Ground) (e : Env)
    (saved : List Value) : Code :=
  if saved.length != h.outputs.length then Choice.bad else
  Control.ordered ((h.outputs.zip saved).map (resultCell m h e))

structure EntryOps where
  -- Captures are existing slots (including persistent package slots),
  -- never independent initial values for local declarations.
  outer : Callee → Env
  scratch : Code
  publish : List Ground → Value → List Value → Code
  close : Value → Code

-- Publication is a representation operation. It may allocate fresh
-- backing but cannot choose the function's answer. Compare the captured
-- values *after* user cleanup with the caller's values *after* the
-- scratch scope closes. Their reference identities need not coincide.
def publication (p : Project Value) (ops : EntryOps) (h : Linking.Head Ground) :=
  ∀ token vs before n trace answer mid j more ignored after k,
    Runs p (ops.publish h.signature.results token vs) before n trace (.normal answer) mid j →
    Runs p (ops.close token) mid j more (.normal ignored) after k →
    ∃ ds, Safety.published before after ds vs answer ∧
      Safety.Inventory before vs ⟨after,ds,answer⟩

def promoted (m : Machine) (ops : EntryOps) (h : Linking.Head Ground)
    (e : Env) (scratch : Value) (t : Code) : Code :=
  .handle t fun
    | .ret p saved =>
      .bind (returnPack m h e saved) fun actual =>
        .bind (ops.publish h.signature.results scratch actual) fun answer =>
          sequence (ops.close scratch) (.finish (.ret p answer))
    | other => sequence (ops.close scratch) (.finish other)

-- Follow by-value storage only. A slice header carries backing, while a
-- pointer to a record does not make its pointee part of this result.
inductive Backed (n : Native) : Ground → Prop where
  | atom {x} : x ∈ ["string","Integer","Rational"] → Backed n (.native x)
  | slice {t} : Backed n (.slice t)
  | dynamic {t} : Backed n (.dynamic t)
  | soa {fs} : Backed n (.aggregate "soa[]" fs)
  | named {k} : Backed n (n.layout k) → Backed n (.declared k)
  | fixed {len t} : Backed n t → Backed n (.fixed len t)
  | field {tag fs} {f : String × Ground} : f ∈ fs → (tag = "union" ∨ f.1 ≠ "_") →
      Backed n f.2 → Backed n (.aggregate tag fs)

def promotes (n : Native) (h : Linking.Head Ground) (unresolved : List Nat) :=
  h.pureFn = true ∧ h.convention ∈ ["","odin"] ∧
    ((∃ i ∈ unresolved, i < h.outputs.length) ∨ ∃ r ∈ h.outputs, Backed n r.type)

-- A native return snapshots the entire pack. Only the promoted convention
-- re-reads named slots after user cleanup, including scalar siblings.
def closeSnapshot (ops : EntryOps) (scratch : Value) (t : Code) : Code :=
  .ensure t (fun _ => ops.close scratch)

open scoped Classical in
noncomputable def activate (m : Machine) (ops : EntryOps) (h : Linking.Head Ground)
    (unresolved : List Nat)
    (r : Meaning) : Control.Body Value := fun _ actuals serial =>
  match h.enter actuals serial with
  | none => Choice.bad
  | some params =>
    let first := params.map fun x => (x.storage,x.formal.param.type,x.value)
    let last := h.outputs.filterMap fun y => do
      let (_,p) ← y.binder
      return (slot (p,h.key.2) false serial,y.type,m.zero y.type)
    cells m (first ++ last) (ops.outer h.key) fun e =>
      if h.pureFn then .bind ops.scratch fun
        | [scratch] => if promotes m.types h unresolved
            then promoted m ops h e scratch (r.produce e)
            else closeSnapshot ops scratch (r.produce e)
        | _ => Choice.bad
      else r.produce e

def instanceOf (b : Basis) (ops : EntryOps) (d : Procedure) (r : Meaning) :=
  let model := b.calls.phase.context
  let frame := d.frame b.machine
  (frame.map Prod.fst).Nodup ∧
  (∀ row ∈ d.captured.flatten, b.constants row.2.slot.declared = none →
    (Resolved.read (ops.outer d.key) row.2.slot.declared).isSome) ∧
  body b (d.key::d.enclosing) d.header (frame::d.captured) d.tree r ∧
  (∀ i ∈ d.unresolvedResults, i < d.header.outputs.length) ∧
  (promotes b.machine.types d.header d.unresolvedResults →
    publication model.project ops d.header) ∧
  model.program.head d.key = some d.header ∧
  model.project.table d.key = some (activate b.machine ops d.header d.unresolvedResults r) ∧
  model.clauses d.key = d.contract ∧
  b.calls.phase.defs d.key = some ⟨d.header,r.effects,d.annotations⟩

def packageOf (p : Catalog.Project) (d : Procedure) : Option String := do
  let u ← p.units.find? fun u => u.files.any fun f => f.path == d.key.1.1
  return u.path

-- Dependencies choose the package rank. Within a package use the
-- defining file then declaration offset, independently of discovery
-- order or how often a procedure is invoked.
def precedes (p : Catalog.Project) (route : List String) (x y : Procedure) :=
  let rank := fun d => (packageOf p d).map route.idxOf |>.getD route.length
  let a := x.key.1
  let b := y.key.1
  decide (rank x < rank y) || (rank x == rank y &&
    (decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2.1 ≤ b.2.1))))

inductive EntryKind where
  | library
  | process (main : Callee)
  | tests (cases : List Callee)
  deriving DecidableEq

def EntryKind.keys : EntryKind → List Callee
  | .library => []
  | .process k => [k]
  | .tests ks => ks

structure Launch where
  kind : EntryKind
  globals : List Code
  globalLog : List Effect
  arguments : List String → Code
  testInput : Site → Code
  testClose : Site → List Value → Code
  admitted : PartC.Context → Prop

structure Chain where
  early : List Callee
  middle : EntryKind
  late : List Callee

def Chain.nullary (c : Chain) :=
  c.early ++ (match c.middle with | .process k => [k] | _ => []) ++ c.late

def lifecycle (n : NamesAt) (ds : List Procedure) (kind : EntryKind) :
    Option Chain := do
  let p := n.project
  let dirs ← Raw.Startup.route (Raw.Body.dependencies p n.answers) (p.units.map Catalog.Unit.path)
  guard (ds.all fun d => (packageOf p d).isSome)
  let sorted := ds.mergeSort (precedes p dirs)
  let group := fun tag => (sorted.filter (·.hook == tag)).map Procedure.key
  guard (kind.keys.all (group .ordinary).contains)
  return ⟨group .init,kind,(group .fini).reverse⟩

def entrySignature (d : Procedure) :=
  d.header.inputs = [] ∧ d.header.outputs = [] ∧ d.header.pureFn = false ∧
    d.header.convention = "odin" ∧ d.key.2 = []

def noArgs (k : Callee) : Code := .call k k.1 []

def testCall (l : Launch) (k : Callee) : Code :=
  .bind (l.testInput k.1) fun vs =>
    .ensure (.call k k.1 vs) (fun _ => l.testClose k.1 vs)

-- A library has no process. Tests take a harness argument instead of
-- acquiring the signature of main. Running an exported call in its
-- supplied environment never re-runs process initialization.
def process (l : Launch) (chain : Chain) (args : List String) : Option Code := do
  let middle ← match chain.middle with
    | .library => none
    | .process k => some [noArgs k]
    | .tests ks => some (ks.map (testCall l))
  return Control.ordered ([l.arguments args] ++ l.globals ++ chain.early.map noArgs ++ middle ++
    chain.late.map noArgs)

noncomputable def start (l : Launch) (chain : Chain) (exports : List (String × Callee)) :
    PartC.Context → Option Code := by
  classical
  exact fun input => if l.admitted input then
    match input with
    | .start args _ => process l chain args
    | .invoke name vs _ => (exports.lookup name).map fun k => .call k k.1 vs
    else none

end Production.Standard.General.Spec.Calculus
