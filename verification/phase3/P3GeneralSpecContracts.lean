import P3GeneralSpecPhases
import P3GeneralCallScope

/- A contract relates actual, converted operands to the first return
   from *this* call. Check the caller before entering, including calls
   that will never return. Check guarantees only after all defers. -/
namespace Production.Standard.General.Spec.Contract
open PartC (Site Value Callee)
open Source.Sequence.Fold Incoming Agreement Activation History Lifetime
set_option autoImplicit false

structure Bound (c : Effects.Model) (h : Application.Callable.Header)
    (api : Contracts.Interface) (terms : Contracts.Annotation) (s : Contracts.Summary) : Prop where
  selected : c.program.head h.key = some h
  written : c.clauses h.key = some (api,terms)
  ports : Ports.Matches c.types h api
  resolved : Contracts.resolve api terms = some s

-- Project every component from its own formal. Permissions and epochs
-- come from the caller, not from re-reading the current owner ticket.
def unpack (c : Effects.Model) (store : Heap) (ps : List Ports.Port)
    (vs : List Value) (xs : List Parts) :=
  ps.length = vs.length ∧ vs.length = xs.length ∧
  ∀ (i : Nat) p v x, ps[i]? = some p → vs[i]? = some v → xs[i]? = some x →
    encoded c.layout c.program store.shared p.type v x ∧ located store v x

def writable (h : Application.Callable.Header) (xs : List Parts) (arg : Agreement.Argument) :=
  ∀ (i : Nat) f x, h.inputs[i]? = some f → f.binder = arg.component.binder →
    xs[i]? = some x → ∀ b, x.backing b → b.path ∈ Agreement.parts arg →
      x.grants b.relative = none

def beforeCall (c : Effects.Model) (h : Application.Callable.Header) (api : Contracts.Interface)
    (s : Contracts.Summary) (store : Heap) (vs : List Value) (args : List Agreement.Argument) :=
  ∃ xs, unpack c store (h.inputs.map Ports.input) vs xs ∧
    args.map Agreement.Argument.component = api.inputs ∧
    (∀ x ∈ args, projected h xs x) ∧
    ∀ d ∈ s.demands, ∃ x ∈ args, x.component = d.input ∧ requires store args x d ∧
      (d.clause.kind ≠ .read → writable h xs x) ∧
      ∀ y ∈ args, d.destination = some y.component → writable h xs y

-- The output name qualifies each field, except for one direct result.
-- Do not confuse two fields of identical type or use the caller's
-- destination order to recover the results of a simultaneous return.
def outputs (c : Effects.Model) (h : Application.Callable.Header) (api : Contracts.Interface)
    (store : Heap) (vs : List Value) (ys : List (Contracts.Component × AccessPath)) :=
  let ps := h.outputs.map (Ports.output h.key.1)
  ys.map Prod.fst = api.outputs ∧
  ∃ xs, unpack c store ps vs xs ∧
    ∀ y ∈ ys, ∃ (i : Nat), ∃ p x leaf fields rows stock,
      ps[i]? = some p ∧ xs[i]? = some x ∧ Ports.Leaves c.types p.type fields ∧
      leaf ∈ fields ∧ Ports.component (h.outputs.length == 1) p leaf = y.1 ∧
      x.inventory leaf = some (y.2,rows,stock) ∧ ∃ b, x.backing b ∧ b.path = y.2

-- An owns destination is an address. Observe the same pointer operand
-- again in the post-state, before the caller changes that descriptor.
def readback (c : Effects.Model) (h : Application.Callable.Header) (store : Heap)
    (vs : List Value) (y : Agreement.Argument) :=
  ∃ (i : Nat), ∃ f v x rel rows, h.inputs[i]? = some f ∧ vs[i]? = some v ∧
    f.binder = y.component.binder ∧ Ports.qualify f.name rel = y.component.name ∧
    encoded c.layout c.program store.shared f.param.type v x ∧ located store v x ∧
    x.inventory (rel,y.component.shape) = some (y.path,rows,y.finalContents)

-- Snapshot the single named Boolean at publication. The issued value
-- has revision zero within the unique activation. Its copies retain the
-- identity of that snapshot. Storing a newly computed Boolean kills it.
def outcome (c : Effects.Model) (h : Application.Callable.Header)
    (id : Key) (vs : List Value) : Option Outcome := do
  let name ← Ports.flag h
  let [⟨_,some (_,binder)⟩] := h.outputs | none
  let [value] := vs | none
  result id (some ((binder,h.key.2),name,0,c.truth [value]))

abbrev Versions := Slot → Option Outcome

def write (old : Versions) (dest : Slot) (source : Option Outcome) : Versions :=
  fun x => if x = dest then source else old x

def justifies (m : Versions) (useAt : Slot) (actual : Outcome) (test : Contracts.Condition) :=
  ∃ observed, m useAt = some observed ∧ evidence actual observed test

def returns (c : Effects.Model) (h : Application.Callable.Header) (api : Contracts.Interface)
    (s : Contracts.Summary) (id : Key) (vs results : List Value) (f : Agreement.Frame) :=
  beforeCall c h api s f.before vs f.inputs ∧
  (∀ d ∈ s.demands, ∀ y ∈ f.inputs, d.destination = some y.component →
    readback c h f.after vs y) ∧
  outputs c h api f.after results f.outputs ∧
  f.flag = outcome c h id results ∧ Holds s f

-- The exit heap may change finalContents, never the entry projection.
def snapshot (x : Agreement.Argument) := (x.component,x.path,x.rows,x.contents)

-- Quantify over actual project calls AND checked standalone entries.
-- A call through a callback uses its dispatch target here. The body
-- cannot choose a smaller input domain because nobody called it.
abbrev Data (c : Effects.Model) := Stack.Data c.project

def callScope (c : Effects.Model) (d : Data c) (x : Stack.SiteOf) :=
  {Stack.scope d x with starts := c.root}

def obligations (c : Effects.Model) (data : Data c) (h : Application.Callable.Header)
    (api : Contracts.Interface) (terms : Contracts.Annotation) (s : Contracts.Summary) :=
  Bound c h api terms s ∧
  ∀ x : Stack.SiteOf, x.declaration = h.key →
    let sc := callScope c data x
    (∀ q log, Vetting.Reach (Flow.fromStarts c.project.machine sc.starts) q log →
      sc.entered q = some x.id → beforeCall c h api s q.1
        (Stack.args (α := Value) q.2.current) (sc.inputs q q)) ∧
    ∀ q t k body later, Activation.Run sc x.id q t k body later →
      (sc.inputs q t).map snapshot = (sc.inputs q q).map snapshot ∧
      ∃ results, Stack.exiting (α := Value) x.outer t.2 = some results ∧
        returns c h api s x.id (Stack.args (α := Value) q.2.current) results
          (observe sc x.id q t body later)

end Production.Standard.General.Spec.Contract
