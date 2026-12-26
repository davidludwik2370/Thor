import P3GeneralSourceGatherScope

namespace Production.Standard.General.Source.Raw.Collection
open PartC (Site Callee Effect)
open Body Resolved.Core Control Equations
set_option autoImplicit false

variable {c : Body.Context}

abbrev Fetch := Term Item

-- Fetch happens inside the visit. For live arrays this is a load
-- from the original place. A value domain has already produced its
-- snapshot. Filter and producer share the same lexical row.
def visit (x : Construction c) (env : Layout.Activation Item) (fetch : Fetch) :
    Iteration.Row Item where
  fetch := fetch
  filter vs := x.filter.map fun b => resume x.input.keys env b.code vs env.serial
  produce vs := Control.ordered (x.output.map fun y => resume x.input.keys env y.code vs env.serial)

def enter (x : Construction c) (env : Layout.Activation Item) :=
  Control.ordered (x.input.pieces.map fun y => Layout.instantiate y.code env)

-- An integer comprehension evaluates both bounds once. In particular
-- an inclusive maximum endpoint cannot wrap a machine-sized counter.
def interval (d : Interval.Domain c) (inputs : List Item) : Option (List Fetch) := do
  let [a,b] := inputs | none
  let (left,lo) ← Scalars.integralValue a
  let (right,hi) ← Scalars.integralValue b
  guard (left == d.rep && right == d.rep)
  let count := (hi - lo + if d.inclusive then 1 else 0).toNat
  (List.range count).mapM fun (i : Nat) => do
    let v ← Scalars.number d.rep (lo+i) false
    return values (if d.keys.isEmpty then [] else [v])

def indexed (d : ArrayIteration.Input c) (inputs : List Item) : Option (List Fetch) := do
  let [base] := inputs | none
  let (n,location) ← match d.extent,d.ty with
    | some n,_ => pure (n,base)
    | _,.aggregate "soa[]" row => do pure (← Columns.count row base,base)
    | _,_ => do
      let v ← Slot.region d.spec.elem base
      pure (v.count,Item.backing v.backing)
  -- A fixed array bound by value needs its own lexical storage
  -- until the last use in this iteration. Do not expose a stack
  -- cell from a completed fetch to the continuation.
  if !d.spec.ref && d.spec.elementName then
    if let .fixed .. := d.spec.elem then return ← none
  return (List.range n).map fun i => ArrayIteration.visit d.spec location i values

-- Native inputs retain the chosen order of occurrences. Discarding
-- the first name does not shift the value or byte index into its slot.
def project (x : Extra c) (items : List (List Item)) : Option (List Fetch) :=
  items.mapM fun row => do return values (← x.positions.mapM (fun j => row[j]?))

def fetches (d : Domain c) (inputs : List Item) : Option (List Fetch) :=
  match d with
  | .interval h => interval h inputs
  | .indexed h => indexed h inputs
  | .native _ => none

-- Keyed enumeration admits each occurrence once and allows any
-- order. The caller still has to show which entries were present in
-- that very source object. Native iteration over sequences is ordered.
def enumerated (d : Extra c) (stored order : List (List Item)) (steps : List Fetch) :=
  (if Calls.Gather.keyed (shape d.ty) then order.Perm stored else order = stored) ∧
    project d order = some steps

def build (x : Construction c) (env : Layout.Activation Item) (b : Iteration.Builder Item)
    (init : Item) (source : Term Item) : Term Item :=
  .bind source fun vs =>
    match fetches x.input vs with
    | some fs => Iteration.build b x.atUse (fs.map (visit x env)) init
    | none => Resolved.malformed "missing collection domain"

-- At the general representation boundary the same clauses handle
-- keyed, range and sequence deliveries. The fixed extent depends on
-- the final cardinality after all accepted visits, not the input count.
def stream (x : Construction c) (inputs : List Item) (fs : List Fetch)
    (nativeItems : Ground → Item → List (List Item) → Prop) :=
  match x.input with
  | .native d => ∃ base stored order, inputs = [base] ∧ nativeItems d.ty base stored ∧
      enumerated d stored order fs
  | src => fetches src inputs = some fs

inductive Completed {cols : Gather.Columns} {dst : Gather.Target cols}
    (x : Construction c) (env : Layout.Activation Item) (p : Project Item)
    (b : Iteration.Builder Item) (view : Gather.View Item dst)
    (nativeItems : Heap → Ground → Item → List (List Item) → Prop) (init : Item)
    (h : Heap) (n : Nat) : List Effect → Item → List (Gather.Row cols) → Heap → Nat → Prop where
  | formed {xs inputs g i fs ys value rows k j}
      (same : x.answer.matches dst view.source)
      (once : Runs p (enter x env) h n xs (.normal inputs) g i)
      (order : stream x inputs fs (nativeItems g))
      (empty : Gather.Holds view.repr dst g init [])
      (steps : Gather.Visits p b view (fs.map (visit x env)) g i init [] ys value rows k j) :
      Completed x env p b view nativeItems init h n (xs ++ ys) value rows k j

theorem completed {cols : Gather.Columns} {dst : Gather.Target cols}
    {x : Construction c} {env p b} {view : Gather.View Item dst}
    {nativeItems init h n xs value rows k j}
    (ok : Completed x env p b view nativeItems init h n xs value rows k j) :
    x.answer.type rows.length = Gather.output rows.length dst ∧
    Gather.Holds view.repr dst k value rows ∧
    (x.input matches .interval _ | .indexed _ →
      Runs p (build x env b init (enter x env)) h n xs (.normal [value]) k j) := by
  cases ok with
  | formed same once order _ steps =>
    have proofOf := Gather.success steps x.atUse
    refine ⟨delivered same _,proofOf.2,?_⟩
    intro direct
    unfold build
    apply Control.bind once
    unfold stream at order
    cases hd : x.input <;> simp [hd] at direct order
    all_goals simp only [order]; exact proofOf.1

end Production.Standard.General.Source.Raw.Collection
