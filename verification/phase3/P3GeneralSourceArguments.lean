import P3GeneralSourceArrayStorage

namespace Production.Standard.General.Source.Raw.Direct
open PartC (Site)
open Sequence.Fold Resolved.Core Control
set_option autoImplicit false

def arity (c : Direct) :=
  c.head.inputs.length + ((c.bundle.map Rest.Bundle.count).getD 1 - 1)

-- Reorder values only after evaluation. No call has access to its
-- caller's ownership ticket for private rest storage. The backing
-- outlives the entire activation, including the callee's own defers.
def withBacking (p : Site) (w : Window) (k : Item → Term Item) : Term Item :=
  .ensure (k (.data (.view (Fixed.borrow w)))) fun _ =>
    operations.prim p .retire [.backing w]

def deliver (c : Direct) (vs : List Item) : Term Item :=
  let call := fun xs => Term.call c.head.key c.atCall xs
  match c.bundle with
  | none => call vs
  | some b =>
    let w := c.head.inputs.length
    match (c.element b).bind Slot.inlineType,vs[b.slot]? with
    | some rep,some x =>
      let cells := x :: vs.drop w
      .bind ((Slot.Shape.fixed b.count rep).create c.atCall (.array cells)) fun
        | [.backing mem] =>
          withBacking c.atCall mem fun v => call ((vs.take w).set b.slot v)
        | _ => Resolved.malformed "variadic storage"
    | _,_ => Resolved.malformed "variadic element"

def invoke (c : Direct) (args : List (Term Item)) : Term Item :=
  Application.applyTo (c.slots.zip args) c.arity c.omitted c.deliver

theorem writtenOrder {p : Project Item} {c : Direct}
    {args : List (Term Item)} {h n xs parts k j vs ys r t l}
    (size : c.slots.length = args.length)
    (first : Arguments p args h n xs parts k j)
    (placed : Application.reorder c.slots parts c.arity c.omitted = some vs)
    (next : Runs p (c.deliver vs) k j ys r t l) :
    Runs p (c.invoke args) h n (xs ++ ys) r t l := by
  refine Application.writtenOrder (parts := parts) ?_ ?_ next
  · rwa [List.map_snd_zip (Nat.le_of_eq size.symm)]
  · rwa [List.map_fst_zip (Nat.le_of_eq size)]

theorem temporary (p : Site) (w : Window) (k : Item → Term Item) :
    (Fixed.borrow w).owner = none ∧ (Fixed.borrow w).base = w.base ∧
    withBacking p w k = .ensure (k (.data (.view (Fixed.borrow w)))) (fun _ =>
      .action (.release p w skip)) := ⟨rfl,rfl,rfl⟩

open scoped Classical
noncomputable def equation (c : Direct) : Equations.Rule Item
  | .inherited .call,o,ins,out,args =>
    if o.atSource = c.atCall ∧ c.inputs = some ins ∧ out = c.output ∧
       ins.length = c.slots.length ∧ args.length = ins.length
    then some (c.invoke args) else none
  | _,_,_,_,_ => none

theorem allTerms (c : Direct) (o : Occurrence) (ins)
    (here : o.atSource = c.atCall) (packed : c.inputs = some ins)
    (arity : ins.length = c.slots.length) :
    Equations.Defined c.equation (.inherited .call) o ins c.output := by
  intro args count
  simp [equation,here,packed,arity,count]

-- Fixed arguments, an omitted nil rest, named slices and spreads
-- reach the original activation directly, with no temporary storage.
theorem runs {files cmd} {p : Project Item} {c : Direct}
    {ds : Equations.Bodies Item files cmd} {d h n args xs parts k j vs locals body ys pos ret t l}
    (plain : c.bundle = none)
    (table : p.table = Linking.table (Equations.linked ds))
    (pick : Equations.matching ds c.head.key = [d]) (same : c.head = d.head)
    (size : c.slots.length = args.length)
    (first : Arguments p args h n xs parts k j)
    (placed : Application.reorder c.slots parts c.head.inputs.length c.omitted = some vs)
    (bound : c.head.enter vs j = some locals)
    (meaning : Equations.meaning cmd (d.rules c.atCall locals j) d.form = some body)
    (done : Runs p body k (j+1) ys (.ret pos ret) t l) :
    Runs p (c.invoke args) h n (xs ++ ys) (.normal ret) t l := by
  rw [same] at bound
  have eq := Equations.selected pick c.atCall bound
  rw [← table,meaning] at eq
  obtain ⟨f,active,evaluates⟩ := Option.map_eq_some_iff.mp eq
  refine writtenOrder (vs := vs) size first (by simpa [arity,plain] using placed) ?_
  simp only [deliver,plain]
  exact Control.invoke active (evaluates.symm ▸ done)

end Production.Standard.General.Source.Raw.Direct
