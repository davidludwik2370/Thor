import P3GeneralSourceArrayStorage
import P3GeneralStorage

/- A view is a header, independent of the slot that holds it. The
   backing is borrowed in element units with the layout selected at
   this use. All endpoints reach Sequence.checked as mathematical
   integers. In particular a wide unsigned value never becomes -1. -/
namespace Production.Standard.General.Source.Raw.Slot
open PartC (Site)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

abbrev Region := Production.Standard.General.Sequence

def window : Item → Option Window
  | .backing w | .data (.view w) => some w
  | _ => none

def region (elem : Ground) (base : Item) : Option Region := do
  let w ← window base
  let step := (← inlineType elem).size
  guard (0 < step ∧ w.size % step = 0 ∧ w.size / step < 2^63)
  return ⟨w,w.size / step,step⟩

theorem exactExtent {elem base a} (ok : region elem base = some a) :
    0 < a.stride ∧ a.count*a.stride = a.backing.size ∧ a.count < 2^63 := by
  simp only [region,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨w,_,s,_,_,good,rfl⟩ := ok
  simp [guard] at good
  exact ⟨good.1,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero good.2.1),good.2.2⟩

structure Endpoint where
  type : Ground
  constant : Option Int

inductive View where
  | range (count : Option Nat) (elem : Ground) (lo hi : Option Endpoint)
  | item (elem : Ground) (index : Endpoint)
  | length (elem : Ground)
  | member (elem : Ground) (negated : Bool)

def View.rule : View → Source.Rule
  | .range .. | .item .. => .bounds .sequence
  | .length _ => .inheritOdin .operation
  | .member .. => .extension "expr-membership"

def View.output : View → Ground
  | .range _ e .. => .slice e
  | .item e _ => e
  | .length _ => .native "int"
  | .member .. => ScalarOp.boolean

def Endpoint.accepts (b : Endpoint) :=
  (Body.reprOf b.type).any Scalars.integralType

-- Fixed bounds known at the site are checked before evaluation.
-- A missing endpoint and a supplied runtime operand are distinct.
def knownEnd (n : Nat) (native : Bool) (omitted : Int) :
    Option Endpoint → Option (Option Int)
  | none => some (some omitted)
  | some x => do
    let some v := x.constant | return none
    let i := if native then v else Calls.position n v
    guard (0 ≤ i ∧ i ≤ (n : Int))
    return some i

def View.inputs (op : View) (ty : Ground) (role : Wiring.Role) (native : Bool) :
    Option (List Wiring.Pack) := do
  guard (ty = op.output)
  let v := fun (t : Ground) => [(t,Wiring.Role.value)]
  match op with
  | .range count elem lo hi =>
    guard (role = .value)
    let bounds := lo.toList ++ hi.toList
    guard (bounds.all Endpoint.accepts)
    let base ← match count with
      | some n => do
        let l ← knownEnd n native 0 lo
        let h ← knownEnd n native n hi
        if let (some i,some j) := (l,h) then guard (i ≤ j)
        pure [(Ground.fixed n elem,Wiring.Role.place true false)]
      | none => some (v (.slice elem))
    let _ ← ofType (.slice elem)
    return base :: bounds.map fun b => v b.type
  | .item elem idx =>
    guard (idx.accepts && (match role with | .value | .place true _ => true | _ => false))
    guard (!native || idx.constant.all (· ≥ 0))
    return [v (.slice elem),v idx.type]
  | .length elem =>
    guard (role = .value)
    return [v (.slice elem)]
  | .member elem _ =>
    guard (role = .value)
    let _ ← Body.reprOf elem
    return [v elem,v (.slice elem)]

def access (p : Site) (owner : Mixed.Owner) (checked : Bool) (form : Calls.Subscript)
    (a : Region) (xs : List Item) (finish : Window → Term Item) : Term Item :=
  match owner,xs.mapM (fun x => (Scalars.integralValue x).map Prod.snd) with
  | .subscript .sequence mode,some keys =>
    if keys.length != form.arity then Resolved.malformed "slice operands" else
    match a.checked (mode == .native) form keys with
    | some part => finish part.backing
    | none => if checked then trap p "bounds"
      else .action (.opaque p none (Resolved.malformed "unchecked slice bounds"))
  | _,_ => Resolved.malformed "slice index"

end Production.Standard.General.Source.Raw.Slot
