import P3GeneralRowDelivery
import P3GeneralApplication

/- A direct .owns(slot, data) call on the model's 64-bit integer
   slices. Preserve the exact place and epoch captured while evaluating
   &slot. Argument reordering must move that fact, not recapture the
   address in the heap at call entry. The pointer is always a borrow.
   Other actuals can carry any value type. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Binding
open PartC Control Linking Contracts.Rows
set_option autoImplicit false

def header : Representation Ground := ⟨.slice (.native "int"),"slice-header",16⟩

def address (h : Heap) (place : Located header) : Transfer.Slot :=
  freeze h (Fixed.borrow place.capture.region)

theorem captured (h : Heap) (x : Located header) :
    (address h x).part.base = x.cell.region.base ∧
    (address h x).part.size = 16 ∧ (address h x).part.owner = none ∧
    ((address h x).part.mutable = true ↔ x.accessible ∧ x.cell.region.mutable = true) ∧
    (address h x).epoch = h.shared.owners.lookup (Production.origin x.cell.region.base) := by
  refine ⟨rfl,x.cell.size,rfl,?_,rfl⟩
  simp [address,freeze,Fixed.borrow,Located.capture,Authority.restrict,Located.accessible]

inductive Actual (α : Type) where
  | payload (owner : Window)
  | target (s : Transfer.Slot)
  | other (v : α)

variable {α : Type}

abbrev Local (α : Type) := Input (Actual α) Ground

-- Resolution identifies the declaration, never the first argument
-- which happens to have a compatible representation. Fail closed on
-- duplicate binder identities, even if just one has the expected type.
def find (args : List (Local α)) (key : Site) : Option (Local α) := do
  let [arg] := args.filter fun a => a.formal.binder == key | none
  return arg

theorem selectedActual {args : List (Local α)} {key a} (hit : find args key = some a) :
    a ∈ args ∧ a.formal.binder = key ∧ ∀ b ∈ args, b.formal.binder = key → b = a := by
  unfold find at hit
  split at hit
  · rename_i x eq
    cases hit
    have iff b : (b ∈ args ∧ b.formal.binder = key) ↔ b = a := by
      simpa [eq] using (List.mem_filter (x := b) (p := fun (a : Local α) => a.formal.binder == key)
        (as := args)).symm
    exact ⟨((iff a).mpr rfl).1,((iff a).mpr rfl).2,fun b hb eb => (iff b).mp ⟨hb,eb⟩⟩
  · contradiction

def classified (arg : Local α) (shape : Contracts.Shape) : Bool :=
  match shape,arg.formal.param.type,arg.value with
  | .flat,.slice (.native "int"),.payload _
  | .emptySlot,.pointer false (.slice (.native "int")),.target _ =>
      arg.formal.param.permission != .readOnly && arg.formal.param.supplied.isNone
  | _,_,_ => false

structure Pair where
  owner : Window
  slot : Transfer.Slot
  deriving DecidableEq

def select (args : List (Local α)) (src dst : Contracts.Component) : Option Pair := do
  guard (src.shape == .flat && dst.shape == .emptySlot)
  let a ← find args src.binder
  let b ← find args dst.binder
  guard (classified a src.shape && classified b dst.shape)
  let .payload w := a.value | none
  let .target s := b.value | none
  return ⟨w,s⟩

-- A successful match is backed by two actual operands from the entered
-- function. In particular a single formal cannot serve both roles.
theorem chosen {args : List (Local α)} {src dst pair}
    (matched : select args src dst = some pair) :
    src.binder ≠ dst.binder ∧ src.shape = .flat ∧ dst.shape = .emptySlot ∧
    ∃ a ∈ args, ∃ b ∈ args, a.formal.binder = src.binder ∧ b.formal.binder = dst.binder ∧
      classified a .flat ∧ classified b .emptySlot ∧
      a.value = .payload pair.owner ∧ b.value = .target pair.slot := by
  unfold select at matched
  obtain ⟨_,shapes,matched⟩ := Option.bind_eq_some_iff.mp matched
  obtain ⟨a,ha,matched⟩ := Option.bind_eq_some_iff.mp matched
  obtain ⟨b,hb,matched⟩ := Option.bind_eq_some_iff.mp matched
  obtain ⟨_,types,matched⟩ := Option.bind_eq_some_iff.mp matched
  simp [guard,failure] at shapes types
  simp only [shapes.1,shapes.2] at types
  split at matched <;> try contradiction
  split at matched <;> try contradiction
  rename_i _ w input _ s dest
  cases matched
  obtain ⟨ma,ka,_⟩ := selectedActual ha
  obtain ⟨mb,kb,_⟩ := selectedActual hb
  refine ⟨?_,shapes.1,shapes.2,a,ma,b,mb,ka,kb,types.1,types.2,input,dest⟩
  intro eq
  rw [eq,hb] at ha
  cases ha
  rw [input] at dest
  contradiction

-- The slot must actually be vacant on entry, even on the path that
-- declines the transfer. No payload or destination epoch can be
-- refreshed by evaluating a later argument.
def ready (h : Heap) (pair : Pair) : Bool :=
  let w := pair.owner
  let s := pair.slot
  Flow.endable h w && w.size % 8 == 0 && decide (w.size < 2^63) &&
  s.part.mutable && s.part.owner.isNone && decide (Production.origin s.part.base ≠ w.base) &&
  (s.contents h).any fun block => available block s.part.base.offset

theorem conditions {h pair} (valid : ready h pair) :
    Authority.CanEnd h pair.owner ∧ pair.owner.size % 8 = 0 ∧ pair.owner.size < 2^63 ∧
    pair.slot.part.mutable ∧ pair.slot.part.owner = none ∧
    Production.origin pair.slot.part.base ≠ pair.owner.base ∧
    ∃ storage, pair.slot.contents h = some storage ∧ available storage pair.slot.part.base.offset := by
  unfold ready at valid
  cases e : pair.slot.contents h <;>
    simp [e,Flow.endableIff,and_assoc] at valid ⊢
  exact valid

theorem expired {h pair}
    (changed : pair.slot.epoch ≠ h.shared.owners.lookup (Production.origin pair.slot.part.base)) :
    ready h pair = false := by
  have gone : pair.slot ≠ freeze h pair.slot.part := fun eq => changed (congrArg Transfer.Slot.epoch eq)
  simp [ready,Transfer.Slot.contents,gone,guard,failure]

theorem locked {h owner g x} (deny : ¬ Located.accessible (t := header) x) :
    ready h ⟨owner,address g x⟩ = false := by
  have no : (address g x).part.mutable = false := by
    cases test : (address g x).part.mutable with
    | false => rfl
    | true => exact (deny (((captured g x).2.2.2.1).mp test).1).elim
  simp [ready,no]

end Production.Standard.General.Resolved.Core.Transfer.Binding
