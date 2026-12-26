import P3GeneralSourceCompounds
import P3GeneralParameterUse
import P3GeneralSourceLayout

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Equations
set_option autoImplicit false

namespace Slot
-- Permission conversion needs a body judgment. Reserve an encoding
-- for a potential provider, but never infer a reader from the ABI.
-- Strip only immediate access modes. Nested modes and purity survive.
abbrev shaped := Types.portShape

theorem shapeContract {src dst : Signature Ground} (ok : shaped src dst.key) :
    (ParameterUse.bare dst).Accepts (ParameterUse.bare src) :=
  Types.permitted ok

-- A copy of a variable has only its interface. It can forget a
-- promise, but cannot acquire one from the slot's current contents.
def forwards (src : Signature Ground) (dst : Ground) : Bool :=
  match dst with
  | .callable _ _ ps _ =>
    shaped src dst && (List.range ps.length).all fun i =>
      !(ps[i]?.any (·.permission == .readOnly)) ||
        src.arguments[i]?.any (·.permission == .readOnly)
  | _ => false

theorem forwarded {src dst : Signature Ground} (ok : forwards src dst.key) :
    ParameterUse.Forwards dst src := by
  obtain ⟨layout,ports⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨shapeContract layout,?_⟩
  rintro i ⟨arg,atArg,ro⟩
  have bound := (List.getElem?_eq_some_iff.mp atArg).choose
  have checks := List.all_eq_true.mp ports i (List.mem_range.mpr bound)
  change (!(dst.arguments[i]?.any (·.permission == .readOnly)) ||
    src.arguments[i]?.any (·.permission == .readOnly)) = true at checks
  cases eq : src.arguments[i]? with
  | none => simp [atArg,ro,eq] at checks
  | some value => exact ⟨value,eq,by simpa [atArg,ro,eq] using checks⟩

end Slot

namespace Operand
-- Retain a producer's exact result pack. Only the value edge to
-- its consumer can forget a permission or ask for a separate proof.
def transfer (p : Site) (fromSlot : Layout.Origin) (src dst : Ground) :
    Option (List Layout.Transfer) := do
  if src == dst then return []
  let .callable f a xs ys := src | none
  let .callable g b ts us := dst | none
  let given : Signature Ground := ⟨f,a,xs,ys⟩
  let want : Signature Ground := ⟨g,b,ts,us⟩
  guard (Slot.shaped given want.key)
  if Slot.forwards given want.key then return []
  return [⟨p,fromSlot,given,want⟩]

theorem transferred {p origin} {src dst : Signature Ground}
    (ok : transfer p origin src.key dst.key = some []) : ParameterUse.Forwards dst src := by
  by_cases same : src = dst
  · subst dst
    exact ⟨⟨fun x => x,rfl,rfl,rfl⟩,fun _ h => h⟩
  apply Slot.forwarded
  have ne : (src.key == dst.key) = false := by simp [Signature.distinct,same]
  unfold transfer at ok
  rw [ite_eq_right (by rw [ne]; decide)] at ok
  change (do
    guard (Slot.shaped src dst.key)
    if Slot.forwards src dst.key then pure [] else pure [⟨p,origin,src,dst⟩] :
      Option (List Layout.Transfer)) = some [] at ok
  cases h : Slot.shaped src dst.key with
  | false => rw [h] at ok; contradiction
  | true =>
    cases f : Slot.forwards src dst.key with
    | true => rfl
    | false =>
      rw [h,f] at ok
      change some [Layout.Transfer.mk p origin src dst] = some [] at ok
      cases ok

theorem lostPermission {p origin} {src dst : Signature Ground} {t more}
    (edge : transfer p origin src.key dst.key = some (t :: more)) :
    t.atUse = p ∧ t.origin = origin ∧ t.offered = src ∧ t.requested = dst ∧
    ∃ i, ParameterUse.requires dst i ∧ ¬ ParameterUse.requires src i := by
  unfold transfer at edge
  split at edge
  · cases edge
  change (do
    guard (Slot.shaped src dst.key)
    if Slot.forwards src dst.key then pure [] else pure [⟨p,origin,src,dst⟩] :
      Option (List Layout.Transfer)) = some (t :: more) at edge
  cases ok : Slot.shaped src dst.key with
  | false => rw [ok] at edge; contradiction
  | true =>
    cases no : Slot.forwards src dst.key with
    | true => rw [ok,no] at edge; cases edge
    | false =>
      rw [ok,no] at edge
      change some [Layout.Transfer.mk p origin src dst] = some (t :: more) at edge
      cases edge
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      apply Classical.byContradiction
      intro absent
      have holds : Slot.forwards src dst.key := by
        apply Bool.and_eq_true_iff.mpr
        refine ⟨ok,List.all_eq_true.mpr (fun i _ => ?_)⟩
        change (!(dst.arguments[i]?.any (·.permission == .readOnly)) ||
          src.arguments[i]?.any (·.permission == .readOnly)) = true
        cases e : dst.arguments[i]? with
        | none => rfl
        | some f =>
          by_cases ro : f.permission = .readOnly
          · have yes : ParameterUse.requires src i := Classical.byContradiction
              (fun h => absent ⟨i,⟨f,e,ro⟩,h⟩)
            obtain ⟨g,present,mode⟩ := yes
            simp [present,mode]
          · simp [ro]
      exact Bool.noConfusion (holds.symm.trans no)

end Operand

namespace Types

-- Check one callback at an already chosen port. No body information
-- can make an overload or an erased value a candidate. Conversion
-- duties are attached to the written argument, never to a type key.
def Supplied.fitsPort (t : Ground) : Supplied → Bool
  | .value ty (some h) => ty == h.head.signature.key && Slot.shaped h.head.signature t
  | v => v.matchesType t

def Part.atPort (ty : Ground) : Part → Option Prototype
  | .target h => if Slot.shaped h.head.signature ty then some h else none
  | .family hs => Family.atPort hs ty
  | _ => none

-- One static source reference. Permission changes retain precisely
-- the obligations used at an ordinary callback boundary.
def argumentAt (s : Universe) (u : Frontend.Unit) (x : Tree) (p : Site) (arg : Part) (ts : List Ground) :
    Option (List Mention) := do
  if let [ty] := ts then
    if let some h := arg.atPort ty then
      let k := h.head.key
      let origin := if (declarations s).contains k.1 then Layout.Origin.declaration k else .localSlot k
      let duties ← Operand.transfer p origin h.head.signature.key ty
      return [⟨p,h.head,duties,none⟩]
  if let .applied [r] (some h) := arg then
    let [ty] := ts | none
    guard (r.type == h.head.signature.key)
    let node ← if (header x).kind == "FieldValue" then child x "value" else some x
    let call ← ungroup node
    guard ((header call).kind == "Call")
    let atName := Direct.nameSite u (← child call "callee")
    let duties ← Operand.transfer p (.result atName) r.type ty
    -- Calling the producer is already a reference in the child.
    -- The returned interface cannot borrow its implementation.
    if duties.isEmpty then return []
    return [⟨p,h.head,duties,none⟩]
  guard (arg.accepts ts)
  return []

end Types
end Production.Standard.General.Source.Raw
