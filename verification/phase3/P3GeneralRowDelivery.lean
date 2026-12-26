import P3GeneralRowPlace

namespace Production.Standard.General.Resolved.Core.Transfer
open PartC Control Contracts.Rows
set_option autoImplicit false

-- Evaluation of the destination freezes a particular place. An owner
-- change of its containing allocation invalidates this place, even if
-- the allocation itself has not moved.
structure Slot where
  part : Window
  epoch : Option Nat
  deriving DecidableEq

def freeze (h : Heap) (part : Window) : Slot :=
  ⟨part,h.shared.owners.lookup (Production.origin part.base)⟩

def Slot.contents (s : Slot) (h : Heap) : Option Value := do
  guard (s.part.size == 16 && s == freeze h s.part)
  let (block,_) ← readable h s.part 0 16
  return block

def recover (s : Slot) (h : Heap) (q : Receipt) : Option Window := do
  guard s.part.mutable
  receive h s.part.base (← s.contents h) q

-- One event sequence for one input, after binding the corresponding
-- destination. Storage for an append must already have been reserved.
-- A failed attempt emits no write. Source and slot permissions are
-- independent, and a successful store may not clobber the payload.
def perform (s : Slot) (h : Heap) (w : Window) (es : List Contracts.Rows.Event) :
    Option (Heap × Option Receipt) := do
  guard (Flow.endable h w)
  if !Contracts.Rows.delivered es then return (h,none)
  guard (Production.origin s.part.base != w.base)
  let block ← s.contents h
  guard (available block s.part.base.offset)
  let t ← w.owner
  let q := capture s.part.base w (t+1)
  let raw ← image q
  let k ← writeWindow 8 (Flow.reissue h w.base t) s.part 0 raw
  return (k,some q)

theorem retained {h w s es} (ready : Authority.CanEnd h w) (off : Contracts.Rows.delivered es = false) :
    perform s h w es = some (h,none) := by
  simp [perform,off,Flow.endableIff,ready,guard]

theorem originOfWrite {h w s es k q} (ok : perform s h w es = some (k,some q)) :
    Authority.CanEnd h w ∧ Contracts.Rows.delivered es = true ∧
    Production.origin s.part.base ≠ w.base ∧
    ∃ block t raw,
      s.contents h = some block ∧ available block s.part.base.offset = true ∧
      w.owner = some t ∧ q = capture s.part.base w (t+1) ∧
      image q = some raw ∧
      writeWindow 8 (Flow.reissue h w.base t) s.part 0 raw = some k := by
  unfold perform at ok
  obtain ⟨_,ready,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases active : Contracts.Rows.delivered es with
  | false => simp [active] at ok
  | true =>
    simp only [active,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
    obtain ⟨_,apart,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨block,live,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,space,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,ticket,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨raw,img,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,write,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [guard,failure,Flow.endableIff] at ready apart space
    exact ⟨ready,rfl,apart,block,t,raw,live,space,ticket,rfl,img,write⟩

theorem noStaleRead {s h q} (changed : s.epoch ≠
    h.shared.owners.lookup (Production.origin s.part.base)) : recover s h q = none := by
  have gone : s ≠ freeze h s.part := fun same => changed (congrArg Slot.epoch same)
  simp [recover,Slot.contents,gone,guard,failure]

-- Look up the physical slot by the formal binding identity. Validate
-- the complete sequence, including failed attempts, before committing.
abbrev Destinations := List (Site × Slot)

def route (binds : Destinations) (dst : Contracts.Component)
    (h : Heap) (w : Window) (es : List Contracts.Rows.Event) :
    Option (Heap × Option Receipt) := do
  let _ ← moved dst es
  let s ← binds.lookup dst.binder
  perform s h w es

theorem fromExit {p x d dst} (ok : Contracts.Rows.Checked p x d)
    (kind : d.clause.kind = .take) (target : d.destination = some dst)
    {binds : Destinations} {s} (actual : binds.lookup dst.binder = some s)
    {h w} (ready : Authority.CanEnd h w) :
    let es := x.actions d.input.binder
    route binds dst h w es = perform s h w es ∧
    (d.active (outcome x) = false → route binds dst h w es = some (h,none)) ∧
    ∀ k q, route binds dst h w es = some (k,some q) →
      d.active (outcome x) = true ∧ q.atSlot = s.part.base ∧
      q.target = w.base ∧ q.bytes = w.size ∧
      ∃ t, w.owner = some t ∧ q.ticket = t+1 := by
  have sent : moved dst (x.actions d.input.binder) = some (d.active (outcome x)) := by
    simpa [correct,kind,target] using ok.agrees
  have eq : route binds dst h w (x.actions d.input.binder) =
      perform s h w (x.actions d.input.binder) := by simp [route,sent,actual]
  refine ⟨eq,fun off => eq.trans (retained ready ((receipt sent).trans off)),?_⟩
  intro k q movedRow
  obtain ⟨_,ran,_,_,t,_,_,_,tk,id,_⟩ := originOfWrite (eq.symm.trans movedRow)
  subst q
  exact ⟨(receipt sent).symm.trans ran,rfl,rfl,rfl,t,tk,rfl⟩

end Production.Standard.General.Resolved.Core.Transfer
