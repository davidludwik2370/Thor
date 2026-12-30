import FnEmission
import FnSplice

namespace Practical.CheckedFn.Control
open PartC Production Production.Standard Production.Standard.General
open Flow History Safety Practical.Cleanup Order Program Practical.Calls
set_option autoImplicit false

-- Dynamic registrations are changes of the actual program cursor. A
-- successful action in another arm cannot register cleanup on this arm.
def point (h : Heap) (s : Program.Store) (cs : List Cmd) (pending : List Action)
    (outer : Stack Action) : Config machine := (h,show State from ⟨.run cs pending outer,s,[]⟩)

variable {h : Heap} {s : Program.Store} {root : Config machine}
    {pending : List Action} {outer : Stack Action} {rest : List Cmd}

theorem selected {yes no : Cmd}
    (ran : Kernel.Prefix machine root (point h s (.choose yes no :: rest) pending outer)) (i : Nat) :
    Kernel.Prefix machine root (point h s ((if i != 0 then yes else no)::rest) pending outer) :=
  .step (e := ⟨none,none,none,_⟩) ran ⟨i,rfl⟩

theorem registered {a saved : Action}
    (ran : Kernel.Prefix machine root (point h s (.register a::rest) pending outer))
    (captureAt : capture s a = some saved) :
    Kernel.Prefix machine root (point h s rest (saved::pending) outer) := by
  refine .step (e := ⟨none,none,none,_⟩) ran ⟨0,?_⟩
  have atOp : instruction ⟨.run (.register a::rest) pending outer,s,[]⟩ false =
      jumpTo (.run rest (saved::pending) outer) s := by
    simp [instruction,Program.execute,edge,Order.next,captureAt]
  change perform machine h (instruction ⟨.run (.register a::rest) pending outer,s,[]⟩ false) = _
  rw [atOp]
  rfl

theorem elision {m : Profile.Mode} {body : Cmd} {index}
    (off : m.assertions = false)
    (ran : Kernel.Prefix machine root
      (point h s (Guards.assertion m body index::rest) pending outer)) :
    Kernel.Prefix machine root (point h s rest pending outer) := by
  rw [Guards.elided off] at ran
  exact .step (e := ⟨none,none,none,_⟩) ran ⟨0,rfl⟩

theorem stopped {e} :
    ¬ Tried machine (point h s (.trap::rest) pending outer) e := by
  rintro ⟨i,op⟩
  change Sum.inl (α := Stop) (β := Move machine) (.trapped defaultSite "trap") = .inr e at op
  contradiction

-- A branch reaching a trap still has a complete, checked history up
-- to it. In particular, no hypothesis mentions payment of the ledger.
theorem guarded {r : Kernel.Rules machine} (ok : Kernel.accepts r root)
    (pos : Kernel.Prefix machine root (point h s (.trap::rest) pending outer)) :
    ∃ xs ds, Safety.Recorded r.p.labels root xs (point h s (.trap::rest) pending outer) ∧
      SourcePlace.Calls.Replay.ledger root.1 [] xs = some ds ∧
      r.gate (point h s (.trap::rest) pending outer) ds := by
  obtain ⟨xs,ran⟩ := Kernel.recorded ok pos
  obtain ⟨ds,paid,gate,_⟩ := Kernel.ledger ok ran
  exact ⟨xs,ds,ran,paid,gate⟩

-- Derive the sequence backing from the actual operand. Neither a lookup
-- of the original variable after evaluation nor a new release ticket
-- is allowed to stand in for the captured handle.
def resolve (m : Profile.Mode) (p : Site) (s : Program.Store) (src : Place) (tmp len width : Nat)
    (effects : Cmd) (index : Int) : Option Cmd := do
  let v ← fetch s src
  guard ((fetch s (.temp tmp)).isNone)
  Guards.readAfter m p src tmp effects ⟨v.window,len,width⟩ index

theorem rebound {m : Profile.Mode} {p : Site} {mode} {v w : Handle} {n tmp len width i view}
    (fromFile : m.dialect p = some mode) (checked : m.checked)
    (selectedView : Profile.select m p ⟨v.window,len,width⟩ i = some (.selected view))
    (initial : fetch s (.local n) = some v) (unused : fetch s (.temp tmp) = none)
    (effect : Cmd) :
    let a : Sequence := ⟨v.window,len,width⟩
    let saved := put (put s (.temp tmp) v) (.local n) w
    let off := (Calls.position len i).toNat * width
    resolve m p s (.local n) tmp len width effect i =
      Guards.readAfter m p (.local n) tmp effect a i ∧
    v.window.project off width v.window.mutable = some view.backing ∧
    (Guards.indexed m p tmp a i).bind
      (fun c => Program.execute ⟨.run [c] [] [],saved,[]⟩ false) =
      some (.load (source (.temp tmp)) v.window off width "bytes"
        (fun _ => ⟨.run [] [] [],saved,[]⟩)) := by
  exact ⟨by simp [resolve,initial,unused,guard],
    Guards.issuedRead fromFile checked selectedView (Guards.retained s v w n tmp) rfl⟩

end Practical.CheckedFn.Control
