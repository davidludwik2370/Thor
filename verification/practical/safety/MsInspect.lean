import MsCells
import StorageArena
import VtRights

namespace Practical.Memory.Inspect
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Storage
set_option autoImplicit false

-- Retain generation and ticket even on a non-owning projection. The
-- actual span may be smaller than the saved window.
structure Slice where
  ptr : Handle
  start : Nat
  size : Nat
  deriving DecidableEq

def ok (h : Heap) (s : Slice) :=
  Loans.available h (path (.local 0) s.ptr) && decide (s.start + s.size ≤ s.ptr.window.size)

def use (s : Slice) := Vetting.Access.read s.ptr.window s.start s.size
def current (h : Heap) (s : Slice) := (path (.local 0) s.ptr).read h s.start s.size

variable {h k : Heap} {s : Slice}
theorem read (yes : ok h s) : current h s :=
  (active_read (Loans.live.mp (Bool.and_eq_true_iff.mp yes).1) (fun _ _ _ => false)).2 _ _
    (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2)

theorem legal (yes : ok h s) : Vetting.legal h (use s) := (read yes).2

theorem frame (untouched : Practical.Storage.Frame h k s.ptr.window.base) :
    ok k s = ok h s := by
  simp only [ok,Loans.available,path,untouched.1,untouched.2]

theorem gone (missing : ¬live h.shared s.ptr.window.base) : ¬ok h s :=
  fun yes => (Practical.Storage.expired (a := path (.local 0) s.ptr) missing).2.2 _ _ (read yes)

theorem revoked {w : Window} (same : sameAllocation w.base s.ptr.window.base) :
    ¬ok (retire h w.base) s :=
  gone fun still => ((releasedViews ..).mp still).2 same

theorem sold {t} (stamp : s.ptr.epoch = some t) :
    ¬ok (reissue h (origin s.ptr.window.base) t) s :=
  fun yes => Lifetime.expired (old := path (.local 0) s.ptr) rfl stamp h (read yes).1

-- An arena exit revokes every retained reference into the retired
-- generation. An unrelated arena cannot invalidate the observation.
theorem arena {ws : List Window} :
    ok (Arena.after h ws) s ↔ ok h s ∧ ∀ w ∈ ws, ¬sameAllocation w.base s.ptr.window.base := by
  induction ws generalizing h with
  | nil => simp [Arena.after]
  | cons w ws ih =>
    change ok (Arena.after (retire h w.base) ws) s ↔ _
    rw [ih]
    by_cases matchW : sameAllocation w.base s.ptr.window.base
    · simp [revoked (h := h) matchW,matchW]
    · have disjoint : ¬sameAllocation s.ptr.window.base w.base :=
        fun e => matchW ⟨e.1.symm,e.2.symm⟩
      rw [frame (retired_frame h disjoint)]
      simp only [List.forall_mem_cons,matchW,not_false_eq_true,true_and]

end Practical.Memory.Inspect
