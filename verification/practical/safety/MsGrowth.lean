import MsInspect
import StorageResize

namespace Practical.Memory.Growth
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Storage
set_option autoImplicit false
open Resolved.Core.Transfer.Lists
open Inspect Production.Standard.General.History.SourcePlace.Calls.Rows

variable {h k : Heap} {s : Slice} {old : Window} {v need success next out}

-- A failed allocation leaves the actual extent alone. On the relocation
-- branch address reuse cannot confer a fresh ticket on an existing view.
theorem oldAlias (back : Space.Backed h (some old) v)
    (change : Space.Reserve h (some old) v need success k next out)
    (same : sameAllocation old.base s.ptr.window.base) (before : ok h s) :
    ok k s ↔ success = false ∨ need ≤ v.bits.length := by
  have activeBefore := Loans.live.mp (Bool.and_eq_true_iff.mp before).1
  have iffLive := (old_view back change same activeBefore).2.1
  constructor
  · intro live
    exact iffLive.mp (life_active (Loans.live.mp (Bool.and_eq_true_iff.mp live).1))
  · intro stayed
    cases change with
    | enough | refused => exact before
    | grow short => simp [Nat.not_le.mpr short] at stayed

theorem disjoint {prior}
    (change : Space.Reserve h prior v need success k next out)
    (apart : Space.apart prior s.ptr.window) (before : ok h s) :
    ok k s ∧ Space.apart next s.ptr.window := by
  have activeBefore := Loans.live.mp (Bool.and_eq_true_iff.mp before).1
  obtain ⟨held,other⟩ := reserve_frame (a := path (.local 0) s.ptr) change apart activeBefore.2
  exact ⟨(frame held).symm ▸ before,other⟩

-- Obtain the row via the actual post-reserve bytes. In contrast with a
-- saved pointer into the parent, this projects the child allocation.
theorem unpack {xs i w}
    (loaded : Loaded h (some old) v xs)
    (change : Space.Reserve h (some old) v (need*16) success k next out)
    (small : need*16 < 2^63) (selected : xs[i]? = some w) (dst : Site) :
    ∃ fresh a, next = some fresh ∧ readAt h dst old i w = some a ∧
      readAt k dst fresh i w = some a ∧ a.allocation.owner = none ∧
      ∀ j n, j+n ≤ w.size → a.read k j n := by
  obtain ⟨u,a,now,before,after,activeAfter,readonly,_,extent,_⟩ :=
    retained_row loaded change small selected dst
  exact ⟨u,a,now,before,after,readonly,fun j n fit =>
    (active_read activeAfter (fun _ _ _ => false)).2 j n (extent.symm ▸ fit)⟩

end Practical.Memory.Growth
