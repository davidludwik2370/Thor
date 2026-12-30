import StorageCheckpoint
import VetTickets

namespace Practical.Storage.Tickets
open PartC (sameAllocation)
open Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open VetTickets
open VetOwnership (pinned)
set_option autoImplicit false

-- Serialized operations on a single shared payload. A read or write
-- guard is itself a pin. Closing only a weak reference cannot retire it.
def run (w : Window) (h : Heap) (b : Book) : List Event → Heap
  | [] => h
  | e :: rest =>
    let next := step b e
    run w (if pinned b.cell && !pinned next.cell then retire h w.base else h) next rest

theorem physical (w h b es) (valid : Valid b) :
    run w h b es = if destructions b es = 0 then h else retire h w.base := by
  induction es generalizing h b with
  | nil => rfl
  | cons e es ih =>
    have good := (corresponds b valid e).2
    have count := (account (step b e) es good).2.2
    rw [run,ih _ _ good,destructions]
    cases hp : pinned b.cell <;> cases hn : pinned (step b e).cell <;>
      simp [hn] at count ⊢
    all_goals simp [count]

theorem lifecycle {w : Window} {h : Heap} (fresh : Fresh h)
    (owns : Production.Authority.CanEnd h w) (es : List Event) (s route) :
    let b := play initial es
    let k := run w h initial es
    Valid b ∧ (pinned b.cell → k = h ∧ active k (title s route w) ∧
      destructions initial es = 0) ∧ (¬pinned b.cell → destructions initial es = 1 ∧
        ∀ a : AccessPath, sameAllocation w.base a.allocation.base →
          (selected k a).life (idOf a) = .dead ∧ ∀ i n, ¬a.read k i n) := by
  have data := account initial es initial_valid
  have count : destructions initial es + (pinned (play initial es).cell).toNat = 1 := data.2.2
  refine ⟨data.1,?_,?_⟩
  · intro pin
    change pinned (play initial es).cell = true at pin
    rw [pin] at count
    have n : destructions initial es = 0 := by simpa using count
    have eq := physical w h initial es initial_valid
    simp [n] at eq
    exact ⟨eq,eq.symm ▸ (show active h (title s route w) from held owns.1 _ _),n⟩
  · intro pin
    change ¬pinned (play initial es).cell = true at pin
    have n : destructions initial es = 1 := by simpa [Bool.eq_false_iff.mpr pin] using count
    refine ⟨n,fun a same => ?_⟩
    have eq := physical w h initial es initial_valid
    simp [n] at eq
    rw [eq]
    have dead := revoked fresh (.release owns) same
    exact ⟨dead.1,dead.2.2⟩

def usable (b : Book) (t : Ticket) (wr : Bool) :=
  b.active.contains t && (t.kind == .write || (!wr && t.kind == .read))

theorem usable_pins {b t wr} (ok : usable b t wr) :
    pinned b.cell ∧ (wr → t.kind = .write) := by
  simp only [usable,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at ok
  have someCount : b.count t.kind ≠ 0 := by
    unfold Book.count
    simp only [ne_eq,List.countP_eq_zero]
    intro never
    simpa using never t ok.1
  rcases ok.2 with write|⟨no,read⟩
  · rw [write] at someCount
    exact ⟨by simp [pinned,Book.cell,someCount],fun _ => write⟩
  · rw [read] at someCount
    exact ⟨by simp [pinned,Book.cell,someCount],by simp [no]⟩

theorem closed_guard {b : Book} (ok : Valid b) (t : Ticket)
    (mem : t ∈ b.active) (es : List Event) (wr : Bool) :
    let final := play (step b (.release t)) es
    ¬usable final t wr ∧ step final (.release t) = final ∧
      ∀ k, step final (.acquire t k) = final := by
  have gone := expired_forever (b.close t) es t (ok.2.1 t mem) (ok.1.not_mem_erase)
  exact ⟨by simp [usable,step,mem,gone],copied_ticket_closes_once b es t ok mem⟩

end Practical.Storage.Tickets
