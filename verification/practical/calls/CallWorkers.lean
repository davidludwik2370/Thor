import CallGraph
import P3GeneralSourceWorkReview

namespace Practical.Calls.Work
open PartC Production.Standard Production.Standard.General Workers
set_option autoImplicit false

-- A callback may use a shared read or a reserved write range. Bounds
-- are in owner coordinates. Move and whole writes remain exclusive.
def reads (m : Mode) (i : Nat) := match m with
  | .part r => r.inside i
  | _ => True

def writes (m : Mode) (i : Nat) := m ≠ .read ∧ reads m i

theorem apart {m n : Mode} (ok : m.compatible n) {i}
    (left : reads m i) (right : reads n i) : ¬ writes m i ∧ ¬ writes n i := by
  cases m <;> cases n <;> try contradiction
  · exact ⟨fun h => h.1 rfl,fun h => h.1 rfl⟩
  · exact (separate ok left right).elim

inductive Event where
  | send (task : Task) (limit : Nat) (how : Launch)
  | wait (id : Nat) (take : Bool)

def step (q : Active) : Event → Option Active
  | .send task limit how => if task.mode.fits limit then reserve q task how else none
  | .wait id take => complete q id take

def run (q : Active) : List Event → Option Active
  | [] => some q
  | a::xs => (step q a).bind fun r => run r xs

def independent (q : Active) := q.Pairwise fun t u =>
  t.job ≠ u.job ∧ (t.allocation = u.allocation → u.mode.compatible t.mode)

theorem preserved {q r e} (ok : independent q) (yes : step q e = some r) :
    independent r := by
  cases e with
  | send t n how =>
    rw [step] at yes
    split at yes
    · obtain ⟨rfl,_,_,each⟩ := retained yes
      exact List.pairwise_cons.mpr ⟨fun u mem =>
        ⟨Ne.symm (each u mem).1,fun same => (each u mem).2 same.symm⟩,ok⟩
    · contradiction
  | wait id take =>
    have done : complete q id take = some r := yes
    unfold complete at done
    split at done <;> try contradiction
    simp only [Bind.bind,Option.bind_eq_some_iff] at done
    obtain ⟨_,_,last⟩ := done
    cases last
    exact List.Pairwise.filter _ ok

theorem prefixSafe {es q r} (start : independent q) (ran : run q es = some r) :
    independent r := by
  induction es generalizing q with
  | nil => cases ran; exact start
  | cons e es ih =>
    obtain ⟨_,hit,tail⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (preserved start hit) tail

-- A successful normal exit has a matching completion for each
-- reservation, including a creation failure executed inline.
theorem joined {q es} (ok : run q es = some []) {t} (pending : t ∈ q) :
    Event.wait t.job (t.mode == .move) ∈ es := by
  induction es generalizing q with
  | nil => cases ok; contradiction
  | cons e es ih =>
    obtain ⟨r,hit,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases e with
    | send job n how =>
      rw [step] at hit
      split at hit
      · obtain ⟨rfl,_⟩ := retained hit
        exact List.mem_cons_of_mem _ (ih tail (List.mem_cons_of_mem _ pending))
      · contradiction
    | wait id take =>
      by_cases eq : t.job = id
      · have finish : complete q id take = some r := hit
        unfold complete at finish
        split at finish <;> try contradiction
        rename_i a h
        have m : t ∈ q.filter (·.job == id) := List.mem_filter.mpr (And.intro pending (beq_iff_eq.mpr eq))
        rw [h] at m
        cases List.mem_singleton.mp m
        have right : (t.mode == .move) = take := by
          apply Classical.byContradiction
          intro h
          simp [guard,h] at finish
          contradiction
        exact List.mem_cons.mpr (.inl (by rw [eq,right]))
      · exact List.mem_cons_of_mem _ (ih tail ((completeExactly hit).2 t |>.mpr ⟨pending,eq⟩))

open Source.Raw.Work

theorem fallback (s p id lane after) :
    startOne s p id lane after .inlineHere =
      .advance p none {s with todo := .localRun lane (fun _ => after)} ∧
    startOne s p id lane after .remote =
      .advance p none {s with todo := after, remote := s.remote ++ [(id,lane)]} ∧
    startOne s p id lane after .unavailable =
      .stop (.trapped p "cannot allocate a worker") := ⟨rfl,rfl,rfl⟩

theorem waitForLane {s : Team} {job receipt take i}
    (existsToken : s.pending.lookup job = some receipt)
    (matchesToken : receipt.isSome = take)
    (busy : s.remote.findIdx? (·.1 == job) = some i) (p k choice) :
    synchronize s p job take k choice = pick s i choice := by
  simp [synchronize,existsToken,matchesToken,busy]

theorem drain {s : Team} (endOf : s.todo = .done) (pick : Nat)
    (returned : stepParent s pick = .stop (.returned [])) :
    done s.loans ∧ s.pending = [] ∧ s.remote = [] := by
  rw [stepParent,endOf] at returned
  simp only at returned
  split at returned
  · rename_i finish
    simpa [and_assoc] using finish
  · contradiction

end Practical.Calls.Work
