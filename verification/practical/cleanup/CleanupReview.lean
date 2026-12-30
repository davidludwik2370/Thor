import CleanupPublication
import P3GeneralTraceDebts

namespace Practical.Cleanup.Review
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Publication
open History.SourcePlace.Calls
variable {m : Machine}

-- Every nontrivial choice must be justified. A deterministic instruction
-- only needs one visit. This applies also to a refusal or a trapping arm.
structure Plan (m : Machine) where
  labels : Safety.Labels m
  fork : m.Control → Bool
  covers : ∀ s i, m.next s i = m.next s 0 ∨ fork s ∧ m.next s i = m.next s 1
  output : Config m → List Value → Option Proposal

variable (p : Plan m)

def event (q : Config m) (e : Move m) :=
  (row p.labels.paths q e,p.labels.binds q e)

def charge (initial : Heap) (q : Config m) (owed : Pure.Ledger) (e : Move m) :=
  Replay.account initial (event p q e).1 (event p q e).2 owed

-- Caller storage is immutable throughout a checked function. Restoring
-- the entry heap at publication must not conceal an earlier release.
def stable (initial h : Heap) :=
  decide (initial.next ≤ h.next) && h.shared.external == initial.shared.external &&
  old initial.next h.shared.objects == initial.shared.objects &&
  old initial.next h.shared.owners == initial.shared.owners

def localEffect (initial : Heap) (r : Row) :=
  match r.op with
  | some (.write w ..) | some (.release w) | some (.transfer w) | some (.relocate w) =>
    decide (initial.next ≤ w.base.generation)
  | _ => true

def test (initial : Heap) (q : Config m) (owed : Pure.Ledger)
    (more : Config m → Pure.Ledger → Bool) (i : Nat) :=
  match perform m q.1 (m.next q.2 i) with
  | .inl (.returned vs) =>
    (p.output q vs).any fun c => accepts initial q.1 vs owed c
  | .inl (.trapped ..) => true
  | .inl _ => false
  | .inr e =>
    localEffect initial (event p q e).1 && passes q.1 e.access && History.Recorded.identified (event p q e).1 &&
      (charge p initial q owed e).any fun ds => more e.after ds

-- Exhaustion is incomplete, never a successful leaf.
def check (initial : Heap) : Nat → Config m → Pure.Ledger → Bool
  | 0,_,_ => false
  | fuel+1,q,ds =>
    stable initial q.1 && (test p initial q ds (check initial fuel) 0 &&
      (!p.fork q.2 || test p initial q ds (check initial fuel) 1))

variable {p} {initial : Heap} {q : Config m} {ds : Pure.Ledger} {n : Nat}

theorem choices (ok : check p initial (n+1) q ds) (i : Nat) :
    test p initial q ds (check p initial n) i := by
  rw [check] at ok
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  rcases p.covers q.2 i with copy|⟨two,copy⟩
  · unfold test; rw [copy]; exact first
  · unfold test; rw [copy]
    simp only [two,Bool.not_true,Bool.false_or] at second
    exact second

theorem advance (ok : check p initial n q ds) {e : Move m} (hit : Tried m q e) :
    (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
    current (event p q e).1 ∧
    ∃ ds', Pure.changes initial (event p q e).1 (event p q e).2 ds ds' ∧
      check p initial (n-1) e.after ds' := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,hi⟩ := hit
    have passed := choices ok i
    rw [test,hi] at passed
    simp only [Bool.and_eq_true] at passed
    obtain ⟨⟨⟨_,perm⟩,auth⟩,debit⟩ := passed
    refine ⟨passesIff.mp perm,History.Recorded.authorizedRow auth,?_⟩
    cases act : charge p initial q ds e with
    | none => rw [act] at debit; contradiction
    | some next =>
      rw [act] at debit
      exact ⟨next,Replay.recorded act,debit⟩

theorem exit (ok : check p initial n q ds) {i vs}
    (done : perform m q.1 (m.next q.2 i) = .inl (.returned vs)) :
    ∃ c, p.output q vs = some c ∧ accepts initial q.1 vs ds c := by
  cases n with
  | zero => contradiction
  | succ n =>
    have passed := choices ok i
    simp only [test,done] at passed
    cases found : p.output q vs with
    | none => rw [found] at passed; contradiction
    | some c => rw [found] at passed; exact ⟨c,rfl,passed⟩

theorem activation (ok : check p initial n q ds)
    {log t} (ran : Safety.Recorded p.labels q log t) :
    authorized (log.map Prod.fst) ∧
    ∃ left, Pure.Tracked initial ds log left ∧ check p initial (n-log.length) t left := by
  induction ran generalizing n ds with
  | nil => exact ⟨by simp [authorized],ds,.done _,ok⟩
  | @cons q e xs t hit legal _ ih =>
    obtain ⟨_,auth,ds',change,more⟩ := advance ok hit
    obtain ⟨tail,last,tracked,rest⟩ := ih more
    refine ⟨?_,last,.more change tracked,?_⟩
    · intro x seen
      rcases List.mem_cons.mp seen with rfl|later
      · exact auth
      · exact tail _ later
    · rw [List.length_cons,show n-(xs.length+1) = n-1-xs.length by omega]
      exact rest

end Practical.Cleanup.Review
