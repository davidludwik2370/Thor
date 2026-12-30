import FnKernel

namespace Practical.CheckedFn.Segment
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup History.SourcePlace.Calls
set_option autoImplicit false

-- A return from a fragment can transfer control to dispatch instead
-- of publishing the current heap. A trapping edge does neither.
variable {m : Machine}
abbrev EndAt (m : Machine) := Config m → Pure.Ledger → List Value → Bool

def leaf (p : Review.Plan m) (h : Heap) : EndAt m := fun q ds vs =>
  (p.output q vs).any fun c => Publication.accepts h q.1 vs ds c

def test (p : Review.Plan m) (h : Heap) (last : EndAt m)
    (q : Config m) (ds : Pure.Ledger) (more : Kernel.Region m) (i : Nat) :=
  match perform m q.1 (m.next q.2 i) with
  | .inl (.returned vs) => last q ds vs
  | .inl (.trapped ..) => true
  | .inl _ => false
  | .inr e =>
    Review.localEffect h (Review.event p q e).1 && passes q.1 e.access &&
      History.Recorded.identified (Review.event p q e).1 &&
      (Review.charge p h q ds e).any (more e.after)

def run (p : Review.Plan m) (h : Heap) (last : EndAt m) : Nat → Kernel.Region m
  | 0 => fun _ _ => false
  | n+1 => fun q ds => Review.stable h q.1 &&
    (test p h last q ds (run p h last n) 0 &&
      (!p.fork q.2 || test p h last q ds (run p h last n) 1))

variable {p : Review.Plan m} {h : Heap} {last : EndAt m} {start q : Config m}
  {ds : Pure.Ledger} {n : Nat} {e : Move m}

theorem same (p : Review.Plan m) (h : Heap) (n : Nat) :
    run p h (leaf p h) n = Review.check p h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q ds
    rw [run,ih,Review.check]
    have eq : test p h (leaf p h) q ds (Review.check p h n) =
        Review.test p h q ds (Review.check p h n) := by
      funext i
      unfold test Review.test
      cases perform m q.1 (m.next q.2 i) with
      | inl a => cases a <;> rfl
      | inr => rfl
    dsimp only
    rw [eq]

theorem all (ok : run p h last (n+1) q ds) (i : Nat) :
    test p h last q ds (run p h last n) i := by
  rw [run] at ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  rcases p.covers q.2 i with eq|⟨two,eq⟩
  · unfold test; rw [eq]; exact a
  · simp only [two,Bool.not_true,Bool.false_or] at b
    unfold test; rw [eq]; exact b

def permission (p : Review.Plan m) (h : Heap) (q : Config m) (e : Move m) :=
  (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
    current (Review.event p q e).1 ∧ Functions.privateStep h (Review.event p q e).1

theorem move (ok : run p h last n q ds) (hit : Tried m q e) :
    permission p h q e ∧ ∃ next, Review.charge p h q ds e = some next ∧
      run p h last (n-1) e.after next := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,step⟩ := hit
    have yes := all ok i
    simp only [test,step,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨mine,legit⟩,auth⟩,more⟩ := yes
    refine ⟨⟨passesIff.mp legit,History.Recorded.authorizedRow auth,Review.privacy mine⟩,?_⟩
    cases charge : Review.charge p h q ds e with
    | none => rw [charge] at more; contradiction
    | some next => rw [charge] at more; exact ⟨_,rfl,more⟩

-- This history records every issued move in order, without pre-filtering
-- by authority or liveness. It can stop immediately before a failing edge.
inductive Raw (p : Review.Plan m) : Config m → Safety.Trace → Config m → Prop where
  | nil {q : Config m} : Raw p q [] q
  | cons {q : Config m} {e : Move m} {log t} : Tried m q e → Raw p e.after log t →
      Raw p q (Review.event p q e::log) t

variable {xs : Safety.Trace}
theorem reached (ok : run p h last n start ds) (path : Raw p start xs q) :
    Safety.Recorded p.labels start xs q ∧
    ∃ left, Replay.ledger h ds xs = some left ∧ run p h last (n-xs.length) q left := by
  induction path generalizing n ds with
  | nil => exact ⟨.nil _,_,rfl,ok⟩
  | cons hit _ ih =>
    obtain ⟨yes,after,charged,tail⟩ := move ok hit
    obtain ⟨ran,left,account,passed⟩ := ih tail
    refine ⟨.cons hit yes.1 ran,left,?_,?_⟩
    · rw [Replay.ledger]
      unfold Review.charge at charged
      rw [charged]
      exact account
    · rw [List.length_cons,Nat.add_comm,Nat.sub_add_eq]
      exact passed

theorem prefixSafe (ok : run p h last n start ds) (path : Raw p start xs q) :
    Functions.preserves h q.1 ∧ (∀ e, Tried m q e → permission p h q e) ∧
      ∀ i a, perform m q.1 (m.next q.2 i) = .inl a →
        (∃ vs, a = .returned vs) ∨ (∃ site why, a = .trapped site why) := by
  obtain ⟨_,_,_,passed⟩ := reached ok path
  cases eq : n-xs.length with
  | zero => rw [eq] at passed; contradiction
  | succ k =>
    rw [eq] at passed
    have currentState := passed
    rw [run] at currentState
    refine ⟨Review.stable_state (Bool.and_eq_true_iff.mp currentState).1,
      fun _ tried => (move passed tried).1,?_⟩
    intro i a ended
    have yes := all passed i
    rw [test,ended] at yes
    cases a <;> first
      | exact .inl ⟨_,rfl⟩
      | exact .inr ⟨_,_,rfl⟩
      | contradiction

theorem returned (ok : run p h last n start ds) (path : Raw p start xs q) {i vs}
    (done : perform m q.1 (m.next q.2 i) = .inl (.returned vs)) :
    ∃ left, Replay.ledger h ds xs = some left ∧ last q left vs := by
  obtain ⟨_,left,account,passed⟩ := reached ok path
  cases eq : n-xs.length with
  | zero => rw [eq] at passed; contradiction
  | succ k =>
    rw [eq] at passed
    have yes := all passed i
    rw [test,done] at yes
    exact ⟨_,account,yes⟩

end Practical.CheckedFn.Segment
