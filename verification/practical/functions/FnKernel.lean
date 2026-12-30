import CleanupInvariant
import CleanupSettlement
import CleanupCustody

namespace Practical.CheckedFn.Kernel
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup
set_option autoImplicit false

-- The checker has no oracle for the successor set. The same machine
-- used by evaluation supplies both instructions and coverage of choices.
variable {m : Machine}
structure Rules (m : Machine) where
  p : Review.Plan m
  gate : Config m → Pure.Ledger → Bool := fun _ _ => true

abbrev Region (m : Machine) := Config m → Pure.Ledger → Bool

def visit (r : Rules m) (h : Heap) (next : Region m) (q : Config m) (ds : Pure.Ledger) :=
  r.gate q ds && Review.stable h q.1 &&
    Review.test r.p h q ds next 0 && (!r.p.fork q.2 || Review.test r.p h q ds next 1)

-- At a cut only an independently checked loop head may resume the
-- search. No implicit success at a back edge or at budget exhaustion.
def walk (r : Rules m) (h : Heap) (heads : Region m) : Nat → Region m
  | 0 => heads
  | n+1 => visit r h (walk r h heads n)

def finite (r : Rules m) (q : Config m) (fuel : Nat) :=
  walk r q.1 (fun _ _ => false) fuel q []

-- A certificate need not enumerate a possibly infinite state space.
-- It supplies an entrance and a bounded test from each represented
-- loop head. An exact cycle can also use the finite table adapter.
def accepts (r : Rules m) (start : Config m) :=
  ∃ heads : Region m,
    (∃ n, walk r start.1 heads n start []) ∧
    ∀ q ds, heads q ds → ∃ n, walk r start.1 heads (n+1) q ds

variable {r : Rules m} {start q : Config m} {ds : Pure.Ledger} {n : Nat}

theorem bounded (ok : finite r start n) : accepts r start :=
  ⟨fun _ _ => false,⟨n,ok⟩,fun _ _ impossible => nomatch impossible⟩

theorem branches {more h} (ok : visit r h more q ds) (i : Nat) :
    Review.test r.p h q ds more i := by
  simp only [visit,Bool.and_eq_true] at ok
  rcases r.p.covers q.2 i with a|⟨fork,b⟩
  · unfold Review.test; rw [a]; exact ok.1.2
  · have right := ok.2
    simp only [fork,Bool.not_true,Bool.false_or] at right
    unfold Review.test; rw [b]; exact right

-- Only used as an intermediate lemma. Neither closure nor physical
-- safety is an assumption of the function theorem.
def audited (r : Rules m) (start : Config m) :=
  ∃ inv, Review.Closed r.p start inv ∧ ∀ q ds, inv q ds → r.gate q ds ∧
    ∀ i, ∃ next, Review.test r.p start.1 q ds next i

theorem derive (ok : accepts r start) : audited r start := by
  obtain ⟨heads,first,loop⟩ := ok
  let inv := fun q ds => ∃ n, walk r start.1 heads (n+1) q ds = true
  have expand : ∀ n q ds, walk r start.1 heads n q ds → inv q ds := by
    intro n q ds hit
    cases n with
    | zero => exact loop _ _ hit
    | succ n => exact ⟨n,hit⟩
  have expose : ∀ q ds, inv q ds → ∃ more : Region m,
      visit r start.1 more q ds ∧ ∀ t left, more t left → inv t left := by
    rintro q ds ⟨n,test⟩
    exact ⟨_,test,expand n⟩
  obtain ⟨n,beginning⟩ := first
  refine ⟨inv,⟨expand n _ _ beginning,?_⟩,?_⟩
  · intro q ds live
    obtain ⟨more,pass,follow⟩ := expose q ds live
    have good := pass
    simp only [visit,Bool.and_eq_true] at good
    exact ⟨good.1.1.2,more,follow,branches pass⟩
  · intro q ds live
    obtain ⟨more,pass,_⟩ := expose q ds live
    have good := pass
    simp only [visit,Bool.and_eq_true] at good
    exact ⟨good.1.1.1,fun i => ⟨more,branches pass i⟩⟩

-- A raw prefix imposes no legal-step condition. In particular, the
-- attempted access about to fail is never removed from consideration.
inductive Prefix (m : Machine) (start : Config m) : Config m → Prop where
  | first : Prefix m start start
  | step {t e} : Prefix m start t → Tried m t e → Prefix m start e.after

theorem recorded (ok : accepts r start) (path : Prefix m start q) :
    ∃ xs, Safety.Recorded r.p.labels start xs q := by
  obtain ⟨inv,closed,_⟩ := derive ok
  induction path with
  | first => exact ⟨[],.nil _⟩
  | @step t e _ hit ih =>
    obtain ⟨xs,ran⟩ := ih
    obtain ⟨_,_,_,here⟩ := Review.histories closed closed.begins ran
    have step := Review.next_step closed here hit
    exact ⟨_,Custody.append ran (.cons hit step.1 (.nil _))⟩

theorem attempt (ok : accepts r start) (path : Prefix m start q) {e} (edge : Tried m q e) :
    (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
    (∀ a ∈ r.p.labels.paths q e, a.current q.1) ∧
    Functions.privateStep start.1 (row r.p.labels.paths q e) ∧
    Functions.preserves start.1 q.1 ∧ Prefix m start e.after := by
  obtain ⟨inv,closed,_⟩ := derive ok
  obtain ⟨_,ran⟩ := recorded ok path
  obtain ⟨_,_,_,here⟩ := Review.histories closed closed.begins ran
  have step := Review.next_step closed here edge
  exact ⟨step.1,step.2.1.2,step.2.2.1,Review.stable_state (closed.each _ _ here).1,.step path edge⟩

theorem ledger {xs} (ok : accepts r start) (ran : Safety.Recorded r.p.labels start xs q) :
    ∃ ds, SourcePlace.Calls.Replay.ledger start.1 [] xs = some ds ∧ r.gate q ds ∧
      ∀ i, ∃ next, Review.test r.p start.1 q ds next i := by
  obtain ⟨inv,closed,test⟩ := derive ok
  obtain ⟨ds,paid,here⟩ := Review.ledgerAt closed closed.begins ran
  exact ⟨_,paid,test _ _ here⟩

theorem gate (ok : accepts r start) (path : Prefix m start q) :
    ∃ ds, r.gate q ds := by
  obtain ⟨_,ran⟩ := recorded ok path
  obtain ⟨_,_,pass,_⟩ := ledger ok ran
  exact ⟨_,pass⟩

theorem outcome (ok : accepts r start) (path : Prefix m start q) {i a}
    (endOf : perform m q.1 (m.next q.2 i) = .inl a) :
    (∃ vs, a = .returned vs) ∨ (∃ site why, a = .trapped site why) := by
  obtain ⟨_,ran⟩ := recorded ok path
  obtain ⟨_,_,_,checked⟩ := ledger ok ran
  obtain ⟨_,test⟩ := checked i
  rw [Review.test,endOf] at test
  cases a <;> first
    | exact .inl ⟨_,rfl⟩
    | exact .inr ⟨_,_,rfl⟩
    | contradiction

end Practical.CheckedFn.Kernel
