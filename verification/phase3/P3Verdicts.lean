import P3Native
import P3Authority
import VetVerdict

/- Meaning of an ordinary project memory verdict. A trace is a prefix of
   source execution from startup, before any proof budget is applied.
   In particular a fault before an infinite suffix is still reachable.
   Source positions on the path are chronological, not a set. -/
namespace Production.Vetting
open PartC
set_option autoImplicit false

inductive Access where
  | read (w : Window) (offset bytes : Nat)
  | write (w : Window) (offset bytes : Nat)
  | release (w : Window)
  | relocate (w : Window)
  | transfer (w : Window)
  | indirect (present : Option Site)
  | unsupported

-- Accesses are attempted machine operations. A checked index trap
-- happens before the attempted read, so it is not a failed access.
def legal (h : Heap) : Access → Prop
  | .read w i n => ∃ result, readable h w i n = some result
  | .write w i n => w.mutable ∧ ∃ result, readable h w i n = some result
  | .release w | .relocate w | .transfer w => Authority.CanEnd h w
  | .indirect p => p.isSome
  | .unsupported => False

def known : Access → Prop
  | .unsupported => False
  | _ => True

-- A program supplies the concrete state space, entry states (including
-- startup and permitted external inputs), sites and attempted operations.
-- A path may advance through a successful operation only. The relation is
-- independent of the compiler search tree, its counters and its verdict.
structure Source where
  State : Type
  initial : State → Prop
  heap : State → Heap
  step : State → Option Site → Option Access → State → Prop

inductive Reach (s : Source) : s.State → List Site → Prop
  | start {q} : s.initial q → Reach s q []
  | next {q r trace site op} : Reach s q trace → s.step q site op r →
      (∀ a, op = some a → legal (s.heap q) a) → Reach s r (trace ++ site.toList)

def Safe (s : Source) : Prop :=
  (∃ q, s.initial q) ∧ ∀ q trace, Reach s q trace → ∀ site a r,
    s.step q site (some a) r → legal (s.heap q) a

def Failure (s : Source) (trace : List Site) : Prop :=
  ∃ q history site a r prior, Reach s q history ∧
    s.step q (some site) (some a) r ∧ known a ∧ ¬legal (s.heap q) a ∧
    trace = prior ++ [site] ∧ prior.Sublist history

theorem incompatible {s trace} (safe : Safe s) (failure : Failure s trace) : False := by
  obtain ⟨q,history,site,a,r,_,reachable,next,_,bad,_⟩ := failure
  exact bad (safe.2 q history reachable _ a r next)

theorem stops {s q trace site r} (path : Reach s q trace)
    (gap : s.step q site (some .unsupported) r) : ¬ Safe s :=
  fun proof => proof.2 q trace path site _ r gap

theorem noEmpty {s} : ¬Failure s [] := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩
  simp at eq

-- The primary memory verdict says nothing about the leak counts.
-- Neither leak category can excuse a bad access or turn a gap into a proof.
def Sound (s : Source) (report : Native.Report) (status : Int) : Prop :=
  match report.verdict with
  | .safe => status = 0 ∧ report.trace = [] ∧ report.gaps = 0 ∧ Safe s
  | .unsafeCode => status = 3 ∧ Failure s report.trace
  | .undetermined => status = 0 ∧ report.trace = [] ∧ report.gaps > 0

theorem leakIndependent (s r n definite possible) :
    Sound s {r with leaks := definite, possibleLeaks := possible} n ↔ Sound s r n := Iff.rfl

-- Bind search evidence to the project before using the existing decision
-- theorem. 'complete' and a fallback entry proof independently need soundness.
structure Evidence (s : Source) (r : Native.Report) where
  startup : Bool
  search : VetVerdict.Search
  fallback : Bool
  closed : startup → VetVerdict.Complete search → Safe s
  alternative : startup → fallback → Safe s
  witnessed : startup → VetVerdict.Reachable search → Failure s r.trace

def label : VetVerdict.Verdict → Native.Verdict
  | .proved => .safe
  | .violation => .unsafeCode
  | .openGoal => .undetermined

def matchesReport {s r} (e : Evidence s r) :=
  r.verdict = label (VetVerdict.decideProject e.startup e.search.witness e.search.closed e.fallback)

theorem proves {s r} {e : Evidence s r} (agree : matchesReport e)
    (ok : r.verdict = .safe) : Safe s := by
  have conclusion := agree.symm.trans ok
  have proved : VetVerdict.decideProject e.startup e.search.witness e.search.closed e.fallback =
      .proved := by
    cases h : VetVerdict.decideProject e.startup e.search.witness e.search.closed e.fallback <;>
      rw [h] at conclusion <;> first | rfl | contradiction
  obtain ⟨ready,_,full|other⟩ := (VetVerdict.safe_exact _ _ _).mp proved
  · exact e.closed ready full
  · exact e.alternative ready other

theorem refutes {s r} {e : Evidence s r} (agree : matchesReport e)
    (bad : r.verdict = .unsafeCode) : Failure s r.trace := by
  have conclusion := agree.symm.trans bad
  have found : VetVerdict.decideProject e.startup e.search.witness e.search.closed e.fallback =
      .violation := by
    cases h : VetVerdict.decideProject e.startup e.search.witness e.search.closed e.fallback <;>
      rw [h] at conclusion <;> first | rfl | contradiction
  obtain ⟨ready,witness⟩ := (VetVerdict.unsafe_exact _ _ _).mp found
  exact e.witnessed ready witness

theorem exhausted {s r} {e : Evidence s r} (agree : matchesReport e)
    (gap : ¬VetVerdict.Complete e.search) (missing : ¬VetVerdict.Reachable e.search)
    (noFallback : e.fallback = false) : r.verdict = .undetermined := by
  rw [agree,noFallback,VetVerdict.exhausted e.startup e.search gap missing]; rfl


-- Equivalent local proof obligations for unbounded control flow. An
-- invariant can overapproximate the reachable states. It must cover
-- every valid startup, every possible operation and every successor.
-- No exploration budget occurs in the induction principle.
structure Invariant (s : Source) (inv : s.State → Prop) : Prop where
  inhabited : ∃ q, s.initial q
  start : ∀ q, s.initial q → inv q
  advance : ∀ q, inv q → ∀ site op r, s.step q site op r →
    (∀ a, op = some a → legal (s.heap q) a) ∧ inv r

theorem byInvariant {s inv} (proof : Invariant s inv) : Safe s := by
  have holds : ∀ q hist, Reach s q hist → inv q := by
    intro q hist h
    induction h with
    | start yes => exact proof.start _ yes
    | next _ step _ ih => exact (proof.advance _ ih _ _ _ step).2
  exact ⟨proof.inhabited,fun q hist path _ a _ step =>
    (proof.advance _ (holds q hist path) _ _ _ step).1 a rfl⟩

theorem invariantIff (s : Source) : Safe s ↔ ∃ inv, Invariant s inv := by
  refine ⟨fun safe => ⟨fun q => ∃ hist, Reach s q hist, safe.1,
    fun _ h => ⟨[],.start h⟩,?_⟩,fun ⟨_,proof⟩ => byInvariant proof⟩
  rintro q ⟨hist,path⟩ site op r step
  have allowed : ∀ a, op = some a → legal (s.heap q) a := by
    rintro a rfl
    exact safe.2 q hist path _ a r step
  exact ⟨allowed,_,.next path step allowed⟩

-- A diagnostic may omit internal sites, but each displayed event
-- must be justified by this same prefix in the displayed order.
inductive Shown (s : Source) : s.State → List Site → Prop
  | start {q} : s.initial q → Shown s q []
  | skip {q r trace site op} : Shown s q trace → s.step q site op r →
      (∀ a, op = some a → legal (s.heap q) a) → Shown s r trace
  | showSite {q r trace site op} : Shown s q trace → s.step q (some site) op r →
      (∀ a, op = some a → legal (s.heap q) a) → Shown s r (trace ++ [site])

theorem Shown.history {s q trace} (shown : Shown s q trace) :
    ∃ hist, Reach s q hist ∧ trace.Sublist hist := by
  induction shown with
  | start h => exact ⟨_,.start h,.refl _⟩
  | skip _ step ok ih =>
    obtain ⟨_,reachable,sub⟩ := ih
    exact ⟨_,.next reachable step ok,sub.trans (List.sublist_append_left ..)⟩
  | showSite _ step ok ih =>
    obtain ⟨_,reachable,sub⟩ := ih
    exact ⟨_,.next reachable step ok,sub.append_right _⟩

theorem shownFailure {s q trace site op r} (shown : Shown s q trace)
    (step : s.step q (some site) (some op) r) (yes : known op)
    (bad : ¬legal (s.heap q) op) : Failure s (trace ++ [site]) := by
  obtain ⟨_,path,sub⟩ := shown.history
  exact ⟨_,_,_,_,_,_,path,step,yes,bad,rfl,sub⟩

-- Emission checks the process status and the shape of the report. The
-- decision proof supplies the independent semantic part of Sound.
def Emitted (r : Native.Report) (n : Int) :=
  match r.verdict with
  | .safe => n = 0 ∧ r.trace = [] ∧ r.gaps = 0
  | .unsafeCode => n = 3
  | .undetermined => n = 0 ∧ r.trace = [] ∧ r.gaps > 0

theorem justified {s r n} {e : Evidence s r} (agreement : matchesReport e)
    (emitted : Emitted r n) : Sound s r n := by
  unfold Sound
  unfold Emitted at emitted
  cases v : r.verdict <;> rw [v] at emitted
  · exact ⟨emitted.1,emitted.2.1,emitted.2.2,proves agreement v⟩
  · exact ⟨emitted,refutes agreement v⟩
  · exact emitted

end Production.Vetting
