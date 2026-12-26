import PhaseTwo

/- Canonical pass invariant and rank. There is no required producer
   invariant and no uniform fuel bound. Finiteness is a proof obligation
   for each reachable advancing branch, never an admission condition. -/
namespace Production
open PartC
set_option autoImplicit false
variable {X Y K : Type} (m : Machine X Y K) (a : Attempt)

inductive Reach (x : X) : m.State → Prop where
  | initial : Reach x (m.enter a x)
  | advance {s t} : Reach x s → m.step a s = .next t → Reach x t

inductive Duration : m.State → Nat → Prop where
  | stop {s y} : m.step a s = .halt y → Duration s 0
  | advance {s t n} : m.step a s = .next t → Duration t n → Duration s (n+1)

theorem durationUnique {s n n'} (h : Duration m a s n) (k : Duration m a s n') : n = n' := by
  induction h generalizing n' with
  | stop eq => cases k <;> grind
  | advance eq _ ih =>
    cases k with
    | stop => grind
    | advance step h' =>
      rw [eq] at step
      cases step
      exact congrArg Nat.succ (ih h')

noncomputable def rank (s : m.State) : Nat := by
  classical
  exact if h : ∃ n, Duration m a s n then Classical.choose h else 0

theorem rankExact {s n} (d : Duration m a s n) : rank m a s = n := by
  have h : ∃ n, Duration m a s n := ⟨_,d⟩
  rw [rank,dite_eq_left h]
  exact durationUnique m a (Classical.choose_spec h) d

theorem descendsIff {s t} (h : m.step a s = .next t) :
    rank m a t < rank m a s ↔ ∃ n, Duration m a t n := by
  constructor
  · intro less
    by_cases ok : ∃ n, Duration m a s n
    · obtain ⟨_,d⟩ := ok
      cases d with
      | stop e => rw [h] at e; contradiction
      | advance e r =>
        rw [h] at e
        cases e
        exact ⟨_,r⟩
    · have zero : rank m a s = 0 := by rw [rank,dite_eq_right ok]
      omega
  · rintro ⟨n,d⟩
    rw [rankExact m a d,rankExact m a (.advance h d)]
    omega

noncomputable def proofPlan : Induction m where
  holds a x s := Reach m a x s
  height a _ := rank m a

theorem startAlways (scope : Domain X) (src : Language X) :
    Starts m scope src (proofPlan m) := fun _ _ _ => .initial

-- The two proof families may use different decompositions. Every
-- terminal transition has to discharge the actual ExitOK predicate.
def AdvancesFinish (scope : Domain X) (src : Language X) (kind : K) :=
  ∀ a x s t, demanded scope src a x → Reach m a x s → m.kind s = kind →
    m.step a s = .next t → ∃ n, Duration m a t n

def TerminalSound (scope : Domain X) (src : Language X) (dst : Language Y) (kind : K) :=
  ∀ a x s y, demanded scope src a x → Reach m a x s → m.kind s = kind →
    m.step a s = .halt y → ExitOK src dst a.platform x y

theorem localIff (scope : Domain X) (src : Language X) (dst : Language Y) (kind : K) :
    Local m scope src dst (proofPlan m) kind ↔
    AdvancesFinish m scope src kind ∧ TerminalSound m scope src dst kind := by
  constructor
  · intro h
    constructor
    · intro a x s t wanted reachable tag step
      have result := h a x s wanted reachable tag
      rw [step] at result
      exact (descendsIff m a step).mp result.2
    · intro a x s y wanted reachable tag step
      have result := h a x s wanted reachable tag
      rw [step] at result
      exact result
  · rintro ⟨next,stop⟩ a x s wanted reachable tag
    cases step : m.step a s with
    | next t =>
      exact ⟨Reach.advance reachable step,
        (descendsIff m a step).mpr (next a x s t wanted reachable tag step)⟩
    | halt y => exact stop a x s y wanted reachable tag step

-- A self-loop cannot be justified even though its rank defaults to zero.
theorem loopFails {scope : Domain X} {src : Language X} {dst : Language Y} {x s}
    (wanted : demanded scope src a x) (reachable : Reach m a x s)
    (stutter : m.step a s = .next s) :
    ¬Local m scope src dst (proofPlan m) (m.kind s) := by
  intro h
  have k := h a x s wanted reachable rfl
  rw [stutter] at k
  exact (Nat.lt_irrefl _) k.2

noncomputable def strategy (c : Compiler) (plan : CachePlan) : Strategy c where
  load := proofPlan c.load
  inspect := proofPlan c.inspect
  lower := proofPlan c.lower
  emit := proofPlan c.emit
  send := proofPlan c.send
  cache := plan

end Production
