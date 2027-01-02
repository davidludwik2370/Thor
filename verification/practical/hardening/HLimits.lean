import HRoute
import VetVerdict

namespace Practical.Hardening.Limits
open Practical.Hardening.Control Practical.Hardening.Explore VetVerdict
set_option autoImplicit false

-- The right task is queued while the left task is running. A fixed
-- predicate, or a repeated input with a known truth value, costs no split.
inductive Tree where
  | leaf (value : Option Outcome)
  | fork (yes no : Tree)

def Tree.rows : Tree → List (Option Outcome)
  | .leaf v => [v]
  | .fork l r => l.rows ++ r.rows

def branch (f : State → Facts → Tree) (ts : List (State × Facts)) : Tree :=
  match ts with
  | [(a,x)] => f a x
  | [(a,x),(b,y)] => .fork (f a x) (f b y)
  | _ => .leaf none

def plan : Nat → State → Facts → Tree
  | fuel,s,fs =>
    match turn s with
    | .done o => .leaf (some o)
    | edge =>
      match fuel with
      | 0 => .leaf none
      | n+1 => branch (plan n) (children fs edge)

theorem schedule (n s fs) :
    (plan n s fs).rows = (survey n s fs).map Prod.fst := by
  induction n generalizing s fs with
  | zero =>
    rw [plan,survey]
    cases turn s <;> rfl
  | succ n ih =>
    rw [plan,survey]
    cases turn s with
    | done => rfl
    | go => simp [children,branch,ih]
    | fork g l r =>
      cases g with
      | dynamic => simp [children,branch,Tree.rows,ih]
      | fixed b => cases b <;> simp [children,branch,ih]
      | input i b =>
        cases e : fs i with
        | none => simp [children,e,branch,Tree.rows,ih]
        | some v => cases v <;> cases b <;> simp [children,e,branch,ih]

inductive Finding where
  | clear
  | unknown
  | candidate (feasible : Bool)

def classify (inspect : Outcome → Finding) : Option Outcome → Search
  | none => .gap
  | some o => match inspect o with
    | .clear => .finished
    | .unknown => .gap
    | .candidate b => .candidate b

def cost : Tree → Nat
  | .leaf _ => 1
  | .fork l r => 1 + cost l + cost r

-- A fork spends one attempt. An unvisited sibling is an explicit gap,
-- including when we finish the last visited leaf exactly at the limit.
def visit (inspect : Outcome → Finding) : Nat → Tree → Search
  | 0, _ => .gap
  | _+1, .leaf v => classify inspect v
  | n+1, .fork l r => .split (visit inspect n l) (visit inspect (n - cost l) r)
termination_by structural _ t => t

def Clear (inspect : Outcome → Finding) (t : Tree) :=
  none ∉ t.rows ∧ ∀ o, some o ∈ t.rows → inspect o = .clear

theorem full (inspect n t) :
    (visit inspect n t).closed = true ↔ cost t ≤ n ∧ Clear inspect t := by
  induction t generalizing n with
  | leaf v =>
    cases n with
    | zero => simp [visit,Search.closed,cost]
    | succ n =>
      cases v with
      | none => simp [visit,classify,Search.closed,Clear,Tree.rows]
      | some o =>
        cases h : inspect o <;> simp [visit,classify,Search.closed,cost,Clear,Tree.rows,h]
  | fork l r hl hr =>
    cases n with
    | zero => simp [visit,Search.closed,cost]
    | succ n =>
      rw [visit,Search.closed,Bool.and_eq_true,hl,hr]
      have sum : cost (.fork l r) ≤ n+1 ↔ cost l ≤ n ∧ cost r ≤ n-cost l := by
        simp only [cost]; omega
      have both : Clear inspect (.fork l r) ↔ Clear inspect l ∧ Clear inspect r := by
        simp only [Clear,Tree.rows,List.mem_append]
        grind
      rw [sum,both]
      exact and_and_and_comm

theorem seen {inspect n t} (hit : (visit inspect n t).witness) :
    ∃ o, some o ∈ t.rows ∧ inspect o = .candidate true := by
  induction t generalizing n with
  | leaf v =>
    cases n with
    | zero => simp [visit,Search.witness] at hit
    | succ n =>
      cases v with
      | none => simp [visit,classify,Search.witness] at hit
      | some o =>
        refine ⟨o,by simp [Tree.rows],?_⟩
        rw [visit,classify] at hit
        cases e : inspect o <;> simp_all [Search.witness]
  | fork l r hl hr =>
    cases n with
    | zero => simp [visit,Search.witness] at hit
    | succ n =>
      rw [visit,Search.witness,Bool.or_eq_true] at hit
      rcases hit with a|b
      · obtain ⟨o,mem,h⟩ := hl a
        exact ⟨o,List.mem_append_left _ mem,h⟩
      · obtain ⟨o,mem,h⟩ := hr b
        exact ⟨o,List.mem_append_right _ mem,h⟩

-- Linearize the work queue independently of the budget. Forks consume a
-- slot even though they cannot themselves witness a violation.
def visits (inspect : Outcome → Finding) : Tree → List Bool
  | .leaf v => [(classify inspect v).witness]
  | .fork l r => false :: (visits inspect l ++ visits inspect r)

theorem lengthCost (inspect t) : (visits inspect t).length = cost t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [visits,List.length_cons,List.length_append,hl,hr,cost]
    omega

theorem firstWitness (inspect fuel t) :
    (visit inspect fuel t).witness = true ↔ true ∈ (visits inspect t).take fuel := by
  induction t generalizing fuel with
  | leaf v => cases fuel <;> simp [visit,visits,Search.witness]
  | fork l r hl hr =>
    cases fuel with
    | zero => simp [visit,visits,Search.witness]
    | succ n =>
      rw [visit,Search.witness,Bool.or_eq_true,hl,hr,visits,List.take_succ_cons,
        List.mem_cons,List.take_append,List.mem_append,lengthCost]
      simp

-- Recover the source outcomes even when another branch was cut.
theorem witness {inspect fuel budget s}
    (hit : (visit inspect budget (plan fuel s (fun _ => none))).witness) :
    ∃ env o, Finishes env s o ∧ inspect o = .candidate true := by
  obtain ⟨o,mem,h⟩ := seen hit
  rw [schedule] at mem
  obtain ⟨env,run⟩ := represented.mp (show some o ∈ Explore.rows fuel s from mem)
  exact ⟨env,o,withinDone run,h⟩

def Covers (fuel : Nat) (s : State) (inspect : Outcome → Finding) :=
  (∀ env, ¬ Beyond env fuel s) ∧
  ∀ env o, Finishes env s o → inspect o = .clear

theorem exactCover (fuel s inspect) :
    Clear inspect (plan fuel s (fun _ => none)) ↔ Covers fuel s inspect := by
  unfold Clear
  rw [schedule]
  change (none ∉ Explore.rows fuel s ∧ ∀ o, some o ∈ Explore.rows fuel s → _) ↔ _
  constructor
  · rintro ⟨closed,every⟩
    exact ⟨fun env cut => closed (frontier.mpr ⟨env,cut⟩),
      fun env o done => every o ((completePaths closed o).mpr ⟨env,done⟩)⟩
  · rintro ⟨finite,every⟩
    have h : none ∉ Explore.rows fuel s := fun mem =>
      (frontier.mp mem).elim fun env cut => finite env cut
    refine ⟨h,fun o mem => ?_⟩
    obtain ⟨env,done⟩ := (completePaths h o).mp mem
    exact every env o done

-- A bounded fallback has its own classification and work allowance.
-- Both start at the same root. Neither can inherit a successful suffix.
structure Attempt where
  depth : Nat
  budget : Nat
  inspect : Outcome → Finding

def run (a : Attempt) (s : State) :=
  visit a.inspect a.budget (plan a.depth s (fun _ => none))

def Whole (a : Attempt) (s : State) :=
  cost (plan a.depth s (fun _ => none)) ≤ a.budget ∧ Covers a.depth s a.inspect

theorem complete (a s) : (run a s).closed = true ↔ Whole a s := by
  rw [run,full,exactCover]
  rfl

def decide (start : Bool) (s : State) (a b : Attempt) :=
  decideProject start (run a s).witness (run a s).closed (run b s).closed

theorem safe (start s a b) :
    decide start s a b = .proved ↔ start = true ∧ (run a s).witness = false ∧
      (Whole a s ∨ Whole b s) := by
  rw [decide, safe_exact, ← witnessed, ← exhaustive, complete, complete]
  simp

theorem noStitch {s a b} (left : ¬ Whole a s) (right : ¬ Whole b s) (start) :
    decide start s a b ≠ .proved := fun ok => ((safe ..).mp ok).2.2.elim left right

theorem witnessWindow (start s a b) :
    decide start s a b = .violation ↔ start = true ∧
      true ∈ (visits a.inspect (plan a.depth s (fun _ => none))).take a.budget := by
  rw [decide,unsafe_exact,← witnessed,run,firstWitness]

theorem violation {start s a b} (hit : decide start s a b = .violation) :
    start = true ∧ ∃ env o, Finishes env s o ∧ a.inspect o = .candidate true := by
  rw [decide, unsafe_exact, ← witnessed] at hit
  exact ⟨hit.1,witness hit.2⟩

theorem cutoff {s a b}
    (cut : cost (plan a.depth s (fun _ => none)) > a.budget)
    (noHit : (run a s).witness = false) (missing : ¬ Whole b s) :
    decide true s a b = .openGoal := by
  have h : ¬ Whole a s := fun done => Nat.not_le.mpr cut done.1
  have first := Bool.eq_false_iff.mpr (mt (complete a s).mp h)
  have second := Bool.eq_false_iff.mpr (mt (complete b s).mp missing)
  simp [decide,noHit,first,second,decideProject]

-- Only an exhaustive search may use a local jump as evidence. Each
-- recorded bit says whether control left the block before the next site.
def bypass (paths single pending : Bool) (visits : List Bool) : Bool :=
  paths && single && pending && (visits.foldl observe none == some true)

theorem bypassExact (paths single pending visits) :
    bypass paths single pending visits = true ↔
      paths = true ∧ single = true ∧ pending = true ∧ visits ≠ [] ∧
      ∀ b ∈ visits, b = true := by
  simp [bypass,observation_exact,and_assoc]

theorem continued {paths single pending visits} (reaches : false ∈ visits) :
    bypass paths single pending visits = false := by
  exact Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true
    (((bypassExact ..).mp ok).2.2.2.2 false reaches)

-- Apply the scheduler to the existing model of reads, cleanup and returns.
-- A method can decline any outcome. A failed check is inconclusive here,
-- since failure of a sufficient condition does not prove a violation.
def checked (s : Storage.State) (r : Route.Routine) (shape : List Bool) : Outcome → Bool
  | .normal ops late out =>
    let p : Returns.Path := ⟨ops,late,out,r.caller,r.send⟩
    Returns.inspect s p && Dispatch.acceptable shape (Returns.record s p)
  | .stopped ops => Execution.scan s.next s ops
  | .invalid => false

theorem validity {s r shape o} (ok : Storage.Valid s)
    (pass : checked s r shape o) : Route.Checked s r shape o := by
  cases o with
  | invalid => contradiction
  | stopped ops =>
    change Execution.scan s.next s ops = true at pass
    exact ⟨Execution.safePrefix pass,Execution.frame (Nat.le_refl _) ok pass⟩
  | normal ops late out =>
    obtain ⟨pre,accept⟩ := Bool.and_eq_true_iff.mp pass
    exact Returns.sound ok pre accept

structure Method where
  depth : Nat
  budget : Nat
  supports : Outcome → Bool

def attempt (s : Storage.State) (r : Route.Routine) (shape : List Bool) (m : Method) : Attempt :=
  ⟨m.depth,m.budget,fun o =>
    if m.supports o && checked s r shape o then .clear else .unknown⟩

theorem ownership {s} {r : Route.Routine} {shape a b start} (ok : Storage.Valid s)
    (pass : decide start (beginAt r.body) (attempt s r shape a) (attempt s r shape b) = .proved) :
    ∀ env o, Finishes env (beginAt r.body) o → Route.Checked s r shape o := by
  intro env o done
  have one (m : Method) (h : Whole (attempt s r shape m) (beginAt r.body)) : Route.Checked s r shape o := by
    have allowed := h.2.2 env o done
    simp [attempt] at allowed
    exact validity ok allowed.2
  exact ((safe ..).mp pass).2.2.elim (one a) (one b)

end Practical.Hardening.Limits
