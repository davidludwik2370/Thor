import HStage
import ThorShipStore

namespace Practical.Hardening.Cache
open ThorShipReads ThorShipStore
open Practical.Hardening.Stage
open Practical.Hardening.Dispatch
open Practical.Calls.Targets (Expr Env Eval)
set_option autoImplicit false

-- A nested dependency must contribute its actual reads, including a
-- negative answer or a read whose name depends on the outer computation.
theorem concatenate {α β : Type} {w : World} {first : ThorShipReads.Task α}
    {next : α → ThorShipReads.Task β} {x y left right}
    (a : capture w first = some (x,left)) (b : capture w (next x) = some (y,right)) :
    capture w (ThorShipReads.bind first next) = some (y,left ++ right) := by
  induction first generalizing left with
  | fail => contradiction
  | done => cases a; exact b
  | ask q k ih =>
    simp [capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at a
    obtain ⟨v,hv,_,rs,hk,rfl,rfl⟩ := a
    simp [ThorShipReads.bind,capture,hv,ih v hk]

theorem invalidate {α : Type} {s : Store α} {i k x left right w q v}
    (seen : s.lookup i = some (k,x,left ++ right))
    (dep : (q,v) ∈ left ∨ (q,v) ∈ right) (change : w q ≠ some v) :
    probe s i k w = none :=
  mismatch seen k w (.inr (invalid (List.mem_append.mpr dep) change))

-- A batch can start warm, be interrupted, evict packets and relocate
-- arbitrary cache slots. Only independently produced complete packets
-- can inhabit the initial store.
def resume {α : Type} (f : Program α) (initial : Store α) (events : List Event)
    (i : Nat) (k : Key) (w : World) :=
  (probe (events.foldl (step f) initial) i k w).orElse fun _ => run w (f k)

theorem arbitraryHistory {α : Type} {f : Program α} {initial : Store α}
    (ok : Sound f initial) (events i k w) :
    resume f initial events i k w = run w (f k) := by
  unfold resume
  cases h : probe (events.foldl (step f) initial) i k w with
  | none => rfl
  | some x => exact (hit (history f events ok) h).symm

-- The world supplies the graph first. The graph determines which second
-- task is needed. The keyed task must include all ordinary compilation
-- options and the full identity of the active installation.
structure Graph where
  nodes : List Nat
  deps : Nat → List Nat
  roots : List Nat

structure Site where
  env : Env Nat
  target : Expr Nat
  shape : List Bool
  records : Nat → Option (List Exit)

def siteOK (c : Site) := verifyCall c.env c.target c.shape c.records

structure Inputs where
  graph : Key → ThorShipReads.Task Graph
  sites : Key → Graph → ThorShipReads.Task (Nat → Site)

-- An all-sites pass cannot succeed by omitting a root or a dependency,
-- including an edge outside the current helper closure.
def entire (g : Graph) (ok : Nat → Bool) :=
  g.roots.all (· ∈ g.nodes) && closed g.deps g.nodes && g.nodes.all ok

theorem entireSound {g : Graph} {ok : Nat → Bool} (pass : entire g ok) :
    ∀ a, a ∈ g.nodes ∨ Reach g.deps g.roots a → ok a := by
  simp only [entire,closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  intro a active
  apply pass.2 a
  rcases active with member | reach
  · exact member
  induction reach with
  | root h => exact pass.1.1 _ h
  | use _ edge ih => exact pass.1.2 _ ih _ edge

theorem entireExact (g : Graph) (ok : Nat → Bool)
    (known : ∀ i ∈ g.nodes, g.deps i ⊆ g.nodes) (start : g.roots ⊆ g.nodes) :
    entire g ok ↔ ∀ a ∈ g.nodes, ok a := by
  simp only [entire,closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨⟨fun _ m => start m,fun i m _ e => known i m e⟩,h⟩⟩

def decidePlan (g : Graph) (sites : Nat → Site) :=
  let ok := fun k => siteOK (sites k)
  (helper g.nodes g.deps g.roots ok, entire g ok)

def program (p : Inputs) : Program (Bool × Bool) := fun k =>
  ThorShipReads.bind (p.graph k) fun g =>
    ThorShipReads.bind (p.sites k g) fun sites => .done (decidePlan g sites)

theorem replayPlan {p : Inputs} {k w g sites init}
    (sound : Sound (program p) init)
    (graph : run w (p.graph k) = some g)
    (read : run w (p.sites k g) = some sites) (events i) :
    resume (program p) init events i k w = some (decidePlan g sites) := by
  rw [arbitraryHistory sound]
  simp [program,chain,graph,read,run]

theorem onHit {p : Inputs} {k w init events i answer}
    (sound : Sound (program p) init)
    (answerAt : resume (program p) init events i k w = some answer) :
    ∃ g sites, run w (p.graph k) = some g ∧ run w (p.sites k g) = some sites ∧
      (answer.1 → ∀ a, Reach g.deps g.roots a → siteOK (sites a)) ∧
      (answer.2 → ∀ a, a ∈ g.nodes ∨ Reach g.deps g.roots a → siteOK (sites a)) := by
  rw [arbitraryHistory sound] at answerAt
  simp only [program,chain,run,Option.bind_eq_some_iff,Option.some.injEq] at answerAt
  obtain ⟨g,first,sites,second,rfl⟩ := answerAt
  exact ⟨g,sites,first,second,fun ok _ reached => (required ok reached).2,fun ok => entireSound ok⟩

end Practical.Hardening.Cache
