import HReturn

namespace Practical.Hardening.Linked
open Practical.Hardening Practical.Hardening.Cache Practical.Hardening.Dispatch
open Practical.Hardening.Stage Practical.Hardening.Execution
open Practical.Calls.Targets (Expr Env Eval)
set_option autoImplicit false

-- Each target supplies its own branches. Stopping prefixes have no return
-- obligations but their operations up to the stop must be legal.
structure Paths where
  normal : List Returns.Path
  stopping : List (List Op) := []

def records (s : Storage.State) (targets : Nat → Option Paths) (k : Nat) :=
  (targets k).bind fun ps =>
    if ps.normal.all (Returns.inspect s) && ps.stopping.all (scan s.next s)
    then some (ps.normal.map (Returns.record s)) else none

structure Call where
  entry : Storage.State
  env : Env Nat
  target : Expr Nat
  shape : List Bool
  targets : Nat → Option Paths

def site (c : Call) : Site :=
  ⟨c.env,c.target,c.shape,records c.entry c.targets⟩

def Verified (c : Call) :=
  (∃ k, Eval c.env c.target (some k)) ∧ ¬ Eval c.env c.target none ∧
  ∀ k, Eval c.env c.target (some k) →
    ∃ ps, c.targets k = some ps ∧ ps.normal ≠ [] ∧
      (∀ p ∈ ps.normal, Returns.Sound c.entry p c.shape) ∧
      ∀ ops ∈ ps.stopping, Safe c.entry.next c.entry ops ∧
        protects c.entry.next c.entry (run c.entry ops)

theorem selectedPaths {c : Call} (valid : Storage.Valid c.entry)
    (pass : siteOK (site c)) : Verified c := by
  obtain ⟨existsTarget,noNil,_⟩ := Bridge.chosen pass
  refine ⟨existsTarget,noNil,?_⟩
  intro k ev
  obtain ⟨j,es,same,found,ne,accept⟩ := ((characterise _ _ _ _).mp pass).2 _ ev
  cases same
  change records c.entry c.targets k = some es at found
  simp only [records,Option.bind_eq_some_iff] at found
  obtain ⟨ps,atKey,found⟩ := found
  split at found
  · rename_i checks
    cases found
    simp only [Bool.and_eq_true,List.all_eq_true] at checks
    refine ⟨ps,atKey,by simpa using ne,?_,?_⟩
    · intro p mem
      exact Returns.sound valid (checks.1 p mem) (accept _ (List.mem_map_of_mem mem))
    · intro ops mem
      have h := checks.2 ops mem
      exact ⟨safePrefix h,frame (Nat.le_refl _) valid h⟩
  · contradiction

structure Request where
  graph : ThorShipStore.Key → ThorShipReads.Task Graph
  calls : ThorShipStore.Key → Graph → ThorShipReads.Task (Nat → Call)

def lower (q : Request) : Inputs where
  graph := q.graph
  sites k g := ThorShipReads.bind (q.calls k g) fun cs => .done (site ∘ cs)

-- The cached decision is tied to the path inputs obtained in the current
-- world, for either the helper closure or a successful whole-plan pass.
theorem replay {q : Request} {init events slot key w reply}
    (initial : ThorShipStore.Sound (program (lower q)) init)
    (done : resume (program (lower q)) init events slot key w = some reply) :
    ∃ g cs, ThorShipReads.run w (q.graph key) = some g ∧
      ThorShipReads.run w (q.calls key g) = some cs ∧
      ∀ a, (reply.1 ∧ Reach g.deps g.roots a) ∨
        (reply.2 ∧ (a ∈ g.nodes ∨ Reach g.deps g.roots a)) →
        Storage.Valid (cs a).entry → Verified (cs a) := by
  obtain ⟨g,sites,graph,read,localOK,entireOK⟩ := onHit initial done
  simp only [lower,ThorShipReads.chain,ThorShipReads.run,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨cs,found,rfl⟩ := read
  refine ⟨g,cs,graph,found,?_⟩
  intro a active valid
  apply selectedPaths valid
  rcases active with ⟨ok,reachable⟩|⟨ok,member⟩
  · exact localOK ok a reachable
  · exact entireOK ok a member

end Practical.Hardening.Linked
