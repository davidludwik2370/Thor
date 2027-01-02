import HExplore

namespace Practical.Hardening.Route
open Practical.Hardening Practical.Hardening.Control Practical.Hardening.Explore
open Practical.Hardening.Execution (Op)
open Practical.Calls.Targets (Expr Eval)
set_option autoImplicit false

structure Routine where
  body : Code
  -- The caller continuation is separate from the callee's control tree.
  caller : List Storage.Action
  send : Summary.Slots

def project (r : Routine) : Option Outcome → Option Returns.Path
  | some (.normal ops pending output) => some ⟨ops,pending,output,r.caller,r.send⟩
  | _ => none

def stoppedOps : Option Outcome → Option (List Op)
  | some (.stopped ops) => some ops
  | _ => none

def usable : Option Outcome → Bool
  | none | some .invalid => false
  | _ => true

def derive (fuel : Nat) (r : Routine) : Option Linked.Paths :=
  let entries := rows fuel (beginAt r.body)
  if entries.all usable then
    some ⟨entries.filterMap (project r),entries.filterMap stoppedOps⟩
  else none

def possible (r : Routine) (o : Outcome) := ∃ env, Finishes env (beginAt r.body) o

-- Both directions matter: a skipped exit and a fabricated obligation are
-- both errors, even when every supplied witness passes its own check.
theorem exact {r fuel paths} (ok : derive fuel r = some paths) :
    (∀ env, ¬ Beyond env fuel (beginAt r.body)) ∧ ¬ possible r .invalid ∧
    (∀ p, p ∈ paths.normal ↔ ∃ o, possible r o ∧ project r (some o) = some p) ∧
    (∀ ops, ops ∈ paths.stopping ↔ possible r (.stopped ops)) := by
  unfold derive at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  have all := List.all_eq_true.mp h
  have closed : none ∉ rows fuel (beginAt r.body) := fun m => Bool.false_ne_true (all none m)
  have complete (o) := completePaths closed o
  refine ⟨fun env b => closed (frontier.mpr ⟨env,b⟩),
    fun bad => Bool.false_ne_true (all _ ((complete _).mpr bad)),?_,?_⟩
  · intro p
    constructor
    · intro mem
      obtain ⟨x,hx,hp⟩ := List.mem_filterMap.mp mem
      cases x with
      | none => contradiction
      | some o => exact ⟨o,(complete o).mp hx,hp⟩
    · rintro ⟨o,run,hp⟩
      exact List.mem_filterMap.mpr ⟨some o,(complete o).mpr run,hp⟩
  · intro ops
    constructor
    · intro mem
      obtain ⟨x,hx,hp⟩ := List.mem_filterMap.mp mem
      cases x with
      | none => contradiction
      | some o =>
        cases o <;> simp only [stoppedOps,Option.some.injEq] at hp
        all_goals first | contradiction | subst ops; exact (complete _).mp hx
    · intro run
      exact List.mem_filterMap.mpr ⟨some (.stopped ops),(complete _).mpr run,rfl⟩

theorem refusal (r : Routine) (fuel : Nat) :
    derive fuel r = none ↔ (∃ env, Beyond env fuel (beginAt r.body)) ∨ possible r .invalid := by
  constructor
  · intro refused
    by_cases cut : none ∈ rows fuel (beginAt r.body)
    · exact .inl (frontier.mp cut)
    right
    apply (completePaths cut _).mp
    unfold derive at refused
    dsimp only at refused
    split at refused
    · contradiction
    rename_i miss
    rw [List.all_eq_true] at miss
    apply Classical.byContradiction
    intro no
    apply miss
    intro row mem
    cases row with
    | none => contradiction
    | some o => cases o <;> first | rfl | contradiction
  · intro reason
    cases h : derive fuel r with
    | none => rfl
    | some paths =>
      obtain ⟨total,valid,_⟩ := exact h
      rcases reason with ⟨e,b⟩|b
      · exact False.elim (total e b)
      · contradiction

structure Call where
  entry : Storage.State
  env : Practical.Calls.Targets.Env Nat
  target : Expr Nat
  shape : List Bool
  targets : Nat → Option Routine

def lower (c : Call) (fuel : Nat) : Linked.Call :=
  ⟨c.entry,c.env,c.target,c.shape,fun k => (c.targets k).bind (derive fuel)⟩

def Checked (s : Storage.State) (r : Routine) (shape : List Bool) : Outcome → Prop
  | .normal ops pending out => Returns.Sound s ⟨ops,pending,out,r.caller,r.send⟩ shape
  | .stopped ops => Execution.Safe s.next s ops ∧ Execution.protects s.next s (Execution.run s ops)
  | .invalid => False

theorem coverage {c : Call} {fuel : Nat} (pass : Linked.Verified (lower c fuel)) :
    (∃ k, Eval c.env c.target (some k)) ∧ ¬ Eval c.env c.target none ∧
    ∀ k, Eval c.env c.target (some k) →
      ∃ r, c.targets k = some r ∧ (∀ env, ¬ Beyond env fuel (beginAt r.body)) ∧
        ∀ env o, Finishes env (beginAt r.body) o → Checked c.entry r c.shape o := by
  refine ⟨pass.1,pass.2.1,?_⟩
  intro k ev
  obtain ⟨paths,found,_,normal,stops⟩ := pass.2.2 k ev
  simp only [lower,Option.bind_eq_some_iff] at found
  obtain ⟨r,bound,ok⟩ := found
  obtain ⟨total,valid,all,halt⟩ := exact ok
  refine ⟨r,bound,total,?_⟩
  intro env o run
  cases o with
  | invalid => exact valid ⟨env,run⟩
  | stopped ops => exact stops ops ((halt ops).mpr ⟨env,run⟩)
  | normal ops late out =>
    exact normal ⟨ops,late,out,r.caller,r.send⟩
      ((all _).mpr ⟨.normal ops late out,⟨env,run⟩,rfl⟩)

theorem accepted {c : Call} {fuel : Nat} (valid : Storage.Valid c.entry)
    (pass : Cache.siteOK (Linked.site (lower c fuel))) {k : Nat}
    (ev : Eval c.env c.target (some k)) :
    ∃ r, c.targets k = some r ∧ (∀ env, ¬ Beyond env fuel (beginAt r.body)) ∧
      ∀ env o, Finishes env (beginAt r.body) o → Checked c.entry r c.shape o :=
  (coverage (c := c) (Linked.selectedPaths valid pass)).2.2 k ev

-- Even on a hit, retrieve code from the current request and require the
-- full set of its paths for each selected target.
structure Request where
  graph : ThorShipStore.Key → ThorShipReads.Task Cache.Graph
  calls : ThorShipStore.Key → Cache.Graph → ThorShipReads.Task (Nat → Call)

def link (q : Request) (fuel : Nat) : Linked.Request where
  graph := q.graph
  calls k g := ThorShipReads.bind (q.calls k g) fun cs => .done (fun a => lower (cs a) fuel)

theorem replay {q : Request} {fuel init events slot key w reply}
    (initial : ThorShipStore.Sound (Cache.program (Linked.lower (link q fuel))) init)
    (done : Cache.resume (Cache.program (Linked.lower (link q fuel))) init events slot key w = some reply) :
    ∃ g cs, ThorShipReads.run w (q.graph key) = some g ∧
      ThorShipReads.run w (q.calls key g) = some cs ∧
      ∀ a, (reply.1 ∧ Stage.Reach g.deps g.roots a) ∨
        (reply.2 ∧ (a ∈ g.nodes ∨ Stage.Reach g.deps g.roots a)) →
        Storage.Valid (cs a).entry →
        ∀ k, Eval (cs a).env (cs a).target (some k) →
          ∃ r, (cs a).targets k = some r ∧ (∀ env, ¬ Beyond env fuel (beginAt r.body)) ∧
            ∀ env o, Finishes env (beginAt r.body) o → Checked (cs a).entry r (cs a).shape o := by
  obtain ⟨g,sites,graph,read,verified⟩ := Linked.replay initial done
  simp only [link,ThorShipReads.chain,ThorShipReads.run,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨cs,found,rfl⟩ := read
  refine ⟨g,cs,graph,found,?_⟩
  intro a active valid
  exact (coverage (c := cs a) (fuel := fuel) (verified a active valid)).2.2

end Practical.Hardening.Route
