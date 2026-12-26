import P3GeneralMixedSourceArguments
import P3GeneralMixedGuardReturn

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- A result-controlled transfer is attached to this call's one
-- Boolean. A guard cannot name a different result or an earlier call.
theorem guardedDestination {spec args results p key printSite k q}
    (dest : destination spec args results p key printSite = some (some (.flag k q))) :
    ∃ r, results = [r] ∧ key = some k ∧ printSite = none ∧ p = q ∧
      Replay.tag r.type = some 1 ∧ spec.returns = [] ∧
      ∀ c ∈ spec.demands.filterMap (·.clause.test), ∃ v, r.binder = some v ∧ v.1 = c.name := by
  unfold destination at dest
  simp only at dest
  split at dest <;> try contradiction
  · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp dest
    cases ret
  · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp dest
    cases ret
  · rename_i key r
    split at dest
    · rename_i isFlag
      obtain ⟨_,pass,ret⟩ := Option.bind_eq_some_iff.mp dest
      cases ret
      have passed : spec.returns.isEmpty && (spec.demands.filterMap (·.clause.test)).all (fun c => r.binder.any fun v => v.1 == c.name) := by simpa [guard,failure] using pass
      simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at passed
      obtain ⟨clear,all⟩ := passed
      exact ⟨r,rfl,rfl,rfl,rfl,by simpa using isFlag,clear,fun c hc => by simpa [Option.any_eq_true] using all c hc⟩
    · obtain ⟨_,_,dest⟩ := Option.bind_eq_some_iff.mp dest
      obtain ⟨v,hit,ret⟩ := Option.bind_eq_some_iff.mp dest
      cases ret
      unfold attachment at hit
      split at hit <;> try cases hit
      split at hit <;> try cases hit
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      cases hit

theorem guardedCall {lib scope terms output key call k p}
    (parsed : invokeAt lib scope terms output key = some call)
    (pending : call.bound = some (.flag k p)) :
    ∃ name group u spec r, terms = [name,group] ∧ lib.declarations.lookup name.text = some u ∧
      u.sig.head.key = call.target ∧ u.summary = some spec ∧
      Aligned scope u spec group call ∧ u.sig.head.outputs = [r] ∧
      key = some k ∧ output = none ∧ call.site = p ∧
      Replay.tag r.type = some 1 ∧ spec.returns = [] ∧
      ∀ c ∈ spec.demands.filterMap (·.clause.test), ∃ v, r.binder = some v ∧ v.1 = c.name := by
  obtain ⟨name,group,u,spec,ts,pick,target,contract,aligned,dest⟩ := selectedArguments parsed
  rw [pending] at dest
  obtain ⟨r,rest⟩ := guardedDestination dest
  exact ⟨name,group,u,spec,r,ts,pick,target,contract,aligned,rest⟩

theorem ownerOnResult {x : Actual} {flag : Agreement.Outcome}
    (name : ∀ t, x.contract.clause.test = some t → flag.name = t.name) :
    changesOwner (some flag.value) x = true ↔
      x.linear = true ∧ Agreement.matchesGuard (some flag) x.contract.clause.test := by
  cases eq : x.contract.clause.test with
  | none => simp [changesOwner,eq,Agreement.matchesGuard]
  | some t => simp [changesOwner,eq,Agreement.matchesGuard,name t eq]

end Production.Standard.General.History.SourcePlace.Calls.Mixed
