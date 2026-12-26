import P3GeneralMixedSourceArguments

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {s : Pending} {us : List Caller.Use} {u : Caller.Use} {rs : List (List Site)}
  {roots : List Site} {parent : Site}

theorem eachUse (found : us.mapM (rootOf s.env s.extra) = .ok rs) (mem : u ∈ us) :
    ∃ xs ∈ rs, rootOf s.env s.extra u = .ok xs := by
  induction us generalizing rs with
  | nil => cases mem
  | cons v vs ih =>
    rw [List.mapM_cons] at found
    cases head : rootOf s.env s.extra v with
    | error => rw [head] at found; cases found
    | ok xs =>
      rw [head] at found
      cases tail : vs.mapM (rootOf s.env s.extra) with
      | error => rw [tail] at found; cases found
      | ok ys =>
        rw [tail] at found
        cases found
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨xs,List.mem_cons_self,head⟩
        obtain ⟨zs,inTail,via⟩ := ih tail later
        exact ⟨zs,List.mem_cons_of_mem _ inTail,via⟩

-- Multiple occurrences of the same parent require only one check.
-- Removing duplicates cannot remove the unselected source of a view.
theorem retainsParents (computed : sources s us = .ok roots) (mem : u ∈ us) :
    ∃ xs, rootOf s.env s.extra u = .ok xs ∧ ∀ k ∈ xs, k ∈ roots := by
  unfold sources at computed
  cases hit : us.mapM (rootOf s.env s.extra) with
  | error => rw [hit] at computed; cases computed
  | ok ys =>
    rw [hit] at computed
    cases computed
    obtain ⟨xs,belongs,eq⟩ := eachUse (s := s) hit mem
    exact ⟨xs,eq,fun k hk => List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨xs,belongs,hk⟩)⟩

-- Reject a later read if even one alternative has ceased to be
-- live. This applies to an alias of an alias after flattening.
theorem needsParents {env : Caller.Frame} {extra : Additional}
    (aliasAt : env.fetch u = .ok (.aliasRow parent))
    (via : rootOf env extra u = .ok roots) :
    roots = parent :: (extra.lookup u.key).getD [] ∧
    ∀ k ∈ roots, liveRoot env u.site k = .ok () := by
  unfold rootOf at via
  rw [aliasAt] at via
  let parents := parent :: (extra.lookup u.key).getD []
  change (do let _ ← Contracts.require (parents.all fun k => (liveRoot env u.site k).isOk)
             pure parents : Contracts.Check (List Site)) = _ at via
  unfold Contracts.require at via
  split at via
  · rename_i valid
    change (Except.ok parents : Contracts.Check (List Site)) = Except.ok roots at via
    injection via with eq
    rw [← eq]
    refine ⟨rfl,?_⟩
    intro k mem
    have good := List.all_eq_true.mp valid k mem
    cases status : liveRoot env u.site k with
    | ok v => rfl
    | error => rw [status] at good; contradiction
  · cases via

end Production.Standard.General.History.SourcePlace.Calls.Mixed
