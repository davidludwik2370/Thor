import VtDecision

namespace Practical.Verdicts.Reasons
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Native Decision Configuration

-- Report explanations remain distinct by message and original starting
-- position. A summary renderer can hide the list, never the gap count.
def ordered (rs : List Reason) :=
  rs.all (fun r => !r.1.isEmpty) ∧ (rs.map Replay.reasonKey).Nodup

theorem unique (xs : List String) :
    (xs.eraseDups.map (fun x => Replay.reasonKey (x,none))).Nodup := by
  match xs with
  | [] => simp
  | x::tail =>
    rw [List.eraseDups_cons,List.map_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_map,List.mem_eraseDups,Replay.reasonKey],unique _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem settings (c : Argv.Command) : ordered (reasons c) := by
  unfold ordered reasons messages
  constructor
  · apply List.all_eq_true.mpr
    intro item mem
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp mem
    simp only [List.mem_eraseDups,List.mem_append,List.mem_filterMap] at h
    rcases h with test|⟨flag,_,out⟩
    · split at test
      · obtain rfl := List.mem_singleton.mp test
        simp [testMessage]
      · contradiction
    · unfold objection at out
      split at out
      · contradiction
      · cases out; simp
  · rw [List.map_map]
    exact unique _

theorem eligibleEmpty {c} (yes : eligible c) : reasons c = [] := by
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at yes
  have no : c.flags.filterMap objection = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro f hit
    simp [objection,yes.2 f hit]
  simp [reasons,messages,yes.1,no]

variable {meaning : Meaning} (r : Review meaning)
def fallback : Reason := ("An execution obligation remains open",none)
def issue : Reason :=
  if !ready r then Startup.explain r.project r.audit
  else match (Alternative.output r.execution).reason with
    | some x => if x.1.isEmpty then fallback else x
    | none => fallback

theorem described : (issue r).1 ≠ "" := by
  unfold issue
  split
  · exact Startup.message _ _
  · split
    · split
      · decide
      · rename_i h
        exact fun eq => h (String.isEmpty_iff.mpr eq)
    · decide

def gaps : List Reason :=
  let first := reasons (context r)
  if first.isEmpty then
    if verdict r == .undetermined ||
      (verdict r == .unsafeCode && (Alternative.output r.execution).reason.isSome)
    then [issue r] else []
  else first

theorem included : reasons (context r) <+: gaps r := by
  simp only [gaps,List.isEmpty_iff]
  split
  · rename_i h; rw [h]; exact List.nil_prefix
  · exact List.prefix_rfl

theorem distinct : ordered (gaps r) := by
  simp only [gaps]
  split
  · split <;> simp [ordered,described]
  · exact settings _

theorem positive (openPath : verdict r = .undetermined) : (gaps r).length > 0 := by
  simp [gaps,openPath]
  split
  · simp
  · rename_i h; exact List.length_pos_iff.mpr h

theorem clear (yes : verdict r = .safe) : gaps r = [] := by
  have early := (Bool.and_eq_true_iff.mp ((Decision.safe r).mp yes).1).1
  have allowed := (Startup.selectedEntry early).2.1
  have none : reasons (context r) = [] := eligibleEmpty allowed
  simp [gaps,yes,none]

end Practical.Verdicts.Reasons
