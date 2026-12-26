import P3GeneralJointCases
import P3GeneralRowDeliveryCases

/- The same concrete header store is observed by the exit and caller
   obligations. The guard is taken from the actual result. -/
namespace Production.Standard.General.Agreement.Executed
open PartC Control Control.Cases Lifetime History Agreement.JointTests Resolved.Core.Transfer
open Resolved.Core.Transfer.Tests
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 27000000

def given := stamp box.2 (slot (key 7) false 0) [] start.1
def borrowed := stamp box.2 (slot (key 5) false 0) [] part
def reissued := Flow.reissue box.2 start.1.base 7
def row := Flow.successor start.1 7
def bytes := (image q).getD storage
def last := (writeWindow 8 reissued part 0 bytes).getD reissued
def send : History.Row := ⟨site 9,box.2,some (.transfer start.1),reissued,[given]⟩
def store : History.Row := ⟨site 10,reissued,some (.write part 0 16),last,[borrowed]⟩
def src : Argument := ⟨payload,given,[],[],[]⟩
def dst : Argument := ⟨left,borrowed,[],[],[row]⟩
def frame : Frame :=
  ⟨box.2,last,[send,store],[],some Cases.answerFlag,[src,dst],[]⟩

theorem materialized :
    image q = some bytes ∧ writeWindow 8 reissued part 0 bytes = some last ∧
    perform whereTo box.2 start.1 [.put left.binder] = some (last,some q) ∧
    recover whereTo last q = some row := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem trigger : matchesGuard frame.flag rule.clause.test :=
  ⟨Cases.answerFlag,rfl,rfl,rfl⟩

theorem installed : Agreement.install frame given left True := by
  refine ⟨dst,by simp [frame],rfl,rfl,rfl,⟨storage,rfl,by decide⟩,
    by decide,?_,⟨?_,rfl,Production.overwrite 8 storage 8 bytes,rfl,by decide +kernel⟩,?_,?_,fun _ => rfl,fun _ => ?_,fun no => False.elim (no trivial)⟩
  · intro y mem other
    simp [frame] at mem
    rcases mem with rfl|rfl
    · refine ⟨?_,by simp [src],by simp [dst]⟩
      intro p belongs same
      obtain rfl := List.mem_singleton.mp belongs
      exact False.elim ((by decide : (53 : Nat) ≠ 41) same.1)
    · exact False.elim (other rfl)
  · intro step mem endsHere
    obtain ⟨v,same,op⟩ := endsHere
    simp [frame] at mem
    rcases mem with rfl|rfl
    · obtain rfl : v = start.1 := by simpa [send,eq_comm] using op
      exact (by decide : (41 : Nat) ≠ 53) same.1
    · simp [store] at op
  · simp [stock,dst]
  · have full : Authority.CanEnd last row := Flow.endableIff.mp (by decide +kernel)
    exact ⟨fun v mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨full.1,fun same => (by decide : (53 : Nat) ≠ 41) same.1⟩,by simp [dst]⟩
  · exact ⟨row,⟨⟨rfl,rfl⟩,(Flow.endableIff.mp (by decide +kernel : Flow.endable last row)).1,
      by unfold AccessPath.current; decide +kernel,send,List.mem_cons_self ..,rfl⟩,rfl⟩

theorem holds : Holds clauses frame := by
  refine ⟨⟨?_,rfl,trivial⟩,by decide +kernel,?_,?_,?_,?_,?_,by simp [frame,independent]⟩
  · refine ⟨rfl,?_,rfl,?_,trivial⟩
    · intro a h
      cases h
      exact Flow.endableIff.mp (by decide +kernel)
    · intro a h
      cases h
      exact ⟨rfl,⟨storage,8⟩,rfl⟩
  · intro x hit
    simp [frame] at hit
    rcases hit with rfl|rfl
    · exact ⟨fun w h => by cases h; exact ⟨given,List.mem_singleton_self _,rfl⟩,fun p hp => by
        obtain rfl := List.mem_singleton.mp hp
        rfl⟩
    · exact ⟨fun w h => by cases h; exact ⟨borrowed,List.mem_singleton_self _,rfl⟩,fun p hp => by
        obtain rfl := List.mem_singleton.mp hp
        rfl⟩
  · exact ⟨by decide +kernel,by simp [frame]⟩
  · refine ⟨?_,by simp [frame]⟩
    intro x h
    simp [frame] at h
    rcases h with rfl|rfl
    · exact ⟨rule,List.mem_singleton_self _,.inl rfl⟩
    · exact ⟨rule,List.mem_singleton_self _,.inr rfl⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨src,List.mem_cons_self ..,rfl,?_,?_,?_,?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨rfl,Pilot.encode 42,rfl,by decide⟩
    · intro _
      refine ⟨?_,by simp [independent,parts,src]⟩
      intro y mem other a ma b mb overlap
      simp [frame] at mem
      rcases mem with rfl|rfl
      · exact other rfl
      · obtain rfl := List.mem_singleton.mp ma
        obtain rfl := List.mem_singleton.mp mb
        exact (by decide : (41 : Nat) ≠ 53) overlap.1
    · intro t eq
      cases eq
      exact ⟨Cases.answerFlag,rfl,rfl⟩
    · have hi := installed
      rw [← propext (iff_true_intro trigger)] at hi
      exact ⟨⟨rfl,Flow.endableIff.mp (by decide +kernel)⟩,fun h => False.elim (h trigger),hi⟩
  · simp [clauses]

theorem responsibility : ¬accounts clauses frame [] ∧ accounts clauses frame [row] := by
  refine ⟨releaseNeeded holds (List.mem_singleton_self _) rfl rfl trigger rfl,
    ⟨_,.done _,?_⟩⟩
  intro debt mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨row,List.mem_filter.mpr ⟨List.mem_singleton_self _,by decide +kernel⟩,rfl⟩

end Production.Standard.General.Agreement.Executed
