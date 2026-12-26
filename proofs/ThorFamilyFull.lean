import ThorFamilyReview
import ThorFamilyCoherence

/- Close the remaining frontend premise. This is the original directory
   translator with the general packet reader. Its domain is still the
   bounded scalar language and the declared delivery environment. -/
namespace ThorFamilyFull
open ThorScalar (admissible text read exact_read)
open ThorSharedRoute (scope present matchesFile Preserved build consumeDir)
open ThorSharedOutput (validSalt)
open ThorIndexPublish (Tracked)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem tree {lib f} (ok : admissible lib f) : ThorFamilyPacket.tree lib f = true := by
  rw [ThorFamilyCoherence.equivalent ok,ThorFamilyCoherence.obligations,ThorFamilyReview.success ok]

theorem matchesPlan {lib f} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) : matchesFile lib f :=
  ThorFamily.bridge ok size (ThorFamilyPacket.agreement ok size (tree ok))

-- The two readers deliver exactly the same command and disk, not just
-- equivalent return values. No given cache hit or output is assumed.
theorem sameBuild {lib f w} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (salt es slot d) :
    build lib salt es slot w d = ThorSharedRoute.buildWith ThorFamily.prepare lib salt es slot w d ∧
    build lib salt es slot w d = some (ThorSharedRoute.command lib, ThorIndexPublish.publish d
      (ThorSharedRoute.packageImage (ThorSharedOutput.full salt lib f))) := by
  have general := ThorSharedRoute.available (matchesPlan ok size) files salt es slot d
  have scalar := ThorSharedRoute.availableWith _ (ThorFamily.edits ok size) files salt es slot d
  exact ⟨general.trans scalar.symm,general⟩

theorem transfer {lib f w d salt} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (freshName : validSalt salt) (W : Type) (es slot h) :
    Preserved lib f W salt es slot w d h :=
  ThorSharedRoute.transfer ok size (matchesPlan ok size) files managed freshName W es slot h

theorem correct {d salt} (managed : Tracked scope d) (freshName : validSalt salt)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyPacket.correct managed freshName (fun _ _ ok _ => tree ok) W w es slot

theorem replay_iff {lib f salt w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (freshName : validSalt salt) (es slot raw args) :
    ThorSharedPilot.replay lib salt (text .thor lib f) raw args = true ↔
      ∃ c final, build lib salt es slot w d = some (c,final) ∧
        c.2.1 = args ∧ consumeDir c final = some raw :=
  ThorFamilyPacket.replay_iff ok size (tree ok) files freshName es slot raw args

-- Outside the admitted language the specialized replay already rejects.
-- This comparison of replay predicates is independent of delivery.
theorem sameReplay (lib salt s raw args) :
    ThorSharedPilot.replay lib salt s raw args = ThorFamily.replay lib salt s raw args := by
  apply Bool.eq_iff_iff.mpr
  rw [ThorFamilyPacket.replay_factor]
  refine ⟨And.left,fun pass => ⟨pass,?_⟩⟩
  cases h : read .thor lib s with
  | none => simp [ThorFamily.replay,h] at pass
  | some f =>
    obtain ⟨ok,rfl⟩ := exact_read.mp h
    by_cases size : (text .thor lib f).length ≤ 65536
    · exact ⟨f,rfl,matchesPlan ok size⟩
    · simp [ThorFamily.replay,h,Nat.lt_of_not_ge size] at pass

end ThorFamilyFull
