import ThorHandoffProgram
import ThorFamilyFull

/- Relate arbitrary native candidates at the last handoff to the *general*
   compiler. The independent checker cannot write a replacement. Capture
   bad inputs, missing outputs, extra files and a rejected command as
   observations too. Normalize paths, but preserve order and multiplicity. -/
namespace ThorHandoffAgreement
open ThorScalar (Bytes admissible text)
open ThorSharedRoute (build request command consumeDir present scope packageImage)
open ThorSharedOutput (full)
open ThorHandoffProgram (expected)
open ThorHandoffPrefix (salt fresh)
open ThorIndexPublish (Tracked)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Candidate where
  inputs : List (String × Bytes)
  call : ThorShipCall.Call
  outputs : List (String × Bytes)
  deriving DecidableEq

def candidate (lib : Bool) (s out : Bytes) : Candidate :=
  ⟨[("pilot.thor",s)],command lib,[("pilot.odin",out)]⟩

-- none is the ordinary out-of-domain path, not a successful comparison.
def inspect (lib : Bool) (digest s : Bytes) (actual : Candidate) : Option Bool :=
  (expected lib digest s).map fun out => decide (actual = candidate lib s out)

theorem active {lib f} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (digest actual) :
    inspect lib digest (text .thor lib f) actual = some (decide
      (actual = candidate lib (text .thor lib f) (full (salt digest (text .thor lib f)) lib f))) := by
  rw [inspect,ThorHandoffProgram.recognized.mpr ⟨size,f,ok,rfl,rfl⟩]
  rfl

-- No domain or file premise in this direction. In particular a pass
-- cannot be manufactured by choosing an arbitrary salt or output.
theorem sound {lib digest s actual} (pass : inspect lib digest s actual = some true) :
    s.length ≤ 65536 ∧ ∃ f, admissible lib f ∧ text .thor lib f = s ∧
      actual = candidate lib s (full (salt digest s) lib f) := by
  unfold inspect at pass
  cases h : expected lib digest s with
  | none => simp [h] at pass
  | some out =>
    simp [h] at pass
    obtain ⟨size,f,ok,e,rfl⟩ := ThorHandoffProgram.recognized.mp h
    exact ⟨size,f,ok,e,pass⟩

-- Take a single observation of the disk. The list must be a singleton,
-- and the universal filesystem condition also excludes unlisted files.
def delivered (lib : Bool) (digest s : Bytes) (w : ThorShipReads.World)
    (d : ThorIndexPublish.Disk) (es : List ThorShipStore.Event) (slot : Nat) (actual : Candidate) :=
  ∃ c final out, build lib (salt digest s) es slot w d = some (c,final) ∧
    consumeDir c final = some out ∧
    (∀ p, scope p = true → final.files p = packageImage out p) ∧
    actual = Candidate.mk [("pilot.thor",s)] c [("pilot.odin",out)]

theorem correspondence {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot actual) :
    inspect lib digest (text .thor lib f) actual = some true ↔
      delivered lib digest (text .thor lib f) w d es slot actual := by
  have modelResult := (ThorFamilyFull.sameBuild ok size files (salt digest (text .thor lib f)) es slot d).2
  rw [active ok size]
  simp only [Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro rfl
    exact ⟨_,_,_,modelResult,ThorSharedRoute.consumed ..,ThorIndexPublish.exact_files managed _,rfl⟩
  · rintro ⟨c,final,out,built,read,_,eq⟩
    rw [modelResult] at built
    cases built
    rw [ThorSharedRoute.consumed] at read
    cases read
    exact eq

-- Formal production boundary. Pass through arbitrary native observations
-- outside the grammar. On the grammar a failed comparison stops delivery.
def handoff (lib : Bool) (digest s : Bytes) (actual : Candidate) : Option Candidate :=
  if inspect lib digest s actual == some false then none else some actual

theorem enforced {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot actual result) :
    handoff lib digest (text .thor lib f) actual = some result ↔
      actual = result ∧ delivered lib digest (text .thor lib f) w d es slot result := by
  rw [← correspondence ok size files managed,handoff,active ok size,active ok size]
  split <;> simp_all
  rintro rfl
  assumption

theorem preserves {lib f digest actual result} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536)
    (pass : handoff lib digest (text .thor lib f) actual = some result) (W : Type) (h) :
    ∃ out, actual = result ∧ result = candidate lib (text .thor lib f) out ∧
      ThorBoundary.Refines (ThorScalarDelivery.source 64 W)
        (ThorSharedOutput.targetFile 64 W (salt digest (text .thor lib f)) (ThorSharedOutput.shadowed f))
        (request lib h) (text .thor lib f) out := by
  rw [handoff,active ok size] at pass
  simp at pass
  obtain ⟨eq,rfl⟩ := pass
  exact ⟨_,rfl,eq,ThorSharedOutput.preserves (by decide) W _ (fresh ..).1 ok⟩

end ThorHandoffAgreement
