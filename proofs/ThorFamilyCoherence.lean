import ThorFamilyLinks
import ThorFamilyReport

/- No agreement guard or successful run as a premise. Generate both
   observations from the family, prove the real verifier accepts them,
   and characterize every accepting pair. -/
namespace ThorFamilyCoherence
open ThorScalar (File admissible)
open ThorFamilyCatalog (image)
open ThorFamilyDeclarations (catalog)
open ThorFamilyProject (project)
open ThorFamilyWorld (world finish)
open ThorFamilyReach (nodes)
open ThorFamilyGraph (signatures consistent)
open ThorFamilyFrontend (checked)
open ThorFamilyReport (expected scalar)
open ThorFrontProject (replay)
open ThorFrontCanonical (canonical coherent)
open ThorFrontUnified (Run matchesRow verify)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- The observed lists are constructed independently of bodyLinks.
def run (lib : Bool) (f : File) : Run :=
  ⟨expected lib f,expected lib f,
    ⟨ThorFrontProject.exportOf (catalog lib f) (project lib f),ThorFamilySchedule.trace lib f⟩⟩

theorem rows {lib f} (ok : admissible lib f) :
    (expected lib f).rows.all (matchesRow (project lib f)
      (replay (catalog lib f) (project lib f))) = true := by
  have first : matchesRow (project lib f) (replay (catalog lib f) (project lib f))
      (scalar lib f) = true := decide_eq_true (ThorFamilyLinks.scalar ok)
  cases lib
  · have last : matchesRow (project false f) (replay (catalog false f) (project false f))
        ⟨(0,finish false f+10),[],[],[],[],[]⟩ = true := decide_eq_true (ThorFamilyLinks.empty ok)
    simp only [expected,Bool.false_eq_true,ite_false,List.all_cons,first,last,List.all_nil]
    rfl
  · simp only [expected,ite_true,List.all_cons,first,List.all_nil]
    rfl

theorem exactRun {lib f} (ok : admissible lib f) :
    canonical (world lib f) (nodes lib f) (project lib f) = run lib f := by
  have linked := ThorFrontCanonical.generated (ThorFamilyReport.compare lib f)
    (p:=project lib f) (as:=replay (catalog lib f) (project lib f))
    (fun r m => of_decide_eq_true (List.all_eq_true.mp (rows ok) r m))
  unfold canonical
  change Run.mk _ _ (ThorFrontUnified.expected (catalog lib f) (project lib f)) = _
  have cat : (world lib f).catalog = catalog lib f := rfl
  simp only [cat,ThorFrontUnified.expected,← linked]
  rw [ThorFamilySchedule.exactTrace ok]
  rfl

theorem holds {lib f} (ok : admissible lib f) : consistent lib f = true := by
  change coherent (world lib f) (nodes lib f) (project lib f) = true
  rw [coherent,exactRun ok]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,ThorFamilyReport.compare lib f⟩,
    by rw [run,← ThorFamilySchedule.exactTrace ok]; exact rows ok⟩

theorem verified {lib f} (ok : admissible lib f) :
    verify (image lib f) "input" [] (run lib f) (run lib f) =
      some (world lib f,nodes lib f,project lib f) := by
  rw [← exactRun ok]
  exact ThorFrontCanonical.recreate (ThorFamilyGraph.discovered ok)
    (ThorSemanticScope.indexed (ThorFamilyFrontend.indexed ok)) (holds ok)

theorem unique {lib f} (ok : admissible lib f) (a b) :
    (verify (image lib f) "input" [] a b).isSome = true ↔
      a = run lib f ∧ b = run lib f := by
  constructor
  · intro h
    obtain ⟨⟨w,ns,p⟩,hit⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl,rfl,rfl,_⟩ := ThorFrontUnified.deterministic hit (verified ok)
    obtain ⟨x,y,_⟩ := ThorFrontCanonical.fixed hit
    exact ⟨x.trans (exactRun ok),y.trans (exactRun ok)⟩
  · rintro ⟨rfl,rfl⟩
    rw [verified ok]
    rfl

theorem derive {lib f} (ok : admissible lib f) :
    ThorSemanticBoundary.derive true (image lib f) "input" [] 80 32 12 =
      some (world lib f,nodes lib f,ThorFamilyFrontend.project lib f,signatures lib f) := by
  rw [ThorFamilyGraph.derive ok,holds ok,ite_eq_left rfl]

def obligations (lib : Bool) (f : File) :=
  match checked lib f with
  | some (.ok _) => true
  | _ => false

theorem equivalent {lib f} (ok : admissible lib f) :
    ThorFamilyPacket.tree lib f = obligations lib f := by
  rw [ThorFamilyGraph.equivalent ok,ThorFamilyGraph.obligations,holds ok,Bool.true_and]
  rfl

theorem correct {d salt} (managed : ThorIndexPublish.Tracked ThorSharedRoute.scope d)
    (freshName : ThorSharedOutput.validSalt salt)
    (semantics : ∀ lib f, admissible lib f = true →
      (ThorScalar.text .thor lib f).length ≤ 65536 → obligations lib f = true)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyPacket.correct managed freshName
    (fun lib f ok len => (equivalent ok).trans (semantics lib f ok len)) W w es slot

end ThorFamilyCoherence
