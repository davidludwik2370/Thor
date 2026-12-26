import ThorFamilyRequests
import ThorFamilyReviewBody

/- Execute the real review on the unedited file. The proof depends on
   grammar membership only. It supplies no successful gate as an input. -/
namespace ThorFamilyReview
open ThorScalar (admissible)
open ThorFamilyRegistry (o)
open ThorFamilyReader (file)
open ThorFamilyParse (raw)
open ThorFamilyFrontend (checked)
open ThorSemanticProgram (selected requests review scan check)
open ThorSemanticSites (directError)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem writes (lib f) :
    selected (file lib f) .writes = some (.ok ()) := by
  rw [selected,ThorFamilyReviewSites.permission]

theorem each {lib f} (ok : admissible lib f) :
    ∀ q ∈ requests (file lib f), selected (file lib f) q = some (.ok ()) := by
  rw [ThorFamilyRequests.exactList ok]
  intro q m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact writes lib f
  · exact ThorFamilyReviewBody.accepted ok

theorem success {lib f} (ok : admissible lib f) : checked lib f = some (.ok ()) :=
  (ThorSemanticProgram.complete _ _).mpr (each ok)

theorem fromBytes {lib f} (ok : admissible lib f) :
    scan "pilot.thor" (raw lib f) = some (.ok ()) :=
  (ThorFamilyFrontend.checks ok).trans (success ok)

theorem body {lib f} (ok : admissible lib f) :
    check "pilot.thor" (raw lib f) (.pureBody (o lib)) = some (.ok ()) := by
  simp only [check,ThorFamilyReader.opened ok ThorFamilyFrontend.mode,Option.bind_eq_bind,Option.bind_some,
    ThorSemanticProgram.inspect,ThorFamilyReader.independent,ite_true,ThorFamilyReviewBody.accepted ok]

theorem gated {lib f} (ok : admissible lib f) {α : Type}
    (emit : ThorSemanticSites.File → α) (q) (requested : q ∈ requests (file lib f)) :
    ThorSemanticProgram.gate "pilot.thor" (raw lib f) q emit = some (.ok (emit (file lib f))) := by
  simp only [ThorSemanticProgram.gate,ThorFamilyReader.opened ok ThorFamilyFrontend.mode,
    Option.bind_eq_bind,Option.bind_some,ThorSemanticProgram.inspect,ThorFamilyReader.independent,
    ite_true,each ok q requested]
  rfl

end ThorFamilyReview
