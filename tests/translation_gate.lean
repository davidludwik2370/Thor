import ThorProductionReplay

/- These statements are separate consumers of the audited theorems. Renaming
   a weaker proof to the same name must not preserve the release guarantee. -/
namespace ReleaseCheck
open ThorTyped ThorExtension ThorProduction

example (c : Config) (u : UnitCode) :
    (build c u).isSome = accepted c u := ThorExtension.coverage c u

example (c : Config) (u : UnitCode) (ok : accepted c u = true) :
    ∃ t, build c u = some t ∧ Flow.odin.valid c t ∧
      Flow.odin.api c t = meaning.api c u ∧
      ∀ i, meaning.permits c u i →
        Flow.odin.permits c t i ∧ (∃ obs, Flow.odin.observes c t i obs) ∧
        ∀ obs, Flow.odin.observes c t i obs → meaning.observes c u i obs := by
  obtain ⟨t, built, refines⟩ := ThorExtension.correct c u ok
  exact ⟨t, built, refines.valid, refines.interface_eq, fun i h =>
    ⟨refines.accepts i h, refines.progress i h, refines.allowed i h⟩⟩

example (s : Shape) (o : Origin) (a : Image) (ok : replay (plan s o) a = .verified) :
    o.ok ∧ o.fresh s.source ∧ s.good ∧ (∀ w ∈ s.stores, w.selected s) ∧
    a.thor = s.source ∧ a.odin = s.body o ++ s.imports o ∧
    a.nativeIn = s.driver ∧ a.nativeOut = a.nativeIn ∧ a.steps = s.ledger o ∧
    a.expanded = s.expanded o ∧ a.regions = s.regions o ∧
    (∀ r ∈ (plan s o).regions, accepted {} r.src ∧
      ThorBoundary.Refines meaning Flow.odin {} r.src r.dst) :=
  ThorProduction.sound s o a ok
end ReleaseCheck
