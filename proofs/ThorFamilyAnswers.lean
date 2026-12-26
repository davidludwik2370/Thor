import ThorFamilyResolution

/- Run both resolvers on the source image. The list of queries comes
   from the parsed tree itself. Neither a pre-indexed project nor a
   supplied selection of successful references is an input. -/
namespace ThorFamilyAnswers
open ThorFamilyTargets (Observation predicted expected)
open ThorFamilyCatalog (image)
open ThorScalar (admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def report (c : ThorFrontCatalog.Catalog) (p : ThorFrontProject.Project)
    (a : ThorSemanticSites.File) : List Observation :=
  a.w.zipIdx.filterMap fun (r,n) =>
    if ["Ident","PolyType","Selector"].contains r.kind then
      some (n,ThorSemanticSites.target a n,ThorFrontProject.resolve c p (0,n))
    else none

def read (img : ThorFrontDiscovery.Image) : Option (List Observation) := do
  guard (ThorFrontDiscovery.valid img)
  let dirs ← ThorFrontGraph.packages img "input"
  let hs ← ThorFrontGraph.headers img dirs
  let c ← ThorFrontCatalog.read hs []
  let p ← ThorFrontProject.collect c
  let [h] := hs | none
  let a ← ThorSemanticSites.openFile h.source.name h.source.raw
  return report c p a

theorem complete {lib f} (ok : admissible lib f) :
    read (image lib f) = some ((expected lib f).map predicted) := by
  have disk : ThorFrontDiscovery.valid (image lib f) = true := rfl
  have opened := ThorFamilyReader.opened ok ThorFamilyFrontend.mode
  have cols := ThorSemanticScope.indexed (ThorFamilyFrontend.indexed ok)
  simp only [read,disk,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    ThorFamilyCatalog.packages ok,ThorFamilyCatalog.headers ok,ThorFamilyDeclarations.read ok,cols]
  change (ThorSemanticSites.openFile "pilot.thor" (ThorFamilyParse.raw lib f)).bind _ = _
  rw [opened,Option.bind_some]
  have e := ThorFamilyTargets.complete ok
  rw [ThorFamilyRegistry.wire,ThorFamilyRegistry.input,ThorFamilyWire.resolved] at e
  exact congrArg some e

end ThorFamilyAnswers
