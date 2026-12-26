import ThorFamilyDeclarations

/- Isolate the remaining *semantic* calculations in the full shared
   translator. This residual test has no scanner, declaration splitter,
   syntax reader, row validation, cache history, output or replay input.
   Preserve failure as well as success at this boundary. -/
namespace ThorFamilyFrontend
open ThorScalar (File admissible)
open ThorFamilyCatalog (header image)
open ThorFamilyDeclarations (catalog)
open ThorFamilyReader (file)
open ThorFamilyParse (raw)
open ThorFamilyWire (packet)
open ThorSemanticBoundary (Signatures)
open ThorSemanticCalls (infer)
open ThorSemanticScope (load cold)
open ThorSemanticProgram (scan review requests)
open ThorFrontCatalog (World assemble)
open ThorFrontBodies (Nodes walk roots)
open ThorFrontProject (index)
open ThorSharedRoute (key)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def graph (lib : Bool) (f : File) : Option (World × Nodes) := do
  let w ← assemble (catalog lib f)
  return (w,← walk w 80 (roots w) [])

theorem compute {lib f} (ok : admissible lib f) :
    ThorFrontClosure.compute (image lib f) "input" [] 80 = graph lib f := by
  have disk : ThorFrontDiscovery.valid (image lib f) = true := rfl
  simp only [ThorFrontClosure.compute,disk,guard,ite_true,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,ThorFamilyCatalog.packages ok,ThorFamilyCatalog.headers ok,ThorFamilyDeclarations.read ok]
  rfl

theorem sameCatalog {lib f w ns} (h : graph lib f = some (w,ns)) : w.catalog = catalog lib f := by
  simp only [graph,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨w,built,ns,_,rfl,rfl⟩ := h
  simp only [assemble,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := built
  cases eq
  rfl

def project (lib : Bool) (f : File) : ThorSemanticScope.Files :=
  [some (index (catalog lib f) 0 (packet lib f),ThorFamilyDetails.positions lib f)]

theorem mode : ThorFrontParse.thorMode "pilot.thor" false = true := by decide +kernel

theorem indexed {lib f} (ok : admissible lib f) :
    load cold (catalog lib f) = some (project lib f) := by
  have h := (ThorFamilyReader.project ok (h:=header lib f) rfl mode rfl (catalog lib f) 0).2
  change List.mapM _ ([header lib f].zipIdx) = _
  rw [List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons]
  simp only [h]; rfl

def inferred (lib : Bool) (f : File) : Option ThorSemanticCalls.Result := do
  let (w,ns) ← graph lib f
  let fs := project lib f
  guard (ThorFrontCanonical.coherent w ns (ThorSemanticScope.project fs))
  guard (ns.all fun node => (ThorFrontFlow.summary 32 node.2.flow).isSome)
  return (w,ns,fs)

theorem inference {lib f} (ok : admissible lib f) :
    infer (image lib f) "input" [] 80 32 = inferred lib f := by
  unfold infer ThorSemanticCalls.finish inferred
  rw [compute ok]
  cases h : graph lib f with
  | none => rfl
  | some pair =>
    obtain ⟨w,ns⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,sameCatalog h,indexed ok]

def typed (lib : Bool) (f : File) := do
  let (w,ns,fs) ← inferred lib f
  let table ← (ns.map Prod.fst).mapM (ThorSemanticBoundary.details true ⟨{word := .w64},16⟩ w 12)
  return (w,ns,fs,table)

theorem derived {lib f} (ok : admissible lib f) :
    ThorSemanticBoundary.derive true (image lib f) "input" [] 80 32 12 = typed lib f := by
  rw [ThorSemanticBoundary.derive,inference ok]
  rfl

theorem origin {lib f w ns fs sig} (h : typed lib f = some (w,ns,fs,sig)) :
    w.catalog = catalog lib f := by
  simp [typed,inferred,Option.bind_eq_some_iff] at h
  obtain ⟨a,b,_,⟨x,y,run,_,_,rfl,rfl,rfl⟩,_,_,rfl,_,_,_⟩ := h
  exact sameCatalog run

def checked (lib f) := review (file lib f) (requests (file lib f))

theorem checks {lib f} (ok : admissible lib f) :
    scan "pilot.thor" (raw lib f) = checked lib f := by
  simp [scan,ThorFamilyReader.opened ok mode,ThorFamilyReader.independent,guard,checked]

def obligations (lib : Bool) (f : File) :=
  match typed lib f with
  | none => false
  | some (_,_,_,sig) =>
    match checked lib f with
    | some (.ok _) =>
      ThorFamilyPacket.aligned (raw lib f) (ThorFamilyPlan.derived lib f) sig (file lib f) true
    | _ => false

theorem equivalent {lib f} (ok : admissible lib f) :
    ThorFamilyPacket.tree lib f = obligations lib f := by
  unfold ThorFamilyPacket.tree ThorJoinShared.withFile ThorSharedRender.params
  change (match ThorSemanticBoundary.derive true (image lib f) "input" [] 80 32 12 with
    | none => false
    | some (w,_,_,sig) => match w.catalog.hs[0]? with
      | none => false
      | some h => if !h.active then false else
        match ThorRenderBoundary.guarded h.source.name h.source.raw id with
        | some (.ok a) => ThorFamilyPacket.aligned (raw lib f) (ThorFamilyPlan.derived lib f) sig a
            (h.source.name.endsWith ".thor")
        | _ => false) = _
  rw [derived ok,obligations]
  cases h : typed lib f with
  | none => rfl
  | some pair =>
    obtain ⟨w,ns,fs,sig⟩ := pair
    simp only [origin h]
    have endOk : "pilot.thor".endsWith ".thor" = true := by decide +kernel
    simp only [catalog,header,ThorFamilyCatalog.source,List.getElem?_cons_zero,Bool.not_true,
      Bool.false_eq_true,ite_false,ThorRenderBoundary.guarded,checks ok,ThorFamilyReader.opened ok mode,endOk]
    cases checked lib f with
    | none => rfl
    | some verdict => cases verdict <;> rfl

theorem correct {d salt} (managed : ThorIndexPublish.Tracked ThorSharedRoute.scope d)
    (freshName : ThorSharedOutput.validSalt salt)
    (semantics : ∀ lib f, admissible lib f = true →
      (ThorScalar.text .thor lib f).length ≤ 65536 → obligations lib f = true)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (ThorFamily.programs W) (ThorFamily.outputModel W salt)
      (ThorSharedPilot.translate w d salt es slot) :=
  ThorFamilyPacket.correct managed freshName
    (fun lib f ok len => (equivalent ok).trans (semantics lib f ok len)) W w es slot

end ThorFamilyFrontend
