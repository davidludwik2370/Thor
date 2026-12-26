import RustCallEffects
import ArtifactDelivery

namespace Production.Standard.Final.Binding.CallEffects
open Boundary Boundary.Contracts Provision PackageOps
open Independent.RustCalls
set_option autoImplicit false

-- A successful typed replay rules out the previous missing-instruction
-- interpretation on this application, regardless of the physical build.
theorem cannotWithhold {catalog : Static.Origins} {files : FilesAtStart}
    {r : Rust.Primitives} {stop : Crate → Bool}
    {view : (ArtifactReview.withhold r stop).Body → Option Independent.RustStatic.Program}
    (law : Rule catalog files (ArtifactReview.withhold r stop) view) {k c p code}
    (typed : Static.derive catalog k c = some (.ok p)) (run : Exits p code)
    (a : PartC.Attempt) (x : PartC.Input) : stop c = false := by
  cases seen : stop c with
  | false => rfl
  | true =>
    obtain ⟨_,hit,_⟩ := deliver law typed run c.files a x
    rw [ArtifactReview.noExecution _ _ _ _ _ _ _ seen] at hit
    cases hit

-- Inputs in the uncovered region remain independent. The static body
-- and the original call transition obligations are both retained.
theorem restrict {catalog : Static.Origins} {files : FilesAtStart} {r : Rust.Primitives}
    {view : r.Body → Option Independent.RustStatic.Program}
    (law : Rule catalog files r view) (stop : Crate → Bool)
    (keep : ∀ k c p code, Static.derive catalog k c = some (.ok p) →
      Exits p code → stop c = false) :
    Rule catalog files (ArtifactReview.withhold r stop) (fun pair => view pair.2) := by
  refine ⟨ArtifactReview.static _ _ _ _ law.typing,?_⟩
  intro k c p b code derived hit read finite disk a x
  obtain ⟨flag,b⟩ := b
  have yes := keep k c p code derived finite
  simp only [ArtifactReview.withhold,yes,Option.map_eq_some_iff] at hit
  obtain ⟨u,ok,eq⟩ := hit
  cases eq
  exact law.calls k c p _ code derived ok read finite disk a x

-- A missing root declaration is enough to leave an execution open.
-- No knowledge of the name, path, package or expected result is used.
private def outsideBoth (bs : ThorInput.Bytes) :=
  (Independent.Cargo.classify bs).isNone && (Independent.RustStatic.declarations bs).isNone

def missing (c : Crate) : Bool :=
  match Independent.Cargo.read c.files c.root with
  | none => true
  | some bs => outsideBoth bs

theorem keepsPilot {r : Rust.Primitives} (law : CargoPilot.Rule r) :
    CargoPilot.Rule (ArtifactReview.withhold r missing) := by
  apply ArtifactReview.pilotFor _ _ _ law
  intro c selected
  simp only [CargoPilot.judgment,Option.bind_eq_bind,Option.bind_eq_some_iff] at selected
  obtain ⟨_,_,_,_,bs,read,classified⟩ := selected
  simp [missing,outsideBoth,read,classified]

theorem keepsCovered {catalog : Static.Origins} {files : FilesAtStart} {r : Rust.Primitives}
    {view : r.Body → Option Independent.RustStatic.Program}
    (law : Rule catalog files r view) :
    Rule catalog files (ArtifactReview.withhold r missing) (fun pair => view pair.2) := by
  apply restrict law
  intro k c p code derived _
  obtain ⟨bs,read,syntaxOK⟩ := Independent.RustStatic.entry derived
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp syntaxOK
  simp [missing,read,outsideBoth,hit]

def rootMissing (fs : PartC.Tree) : Bool :=
  match External.bytesAt fs "rust/src/main.rs" with
  | none => false
  | some bytes => outsideBoth bytes

-- The conditional check is executable on the pinned files below.
-- Same resolution and provider by sameSelection and dynamicProvider.
theorem stillOpen (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (actual : rootMissing (encode Revision.sources) = true) :
    ¬ ∃ obs, Duties ⟨h,ArtifactReview.withhold r missing,o⟩ obs := by
  intro ready
  obtain ⟨c,root,all,kept⟩ := ArtifactReview.needsExecution h r o missing .offline ready
  unfold rootMissing at actual
  split at actual
  · cases actual
  · rename_i bytes hit
    have read : Independent.Cargo.read c.files c.root = some bytes := by
      rw [root]
      exact all _ (ArtifactReview.present _ _ _ hit)
    simp [missing,read,actual] at kept

#guard rootMissing (encode Revision.sources)

end Production.Standard.Final.Binding.CallEffects
