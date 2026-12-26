import RustCallReview

namespace Production.Standard.Final.Binding.CallEffects.Tests
open Boundary Boundary.Contracts Provision
open Independent.RustCalls
open Independent.Cargo (ascii)
set_option autoImplicit false

-- Use the checked bytes from the pinned entry. This establishes the
-- shape of a source span only. It cannot resolve imports or provide the
-- semantics of the called declaration.
private def wrapper : Bool := Id.run do
  let some bs := External.bytesAt (encode Revision.sources) "rust/src/main.rs" | return false
  let span := List.intercalate [10] (((bs.splitOn 10).drop 20).take 3)
  let some ([],[f]) := Independent.RustStatic.declarations span | return false
  return f.name == "main" && f.result == .unit && f.condition == .always &&
    f.body == ⟨.call ["entry"],.exit⟩

#guard wrapper

private def app (src : String) : Crate :=
  ⟨"src/main.rs",[("src/main.rs",ascii src)],["--edition=2021"],[]⟩
private def catalogs : PackageOps.Static.Origins := fun _ _ => []
private def direct := app "fn main(){std::process::exit(3i32);}"
private def code : Independent.RustStatic.Program :=
  [⟨main,.unit,.number 3,.exit⟩]

private theorem simple (k : Kit) :
    PackageOps.Static.derive catalogs k direct = some (.ok code) := by
  apply Independent.RustStatic.plain
  change Independent.RustStatic.derive direct.files direct.root direct.flags direct.environment = _
  suffices h : (Independent.RustStatic.derive direct.files direct.root direct.flags
      direct.environment).bind Except.toOption = some code by
    cases d : Independent.RustStatic.derive direct.files direct.root direct.flags direct.environment with
    | none => rw [d] at h; cases h
    | some result => cases result <;> simp [d,Except.toOption] at h ⊢; exact h
  unfold Independent.RustStatic.derive
  have cfg : Independent.RustStatic.options direct.flags = some [] := by decide +kernel
  rw [cfg]
  decide +kernel

private theorem three : Exits code 3 :=
  checked.mpr ⟨1,by decide +kernel⟩

-- Check the actual production execution function, for arbitrary jobs.
theorem works (files : FilesAtStart) (k : Kit) (disk a x) :
    ∃ out, RustOps.execution (Rust.language (exampleMachine catalogs files)) k direct disk a x =
      some out ∧ ∀ t, out.may t ↔ t = CargoPilot.statusTrace ⟨files disk a x,[]⟩ 3 :=
  deliver (consistent catalogs files) (simple k) three disk a x

-- The old countermodel dropped this application's first instruction.
theorem rejectsMissing (files : FilesAtStart) (r : Rust.Primitives) (k : Kit)
    (a : PartC.Attempt) (x : PartC.Input)
    (view : (ArtifactReview.withhold r ArtifactReview.unmodeled).Body →
      Option Independent.RustStatic.Program) :
    ¬ Rule catalogs files (ArtifactReview.withhold r ArtifactReview.unmodeled) view := by
  intro law
  have kept := cannotWithhold law (simple k) three a x
  have outside : ArtifactReview.unmodeled direct = true := by decide +kernel
  rw [outside] at kept
  cases kept

-- A status, side effect or fault cannot be substituted for the only exit.
theorem rejectsWrong (files : FilesAtStart) {r : Rust.Primitives}
    {view : r.Body → Option Independent.RustStatic.Program}
    (law : Rule catalogs files r view) (k : Kit) (disk a x out)
    (run : RustOps.execution (Rust.language r) k direct disk a x = some out)
    (trace : Trace) (allowed : out.may trace) :
    trace 0 = some ⟨⟨files disk a x,[]⟩,.exit 3,⟨files disk a x,[]⟩⟩ ∧
      ∀ i, trace (i+1) = none := by
  obtain ⟨_,go,only⟩ := deliver law (simple k) three disk a x
  rw [run] at go
  cases go
  rw [(only _).mp allowed]
  exact ⟨rfl,fun _ => rfl⟩

end Production.Standard.Final.Binding.CallEffects.Tests
