import RustStaticEntry

namespace Production.Standard.Final.Binding.PackageOps.Static.Tests
open Boundary Boundary.Contracts Provision
open Independent
open Independent.Cargo (ascii)
open Independent.Cargo.Inputs
set_option autoImplicit false

-- No hand-written argv here. The active Cargo rules select the binary,
-- profile, linked name, library root and compiler options from the inputs.
private def checkJob (library : String) : Option RustStatic.Result := do
  let manifest := "[package]\nname = \"host\"\nversion = \"0.2.0\"\nedition = \"2021\"\nrust-version = \"1.81\"\npublish = false\n" ++
    "[lib]\nname = \"support\"\n[[bin]]\nname = \"runner\"\npath = \"tools/go.rs\"\n"
  let lock := "version = 4\n[[package]]\nname = \"host\"\nversion = \"0.2.0\"\n"
  let p ← plan ⟨"macos","",.unix⟩ [] ["pkg"] none true none (ascii manifest) (ascii lock) []
  let fs := [("pkg/tools/go.rs",ascii "fn main(){std::process::exit(support::entry())}"),
    ("pkg/src/lib.rs",ascii library)]
  let aux : Support := ⟨[],fun n => "lib" ++ n ++ ".rlib",[]⟩
  let q ← CrateInputs.readJob p {} aux fs
  let names : Origins := fun _ _ => [⟨"support","libsupport.rlib","pkg/src/lib.rs",[]⟩]
  derive names ⟨("macos","arm64"),[],[],[]⟩ (Application.crate q)

#guard ((checkJob "pub fn entry()->i32 { 3i32 }").bind Except.toOption).map (·.length) == some 2
#guard match checkJob "pub fn entry()->bool { true }" with
  | some (.error (.mismatch ⟨[],"main"⟩ .int32 .boolean)) => true
  | _ => false
#guard (checkJob "pub fn entry(x:i32)->i32 {x}").isNone

-- Record the current coverage limit, separately from any rejection.
-- Revisit this control when the syntax grows. Missing input must fail it.
#guard match External.bytesAt (encode Revision.sources) "rust/src/main.rs" with
  | none => false
  | some bs => (RustStatic.declarations bs).isNone

end Production.Standard.Final.Binding.PackageOps.Static.Tests
