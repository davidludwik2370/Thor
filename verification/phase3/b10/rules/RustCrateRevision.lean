import RustCrateDispatch
import RustRevisionScript

namespace Production.Standard.Final.Binding.PackageOps.CrateTests
open Boundary Provision Independent.Cargo.Inputs Independent.CrateInputs Independent.RustItems
open Independent.BuildScript.RevisionTests (disk)
set_option autoImplicit false

-- From a local offline Cargo release check. Keep dependency names and
-- file sets independent of the implementation under test. Library
-- artifacts here are path labels only, not assumed to be valid binaries.
private def native : Bool := Id.run do
  let k : Kit := ⟨("macos","arm64"),[],[],[]⟩
  let some w := Deployment.workspace disk (Deployment.arguments .offline) | return false
  let some p := inputs k "" w | return false
  let d : Directives := {environment := [("REV","new")]}
  let aux : Support := ⟨[],fun n => "out/lib" ++ n ++ ".rlib",[("REV","old"),("ITEM","x")]⟩
  let some q := readJob p d aux disk | return false
  let app := ["rust/src/help.rs","rust/src/main.rs"]
  let lib := (disk.map Prod.fst).filter fun s =>
    (s.startsWith "rust/src/" && s.endsWith ".rs" && !app.contains s) ||
    s == "cli/help.json" || (s.startsWith "rust/data/" && s.endsWith ".json")
  let registry := ["filetime","flate2","image","libc","num_bigint","num_traits","rustix","serde",
    "serde_json","sha2","tar","toml","unicode_ident","zip"]
  return q.program.name == "thor_rust" && q.program.edition == "2021" &&
    q.program.arguments == compileFlags p d aux &&
    q.environment == [("REV","new"),("ITEM","x")] &&
    (q.registry.map Prod.fst).mergeSort == registry &&
    ((externs q.program.options).map Prod.fst).mergeSort == ("thor_compiler" :: registry).mergeSort &&
    (q.supportCode.map (·.location.file)).mergeSort == (lib.filter (·.endsWith ".rs")).mergeSort &&
    paths q.supportCode == lib.mergeSort && q.code.length == 2 && paths q.code == app &&
    (readJob p d {aux with generated := [("rust/src/help.rs",[])]} disk).isNone &&
    (readJob p d {aux with artifact := fun _ => ""} disk).isNone &&
    (readJob {p with options := ["--extern","other=extra"]} d aux disk).isNone &&
    (readJob p d aux (disk.filter (·.1 != "rust/src/help.rs"))).isNone &&
    (readJob p d aux (disk.filter (·.1 != "rust/src/memory_product.rs"))).isNone

#guard native

end Production.Standard.Final.Binding.PackageOps.CrateTests
