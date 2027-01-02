import RustBuildSyntax
import CargoDirectives
import P3Source

/- The pinned Rust syntax is supplied in controls only. None of these
   choices are inputs to independent rules or the production theorem. -/
namespace Independent.BuildScript.RevisionTests
open BuildOps
open Cargo (Files Bytes ascii)
open Cargo.Inputs (Env directives)
set_option autoImplicit false

def plan : Script where
  walk := ⟨"sources","directory","extension","files","entry","s"⟩
  first := .seq (.branch ⟨"CARGO_CFG_TARGET_OS","windows"⟩
    (.seq (.bind "flag" (.choose ⟨"CARGO_CFG_TARGET_ENV","msvc"⟩
      (.lit "/STACK:8388608") (.lit "-Wl,--stack,8388608")))
      (.line [.raw "cargo:rustc-link-arg-bin=thor-rust=",.capture "flag"])))
    (.seq (.line [.raw "cargo:rerun-if-changed=src"]) (.line [.raw "cargo:rerun-if-changed=data"]))
  block := ⟨"files",["build.rs","Cargo.toml","Cargo.lock","../cli/help.json"],
    [⟨"src","rs","compiler sources"⟩,⟨"data","json","compiler data"⟩]⟩
  hash := "hash"
  feeds := [.files "file" "cargo:rerun-if-changed=" "compiler input" 0,
    .variables "name" ["TARGET","HOST","PROFILE","OPT_LEVEL","DEBUG","CARGO_ENCODED_RUSTFLAGS"] 0,
    .matching "features" "name" "value" "CARGO_FEATURE_" 0,
    .query "compiler" ⟨"RUSTC","Rust compiler",["--version","--verbose"],
      "Rust compiler identity","could not identify Rust compiler"⟩]
  result := "identity"
  byte := "byte"
  label := "cargo:rustc-env=THOR_COMPILER_REVISION="

def raw := (Production.Revision.sources.lookup "rust/build.rs").getD ""
def disk : Files := Production.Revision.sources.map fun f => (f.1,utf8 f.2)

#guard recognized plan (utf8 raw)
#guard let mutations := [("sources(&entry.path()", "sources(directory"),
     ("s==extension", "s!=extension"), ("file_type()?", "file_type()"),
     ("files.sort();",""),("Cargo.lock","Cargo.toml"),("hash.update([0])","hash.update([1])"),
     ("--version","--help"),("features.sort();",""),("if !compiler","if compiler"),
     ("hash.update(compiler.stdout);",""),("byte:02x","byte:02X")]
  mutations.all fun (before,after) => !recognized plan (utf8 (raw.replace before after))
#guard !recognized plan (utf8 (raw ++ "\nfn extra(){}"))
#guard !recognized plan (utf8 ("//" ++ raw.replace "\n" " "))
#guard recognized {plan with hash := "other"} (utf8 (raw.replace "hash" "other"))
#guard recognized {plan with block := {plan.block with seeds := ["a.rs","Cargo.toml","Cargo.lock","../cli/help.json"]}}
  (utf8 (raw.replace "build.rs" "a.rs"))

def env : Env := [("RUSTC","compiler"),("CARGO_CFG_TARGET_OS","macos"),
  ("CARGO_CFG_TARGET_ENV",""),("CARGO_FEATURE_Z","z"),("CARGO_FEATURE_A","a")]

-- A marker checks the library boundary. It is not a model of that library.
def service : Host where
  output exe args := if exe == "compiler" && args == ["--version","--verbose"] then
    some ⟨true,ascii "version\n"⟩ else none
  digest bs := if bs.take 17 == ascii "../cli/help.json" ++ [0] &&
      bs.drop (bs.length - 8) == ascii "version\n" then List.replicate 32 10 else []

-- Independent list for this workspace. Compare the whole sequence, so
-- substituting a different file without changing the count also fails.
private def expectedWatch (fs : Files) : List String :=
  let files := fs.filterMap fun (name, _) =>
    if (name.startsWith "rust/src/" && name.endsWith ".rs") ||
        (name.startsWith "rust/data/" && name.endsWith ".json") then
      some (String.ofList (name.toList.drop 5))
    else none
  let sorted := files.mergeSort fun a b => decide (a.splitOn "/" ≤ b.splitOn "/")
  ["src","data","../cli/help.json","Cargo.lock","Cargo.toml","build.rs"] ++ sorted

private def watches (fs : Files) : Bool := Id.run do
  let some src := Cargo.read fs "rust/build.rs" | return false
  let some r := run plan src fs ["rust"] false env service | return false
  let some d := directives "thor-rust" r.stdout | return false
  return r.error.isNone && d.link.isEmpty && d.watch == expectedWatch fs &&
    d.watch.contains "src/lib.rs" && d.watch.contains "src/main.rs" &&
    d.watch.contains "src/memory_product.rs" &&
    !d.watch.contains "examples/frontend_observer.rs" &&
    d.environment == [("THOR_COMPILER_REVISION",String.join (List.replicate 32 "0a"))]

#guard watches disk
#guard expectedWatch [("rust/src/sub.rs", []), ("rust/src/sub/child.rs", []),
    ("rust/data/fixture.json", []), ("rust/src/text.json", []), ("rust/data/unused.rs", [])] ==
    ["src","data","../cli/help.json","Cargo.lock","Cargo.toml","build.rs",
     "data/fixture.json","src/sub/child.rs","src/sub.rs"]
#guard let extra := [("rust/src/nested/more.rs", []), ("rust/data/other.json", []),
                     ("rust/src/ignored.json", []), ("rust/data/ignored.rs", [])]
  watches (extra ++ disk)

end Independent.BuildScript.RevisionTests
