import CargoOperations
import P3FinalEnvironment

-- The reviewed program occurs only here, downstream of the rules.
namespace Production.Standard.Final.Binding.PackageOps.Tests
open Boundary Boundary.Contracts Provision
open Independent.Cargo Independent.Cargo.Inputs
set_option autoImplicit false

private def recipe (arg : Deployment.Recipe) (os abi : String) (ws : Deployment.Workspace) : Bool :=
  let k : Kit := ⟨(os,"amd64"),[],[],[]⟩
  match inputs k abi ws with
  | none => false
  | some p =>
    let needed := if os == "windows" then ["file-id","junction"] else ["libc","rustix"]
    let standard := ["sha2","num-bigint","num-traits","serde","serde_json","unicode-ident",
      "image","toml","flate2","tar","zip","filetime"]
    let used := p.inputs.filter (!·.requested.build)
    let extras := p.inputs.filter (·.requested.build)
    let config := if os == "windows" && abi == "msvc" then ["-C","target-feature=+crt-static"] else []
    let key := p.packageInfo
    key.name == "thor-compiler" && key.library == "thor_compiler" && key.binary == "thor-rust" &&
      key.profile == ["-C","opt-level=3","-C","lto=thin","-C","codegen-units=1","-C","strip=debuginfo"] &&
      key.edition == "2021" && p.binary == "rust/src/main.rs" && p.library == "rust/src/lib.rs" &&
      p.script == "rust/build.rs" && p.options == config && p.graph.length == 75 &&
      p.offline == decide (arg = .offline) && p.jobs == (if arg = .offline then none else some 2) &&
      key.dependencies.length == 17 &&
      used.map (·.requested.name) == standard ++ needed &&
      extras.map (·.requested.name) == ["sha2"] &&
      (used.find? (·.requested.name == "num-bigint")).map (·.resolved.release) == some "0.4.8" &&
      (used.find? (·.requested.name == "image")).map
        (fun b => (b.requested.defaults,b.requested.features)) == some (false,["png","ico"]) &&
      (names p).length == 15

private def allRecipes (fs : Files) : Bool :=
  [Deployment.Recipe.offline,.source,.bundle,.development].all fun arg =>
    match Deployment.workspace fs (Deployment.arguments arg) with
    | none => false
    | some w =>
      recipe arg "macos" "" w && recipe arg "linux" "gnu" w &&
        recipe arg "windows" "gnu" w && recipe arg "windows" "msvc" w

-- Exercise the actual 380-file source (no synthetic replacement bytes).
-- This is an executable test. It is never a premise of any theorem.
private def mutations (fs : Files) : Bool := Id.run do
  let args := Deployment.arguments .bundle
  let k : Kit := ⟨("linux","amd64"),[],[],[]⟩
  let change := fun (key fromText toText : String) =>
    fs.map fun (n,bs) =>
      if n == key then (n,ascii ((String.ofList (bs.map Char.ofNat)).replace fromText toText))
      else (n,bs)
  let select := fun files => (Deployment.workspace files args).bind (inputs k "gnu")
  let some p := select fs | return false
  return select (("new/unrelated",[]) :: fs) == some p &&
    (select (fs.filter (·.1 != p.script))).isNone &&
    (select (fs.filter (·.1 != p.library))).isNone &&
    (select (fs.filter (·.1 != p.binary))).isNone &&
    ((select (change "rust/Cargo.toml" "codegen-units = 1" "codegen-units = 3")).map
      (fun q => (compileFlags q {} ⟨[],id,[]⟩).contains "codegen-units=3") == some true) &&
    (select (change "rust/Cargo.toml" "thor-rust" "different")).isNone &&
    (select (change "rust/Cargo.toml" "0.4.6" "=0.4.6")).isNone &&
    (select (change "rust/Cargo.lock" "name = \"sha2\"" "name = \"other\"")).isNone &&
    (select (change ".cargo/config.toml" "windows" "linux") == some p) &&
    (select (change ".cargo/config.toml" "target_env" "unknown")).isNone

#guard let fs := encode Revision.sources; allRecipes fs && mutations fs

end Production.Standard.Final.Binding.PackageOps.Tests
