import RustPrefix
import CargoOperations
import P3FinalEnvironment

-- Only a control. Locating a string here is not a Rust frontend rule.
namespace Production.Standard.Final.Binding.PackageOps.ScriptTests
open Boundary Boundary.Contracts Provision
open Independent.Cargo Independent.Cargo.Inputs Independent.RustSegment
set_option autoImplicit false

private def block (value : String) : Code :=
  .seq (.branch ⟨"CARGO_CFG_TARGET_OS","windows"⟩
    (.seq (.bind "flag" (.choose ⟨"CARGO_CFG_TARGET_ENV","msvc"⟩
      (.lit value) (.lit "-Wl,--stack,8388608")))
      (.line [.raw "cargo:rustc-link-arg-bin=thor-rust=",.capture "flag"])))
    (.seq (.line [.raw "cargo:rerun-if-changed=src"]) (.line [.raw "cargo:rerun-if-changed=data"]))

private def inspect (w : Deployment.Workspace) (src os abi value : String) : Option Directives := do
  let k : Kit := ⟨(os,"amd64"),[],[],[]⟩
  let p ← inputs k abi w
  let r ← run (block value) (environment p.cfg []) {} (ascii src)
  guard r.state.locals.isEmpty
  guard ((String.ofList ((trivia r.rest).map Char.ofNat)).startsWith "let mut files=")
  directives p.packageInfo.binary r.state.output

private def exercise : Bool := Id.run do
  let some w := Deployment.workspace (encode Revision.sources) (Deployment.arguments .offline)
    | return false
  let [_,src] := (String.ofList (w.script.map Char.ofNat)).splitOn "fn main() {" | return false
  let value := "/STACK:8388608"
  let altered := "/STACK:4194304"
  let changed := src.replace value altered
  let expect := fun flags => some ({watch := ["src","data"], link := flags} : Directives)
  return inspect w src "macos" "" value == expect [] &&
    inspect w src "linux" "gnu" value == expect [] &&
    inspect w src "windows" "gnu" value == expect ["-C","link-arg=-Wl,--stack,8388608"] &&
    inspect w src "windows" "msvc" value == expect ["-C","link-arg=" ++ value] &&
    (inspect w changed "windows" "msvc" value).isNone &&
    inspect w changed "windows" "msvc" altered == expect ["-C","link-arg=" ++ altered] &&
    (inspect w changed "linux" "gnu" value).isNone

#guard exercise

end Production.Standard.Final.Binding.PackageOps.ScriptTests
