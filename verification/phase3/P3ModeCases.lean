import P3Mode
import P3NativeFlagCases

namespace Production.Delivery.Routing.Flags.Mode.Tests
open PartC
open Flags.Tests (image minimal)
open ThorShipCall (call retry)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def release := ["-disable-assert","-no-bounds-check","-no-type-assert","-o:speed"]
def firstFlags := ["-warnings-as-errors","-debug","-o:none"]
def arguments := firstFlags ++ ["-collection:dep=-no-bounds-check",
  "-use-separate-modules","-define:note=-disable-assert"] ++ release ++ ["-disable-assert"]
def config : Inputs := {minimal with
  output := "-no-type-assert",policyChecked := true,
  published := some ["-ignore-warnings"],app := .source "-no-bounds-check",
  roots := [("a","-disable-assert")],clangResource := some "-debug"}
def launched (action : ThorShipPlan.Action) (args : List String) :=
  let img := {(image action args) with root := .file "-no-bounds-check"}
  call (img.job host) (img.config ⟨select "darwin" img config,[],config.output,false⟩)

example : (launched .run arguments).map observed =
    some (firstFlags ++ release ++ ["-disable-assert"]) := by decide +kernel
example : ((launched .build arguments).map retry).map observed =
    some (firstFlags ++ release ++ ["-disable-assert"]) := by decide +kernel
example : (launched .vet ["-vet","-strict-style","-ignore-warnings"]).map observed =
    some ["-ignore-warnings"] := by decide +kernel
example : (launched .run []).map observed = some [] := by decide +kernel
example : (launched .build ["-disable-assert"]).map observed ≠ some release := by decide +kernel
example : (launched .transpile arguments).map observed = none := by decide +kernel

end Production.Delivery.Routing.Flags.Mode.Tests
