import P3EnvelopeRoute
import P3DriverCases
import P3MirrorTests

namespace Production.Publication.Mirror.Envelope.Tests
open PartC
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

-- Both programs name the same physical entry. The relative collection
-- and output name are interpreted in the caller directory.
def args := ["build","/pkg/main.thor","--odin","/custom/odin",
  "-collection:lib=first","-collection:lib=last","-out:result","-no-bounds-check"]
def projectAt (cwd : String) : Input :=
  ⟨cwd,args,[],[],fun _ => none⟩
def settings (cwd : String) : Options :=
  ⟨cwd,"/custom/odin","build",args.drop 4,
   [("lib",cwd ++ "/last"),("lib",cwd ++ "/first"),("thor","/src/runtime")]⟩

example : read host (Load.invocation (projectAt "/a")) = some (settings "/a") := by decide +kernel
example : read host (Load.invocation (projectAt "/b")) = some (settings "/b") := by decide +kernel
example : read host (Load.invocation (projectAt "/a")) ≠
    read host (Load.invocation (projectAt "/b")) := by decide +kernel
-- No reclassification of a directory called "build", tool options, or
-- switches passed to the launched program after the argument separator.
example : read host ["build","run","/pkg/main.thor","-file","-debug","--","-no-bounds-check"] =
    some ⟨"build","/env/odin","run",["-debug"],[("thor","/src/runtime")]⟩ := by decide +kernel
example : read host ["/a","vet","--unverified","--no-cache","-warnings-as-errors"] =
    some ⟨"/a","/env/odin","vet",["-warnings-as-errors"],[("thor","/src/runtime")]⟩ := by decide +kernel
example : read host [] = none := by decide +kernel
example : read host ["/a","build","--odin"] = none := by decide +kernel

def output : Output :=
  ⟨.file "/out/m.odin", [Mirror.Tests.rewritten], [], [], Mirror.Tests.src, [], []⟩

example : finish none (.done output) =
    .failed "missing or malformed invocation in selected snapshot" := rfl
example : finish none (.refused []) = .refused [] := rfl
example : finish none (.failed "failed") = .failed "failed" := rfl
example : finish (some (settings "/a")) .diverged = .diverged := rfl

-- This goes through the driver selection and the final settings decoder.
def loaded (x : Input) : Option Options := do
  let .done s ← Load.Bound.Tests.load x | none
  read host s.flags

def through (x : Input) : Option Delivery.Routing.Image := do
  let opts ← loaded x
  Delivery.Routing.parse (output.draft opts).arguments

example : through (Load.Bound.Tests.root ["build"]) =
    some ⟨.file "/out/m.odin",⟨"/p","/env/odin","build",[],[("thor","/src/runtime")]⟩,.build⟩ := by
  have got : loaded (Load.Bound.Tests.root ["build"]) =
      some ⟨"/p","/env/odin","build",[],[("thor","/src/runtime")]⟩ := by decide +kernel
  simp only [through,got,bind,Option.bind_some,Output.draft]
  exact Delivery.Routing.recover output.entry
    ⟨"/p","/env/odin","build",[],[("thor","/src/runtime")]⟩ .build rfl

end Production.Publication.Mirror.Envelope.Tests
