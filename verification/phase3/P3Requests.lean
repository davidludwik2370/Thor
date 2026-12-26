import P3Origins

/- Small closed request checks. File identity, overlay bytes and policy
   are computed before interpreting any source program. -/
namespace Production.RequestTests
open PartC Origins
open ThorShipReads (run)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def host : Platform :=
  ⟨("linux","amd64"),[("THOR_ODIN","/env/odin")],[],[],
   fun q => match q with
     | .tool "thor/runtime" => some (.resolved "/src/runtime")
     | .tool "thor/backend-runtime" => some (.resolved "/built/lib")
     | .tool "thor/odin" => some (.resolved "/installed/odin")
     | .tool "odin/root//env/odin" => some (.resolved "/env")
     | _ => none,fun _ => [],fun i => i⟩

def disk : ThorShipReads.World
  | .binding "/p/lib:main.thor" => some .missing
  | .binding "/p/local:name" => some (.resolved "/p/local:name")
  | .binding "/p/last/main.thor" => some (.resolved "/p/last/main.thor")
  | .binding "/p/project" => some (.resolved "/p/project")
  | .file "/p" "local:name" => some (.data [3])
  | .file "/p/last" "main.thor" => some (.data [5])
  | .listing "/p/project" => some (.members ["unused.txt","b.odin","a.thor"])
  | .file "/p/project" "a.thor" => some (.data [65])
  | .file "/p/project" "b.odin" => some (.data [66])
  | .listing _ | .binding _ => some .missing
  | _ => none

def selected (args : List String) (overlays : List ThorFrontDiscovery.Entry := []) :=
  let x : Input := ⟨"/p","transpile"::args,overlays,[],disk⟩
  (run (Physical.effective x) (prepare host (request x))).map fun src =>
    (src.entries,src.settings host)

example : (selected ["lib:main.thor","-collection:lib=old","-collection:lib=last"]).map Prod.fst =
    some [⟨"/p/last","main.thor",[5]⟩] := by decide +kernel
example : (selected ["lib:main.thor","-collection:lib=last","-collection:lib=old"]).isNone :=
  by decide +kernel
example : (selected ["local:name","-collection:local=other"]).map Prod.fst =
    some [⟨"/p","local:name",[3]⟩] := by decide +kernel
example : (selected ["project"] [⟨"/p/project","a.thor",[70]⟩]).map Prod.fst =
    some [⟨"/p/project","a.thor",[70]⟩,⟨"/p/project","b.odin",[66]⟩] := by decide +kernel
example : selected ["unsaved.thor","--odin=earlier","--odin","/usr/new"]
    [⟨"/p","unsaved.thor",[90]⟩] =
    some ([⟨"/p","unsaved.thor",[90]⟩],⟨"/p","/usr/new","transpile",[],
      [("thor","/src/runtime")]⟩) := by decide +kernel
example : (selected ["local:name","-debug"]).map (fun hit => hit.2.tool) =
    some "/env/odin" := by decide +kernel
example : (selected ["--output-dir","project","missing"]).isNone := by decide +kernel
example : alternative host "/p" ⟨.check,"core:fmt",[],[],[]⟩ =
    some "/env/core/fmt" := by decide +kernel
example : alternative {host with host := ("windows","amd64")} "D:/p"
    ⟨.check,"D:/file.thor",[],["-collection:D=wrong"],[]⟩ = none := by decide +kernel

def opts : Options := ⟨"/p","/usr/odin","transpile",["-debug"],[("thor","/src/runtime")]⟩
def generated : Start.Root := .file "/p/gen/src/m.odin"
def published : Tree := [("/p/gen/thor-manifest.json",[1]),("/p/gen/src/m.odin",[2])]
example : run (Surface.contents published) (Odin.direct .bare host generated opts) =
    some ("/usr/odin",["check","/p/gen/src/m.odin","-file","-debug"],[]) := by decide +kernel
example : run (Surface.contents published) (Odin.direct .collections host generated opts) =
    some ("/usr/odin",["check","/p/gen/src/m.odin","-file","-debug",
      "-collection:__thor_project=/p/gen","-collection:__thor_runtime=/built/lib",
      "-collection:thor=/built/lib"],[]) := by decide +kernel
example : run (Surface.contents published.tail) (Odin.direct .collections host generated opts) =
    none := by decide +kernel

end Production.RequestTests
