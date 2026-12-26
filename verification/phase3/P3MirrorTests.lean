import P3Projection
import P3Requests

namespace Production.Publication.Mirror.Tests
open PartC Resources
open ThorShipReads (World capture)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def src : Project :=
  ⟨false,false,"/r","/t",some "/sdk",["/r","/other","/other/in"],
   [⟨"/r/pkg/a.odin",true,false,false,false⟩,⟨"/r/pkg/b.odin",false,false,false,false⟩],
   [("/r/pkg/a.odin",[7]),("/r/new.odin",[8]),("/ride/new.odin",[9])]⟩

def files : Forest :=
  .file "README.md" [102] (.dir "pkg"
    (.file "a.odin" [4] (.file "a_test.odin" [5] (.file "b.odin" [6] .nil)))
    (.dir "sub" (.file "empty" [] .nil) (.file "z_test.thor" [1] .nil)))

def rewritten : Piece := ⟨.generated,"/m/pkg/a.odin",(0,1),("a",0,1),none,[42]⟩
def draft : Draft :=
  ⟨[rewritten],[],[],[("map",[3])],src,[("/r","/m")],[("/r",files)]⟩

def plan : Plan :=
  [.listing "/r" ["README.md","pkg/","sub/","z_test.thor"],
   .link "/m/README.md" "/r" "README.md" [102],
   .listing "/r/pkg" ["a.odin","a_test.odin","b.odin"],
   .link "/m/pkg/b.odin" "/t/pkg" "b.odin" [6],
   .listing "/t/sub" ["empty"],
   .link "/m/sub/empty" "/t/sub" "empty" []]

def observed : World
  | .file "/r" "README.md" => some (.data [102])
  | .file "/t" "README.md" => some (.data [66])
  | .file "/t/pkg" "b.odin" => some (.data [6])
  | .file "/r/pkg" "b.odin" => some (.data [98])
  | .file "/t/sub" "empty" => some (.data [])
  | .listing "/r" => some (.members ["README.md","pkg/","sub/","z_test.thor"])
  | .listing "/r/pkg" => some (.members ["a.odin","a_test.odin","b.odin"])
  | .listing "/t/sub" => some (.members ["empty"])
  | _ => none

def attempt (w : World) : Attempt :=
  ⟨{ RequestTests.host with resources := w },[],fun _ => [],fun _ => 0⟩

def code := lower draft [("/m/pkg/a.odin",[7]),("/m/new.odin",[8])] plan
def bundle := assembled code (visible plan)

-- The raw editor overlay is shadowed only for the rewritten name.
example : (projectDraft draft).map Lowered.dependencies = some (encode plan) := by decide +kernel
example : (projectDraft draft).map Lowered.helpers = some [("map",[3]),("/m/new.odin",[8])] := by
  decide +kernel
example : bundle.files = [("/m/pkg/a.odin",[42]),("map",[3]),("/m/new.odin",[8])] := by
  decide +kernel

theorem success : execute (emitter assets) (attempt observed) code = .done bundle := by
  apply published.mpr
  exact ⟨plan,rfl,by decide +kernel,by unfold Unique; decide +kernel,rfl⟩

example : Surface.contents (bundle.files ++ bundle.resources) (.file "" "/m/sub/empty") =
    some (.data []) := (provided success (dest := "/m/sub/empty") (bs := []) (by decide +kernel)).2.2

def stale : World
  | .file "/t/pkg" "b.odin" => some (.data [77])
  | .file "/m/pkg" "b.odin" => some (.data [6])
  | q => observed q

example : execute (emitter assets) (attempt stale) code = .failed "missing resource" := by
  apply changed (d := plan) (q := .file "/t/pkg" "b.odin") (v := .data [6]) rfl
  · decide +kernel
  · decide +kernel

def reordered : World
  | .listing "/t/sub" => some (.members ["empty","new"])
  | q => observed q

example : execute (emitter assets) (attempt reordered) code = .failed "missing resource" := by
  apply changed (d := plan) (q := .listing "/t/sub") (v := .members ["empty"]) rfl
  · decide +kernel
  · decide +kernel

def duplicate := {code with helpers := [("/m/pkg/b.odin",[6])]}
example : execute (emitter assets) (attempt observed) duplicate =
    .failed "multiple producers for one output" := by
  apply collision (d := plan) rfl
  · decide +kernel
  · unfold Unique; decide +kernel

example : decode [(.binding "a",.resolved "/r/other"),(.file "/r" "a",.data [])] = none := by
  decide +kernel
example : decode [(.file "/r" "a",.data [])] = none := by decide +kernel
example : decode [(.binding "a",.resolved "/r/a")] = none := by decide +kernel
example : decode [(.listing "/r",.missing)] = none := by decide +kernel
example : capture observed (fetch [.link "x" "/missing" "file" []]) = none := by decide +kernel
example : capture observed (fetch plan) = some (visible plan,journal plan) := by
  rw [fetchExact,ite_eq_left (by decide +kernel)]

-- Roster order, path components and coverage matter before any byte reads.
example : listing "d" (.file "a" [] (.dir "a" .nil .nil)) = none := by decide +kernel
example : listing "d" (.file "z" [] (.file "a" [] .nil)) = none := by decide +kernel
example : listing "d" (.dir ".." .nil .nil) = none := by decide +kernel
example : listing "d" (.file "a/b" [] .nil) = none := by decide +kernel
example : (projectDraft {draft with inventory := []}).isNone := by decide +kernel
example : (projectDraft {draft with destinations := [("/ride","/m")]}).isNone := by decide +kernel
example : (projectDraft {draft with inventory := [("/r",.file "pkg" [] .nil)]}).isNone := by
  decide +kernel

example : output [("/other","m"),("/other/in","n")] "/other/in/a" = some "n/a" := by
  decide +kernel
example : output [("/other","m"),("/other/in","n")] "/other/inert/a" = some "m/inert/a" := by
  decide +kernel
example : output [("/","m")] "/other/in/a" = some "m/other/in/a" := by decide +kernel
example : output [("/other","m")] "/others" = none := by decide +kernel
example : parent {src with collections := ["/sdk/core"]} "/sdk/core/a" = some "/sdk" := by
  decide +kernel

def witness : Member := ⟨"/other/in/main.odin",false,true,false,false⟩
def sibling : Member := ⟨"/other/in/lib.odin",false,false,false,true⟩
def hostRun := {src with shared := [witness,sibling], overlays := [], host := true}
example : seeds hostRun = [sibling.path,witness.path] := by decide +kernel
example : seeds {hostRun with host := false} = [witness.path] := by decide +kernel
example : seeds {hostRun with shared := [witness]} = [] := by decide +kernel
example : seeds {hostRun with shared := [{witness with hostWitness := true}]} =
    [witness.path] := by decide +kernel
example : (choose {hostRun with shared := []} []).isSome := by decide +kernel

def sdk := {src with shared := [],overlays := [("/sdk/core/x",[100])]}
def native : Draft := {draft with
  sources := sdk
  destinations := [("/sdk","out")]
  inventory := [("/sdk", .file "README" [] (.dir "core" (.file "x" [1] .nil)
    (.dir "lib" (.file "y" [2] .nil) .nil)))]}
example : (projectDraft native).map Lowered.dependencies = some (encode
    [.listing "/sdk" ["README","core/","lib/"],.listing "/sdk/core" ["x"],
     .listing "/sdk/lib" ["y"],.link "out/lib/y" "/sdk/lib" "y" [2]]) := by decide +kernel

end Production.Publication.Mirror.Tests
