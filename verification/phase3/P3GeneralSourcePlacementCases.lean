import P3GeneralSourceImportCases
import P3GeneralSourceSDKCases

namespace Production.Standard.General.Source.Raw.Tests.Placement
open PartC RequestTests Process Request ImportCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

-- Compare byte locations, including the path after a star and the
-- alias in a selective opening. Only the selected files participate.
def whereAt (pre token : String) (file := "/p/main.thor") : Site :=
  (file,pre.utf8ByteSize,pre.utf8ByteSize + token.utf8ByteSize)
def bad (start token rest : String) (cmd := "run") :=
  issue (start ++ token ++ rest) cmd ==
    some ("check","names-import",whereAt ("package main\n" ++ start) token)

#guard bad "when true {import " "\"calc\"" "}"
#guard bad "when false {import " "\"calc\"" "}" "vet"
#guard bad "when false {import * " "\"calc\"" "}" "build"
#guard bad "when true {import " "alias" " \"calc\" / Forty;}"
#guard bad "when true { X::42 } else {import " "_" " \"calc\" / Forty;}"
#guard bad "when false {when unknown {import " "\"core:fmt\"" "}}"
#guard bad "when false {X::1} else when false {import " "\"core:fmt\"" "}"
#guard bad "// π\nwhen true {import " "\"core:fmt\"" "}" "build"
#guard bad "when false {import " "\"core:fmt\"" "}" "run"
-- A rejected parse cannot supply evidence of a specific diagnostic.
#guard openCase "#switch 1 {case 1:import \"calc\";case:}"
#guard openCase "#switch 1 {case 2:import \"calc\";case:}"
#guard openCase "when true {import name \"calc\" / Forty}"
#guard openCase "bad::proc(){import \"calc\"}"
#guard bad "when false {import " "\"calc\"" "}\nx::#run 1" "vet"
#guard bad "when gate {import " "\"calc\"" "}\ngate::#run true" "build"
#guard good "import \"calc\"\nwhen true {X::calc.Forty}" "if X!=40{spin()}"
#guard good "when false {X::\"import\"}\n// import \"calc\"" ""
#guard good "import \"calc\"\nwhen false {imported::1}" call "vet"
#guard good "when false {when unknown {X::1}}" ""

def pre := "package numbers\nwhen false {import "
#guard issue "import \"calc\"" "build" (pre ++ "\"../leaf\"}") ==
  some ("check","names-import",whereAt pre "\"../leaf\"" "/p/calc/math.thor")

def hidden := "package fmt\nwhen false {import \"core:ops\"}\n"
def installed := SDKCases.kit [("core/fmt/a.odin",hidden),("core/ops/b.odin","package ops\nX::1\n")]
def result := do
  let .invalid c [] := (← Compile.trial installed SDKCases.app 4 800).leaf | none
  return (c.rule,c.location)
#guard result == some ("names-import",
  whereAt "package fmt\nwhen false {import " "\"core:ops\"" "/env/core/fmt/a.odin")
#guard SDKCases.outcome (SDKCases.kit [("core/fmt/a.odin",SDKCases.lib),
  ("core/fmt/b.odin","#+build windows\n" ++ hidden)]) SDKCases.app == Jobs.expected []
#guard SDKCases.outcome (SDKCases.kit [("core/fmt/a.odin",SDKCases.lib),
  ("core/fmt/b_windows.odin",hidden)]) SDKCases.app == Jobs.expected []

end Production.Standard.General.Source.Raw.Tests.Placement
