import P3GeneralSourceWhen
import P3GeneralSourceProgramCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold Question Packages.Tests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def selectBody (text : String) :=
  (exampleOf text).bind fun s => chooseMain input s

#guard selectBody alternatives == mainOf alternatives (fun _ => some true)
#guard (selectBody "when false { main :: proc() {} }").isNone
#guard (selectBody "when missing {}\nmain :: proc() {}").isNone
#guard (selectBody "when false { when missing {} }\nmain :: proc() {}").isSome
#guard (selectBody "when true { when missing {} }\nmain :: proc() {}").isNone

def decisions (text : String) :=
  ((exampleOf text).bind solve).map (List.map Prod.snd)

#guard decisions "when has { present :: true }\nhas :: a && (b || false)\na :: !false\nb :: 1 + 2 * 3 == 7" ==
  some [true]
#guard decisions "when 0x20 == 32 && 0.1 + 0.2 == 0.3 {}" == some [true]
#guard decisions "when is_set {}\nwhen true { is_set :: false }" == some [true,false]
#guard decisions "when false { when true {} } else { when !false {} }" == some [false,true]
#guard decisions "when false { x :: y }\nx :: true\nwhen x {}" == some [false,true]
#guard decisions "when ok {}\nok :: false\n" == some [false]
#guard (decisions "when x { x :: true }").isNone
#guard (decisions "x :: y\ny :: x\nwhen x {}").isNone
#guard (decisions "x := true\nwhen x {}").isNone
#guard (decisions "x :> true\nwhen x {}").isNone
#guard (decisions "x: bool = true\nwhen x {}").isNone
#guard (decisions "when true { true :: false }").isNone
#guard (decisions "x :: 42\nwhen x {}").isNone
#guard (decisions "x :: 42\nwhen x && true {}").isNone

def across (rev : Bool) :=
  let sources := [("a.thor","package main\nwhen pick { main :: proc() {} }\n"),
                  ("b.thor","package main\nwhen option { pick :: true }\noption :: true\n")]
  (variants (if rev then sources.reverse else sources)).bind fun s => chooseMain input s
#guard (across true).isSome && across true == across false

end Production.Standard.General.Source.Raw.Tests
