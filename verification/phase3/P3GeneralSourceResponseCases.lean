import P3GeneralSourceObservation
import P3GeneralSourceLifecycleCases

namespace Production.Standard.General.Source.Raw.Tests.Request
open PartC RequestTests Process Packages.Tests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

def files (main : String) (action : String := "build") (math := "") (base := "")
    (flags : List String := []) : Input :=
  ⟨"/p",action :: flags,[],[],disk ("package main\n" ++ main ++ "\n") math base⟩

def attempt (x : Input) (steps := 4) := Process.trial host x steps

def observe (x : Input) : Option Flow.Answer :=
  (Process.witness host x 4 600 (Flow.initial [] [])).map Prod.snd

def success : Option Flow.Answer := some ⟨[],.returned [],⟨[],[],[],[],[],[]⟩⟩

def api (x : Input) : Option Public := do
  let .executable program ← attempt x | none
  return program.publicNames

def errors (x : Input) :=
  (Process.rejects host x 4).map fun (c,cs) => c :: cs

def simple := "main :: proc() {}"
#guard observe (files simple) == success
#guard observe (files simple "run") == success
#guard observe (files simple "vet") == success
#guard api (files simple) == some ⟨["main"],[],[("main","proc",[],[])],[]⟩
#guard (attempt (files simple) 0).isNone
#guard (attempt (files simple) 1).isSome

def app := "import n \"calc\"
@(init) setup :: proc \"contextless\"() {}
@(fini) end_app :: proc \"contextless\"() {}
spin :: proc() { spin() }
main :: proc() {
  x := n.answer()
  defer { if x != 42 { spin() } }
  x += 1
}"
def helper := "package calc
import l \"../leaf\"
@(private=\"file\") N :: 6
answer :: proc(x:int=N) -> int { return l.multiply(x, 7) - 1 }
"
def base := "package leaf
@(init) start :: proc \"contextless\"() {}
@(fini) stop :: proc \"contextless\"() {}
multiply :: proc(a,b:int) -> int { return a*b }
"
def exampleInput (action : String) := files app action helper base

#guard observe (exampleInput "build") == success
#guard observe (exampleInput "run") == success
#guard observe (exampleInput "vet") == success
#guard (api (exampleInput "run")).any (fun p =>
    p.signatures.contains ("calc.answer","proc",["int"],["int"]) &&
    p.signatures.contains ("leaf.multiply","proc",["int","int"],["int"]))
#guard (attempt (exampleInput "build") 1).isNone
#guard (attempt (files app "run" helper "")).isNone
#guard errors (files app "vet" "package calc\nanswer :: proc() -> int { return false }" base) ==
  some [⟨"check","program-odin",("/p/calc/math.thor",46,51),[]⟩]
#guard (attempt (files ("#assert(absent)\n" ++ simple))).isNone
#guard (attempt (files ("#run absent()\n" ++ simple))).isNone
#guard observe (files ("import \"core:fmt\"\n" ++ simple)) == success
#guard (attempt (files ("import \"core:time\"\n" ++ simple))).isNone
#guard (attempt (files ("x := 1\n" ++ simple))).isNone
#guard (attempt (files "main :: proc() { missing() }")).isNone
#guard errors (files "main :: proc() { x :> 1; x = 2 }") ==
    some [⟨"check","binding-immutable",("/p/main.thor",38,39),[("/p/main.thor",30,31)]⟩]
#guard (attempt (files "main :: proc() { spin() }\nspin :: proc() { spin() }")).isSome
#guard api (files ("Alias :: int\n@(private) helper :: proc() {}\n" ++ simple)) ==
    some ⟨["main"],[],[("main","proc",[],[])],[("Alias","int")]⟩

def bad := "#assert(false)\n" ++ simple
def failedCheck : Option (List Cause) :=
  some [⟨"check","program-odin",("/p/main.thor",13,20),[]⟩]
#guard errors (files bad) == failedCheck
#guard errors (files bad "run") == failedCheck
#guard errors (files bad "vet") == failedCheck
#guard errors (files bad "build" "" "" ["-disable-assert"]) == failedCheck

end Production.Standard.General.Source.Raw.Tests.Request
