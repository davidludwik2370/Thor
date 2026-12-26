import ThorParsedMandatory
namespace TestCheck
open ThorInput (word)
open ThorParsedReview
set_option maxRecDepth 30000
set_option maxHeartbeats 26000000
def project (s : String) (t : String := "") : ThorFrontDiscovery.Image :=
  {disk := [⟨"input","main.thor",word ("package main\n" ++ s ++ "\n")⟩] ++
    (if t == "" then [] else [⟨"input","support.thor",word ("package main\n" ++ t ++ "\n")⟩]),
   system := "darwin",arch := "arm64"}
def review (s : String) (t : String := "") := report (project s t) "input" []
def mainText (body : String) := "main :: proc() { " ++ body ++ " }"
def pureText (body : String) := "f :: fn(b:bool) -> int { x := make([]int,2); " ++ body ++ " }\nmain :: proc() {}"
def sink := "@(contract={.take(data) if ok})\nsink :: proc(data: []int, yes: bool) -> (ok: bool) { if yes { delete(data); return true }; return false }"
def taking := mainText "x := make([]int, 2); if !sink(x,true) {delete(x)}"

def reason (s : String) (t : String := "") := (review s t).bind fun d =>
  match d with
  | .reject (phase,e) => some (phase,e.reason,e.site.file,e.origin.file)
  | _ => none

def clean (s : String) (t : String := "") := review s t == some .allow
def blocked (s : String) (t : String := "") := review s t == some .unknown
def verdictFor (s : String) := ThorParsedMandatory.verdict (project s) "input" [] 64 64
#guard verdictFor (mainText "") == .allow
#guard reason (mainText "a, b :> 1,2; b = 3") == some (.permission,.frozen,0,0)
#guard reason (mainText "x = 3") "x :> 2" == some (.permission,.frozen,0,1)
#guard clean (mainText "x := 4; x = 3") "x :> 2"
#guard clean (mainText "x := 1; when false {a :> 1; a = x}")
#guard reason (mainText "x := 1; when true {a :> 1; a = x}") == some (.permission,.frozen,0,0)
#guard blocked (pureText "defer delete(x); return 1") "delete :: proc(x: []int) {}"
#guard reason (pureText "return 1") == some (.ownership,.outstanding,0,0)
#guard reason ((pureText "return 1").replace "fn(" "#force_inline fn(") == some (.ownership,.outstanding,0,0)
#guard clean (pureText "defer delete(x); return 1")
#guard blocked (pureText "for b {delete(x)}; return 1")
#guard reason (pureText "for b {delete(x)}; return 1") "g :: fn()->int { y := make([]int,1); return 1 }" ==
  some (.ownership,.outstanding,1,1)
#guard clean taking sink
#guard clean (sink ++ "\n" ++ taking)
#guard clean taking (sink.replace "delete(data)" "defer delete(data)")
#guard reason (taking.replace "!sink" "sink") sink == some (.caller,.owned,0,0)
#guard reason (taking.replace "delete(x)" "") sink == some (.caller,.outstanding,0,0)
#guard reason (mainText "") (sink.replace "delete(data); " "") == some (.contract,.contract,1,1)
#guard reason (mainText "") (sink.replace "if ok" "if !ok") == some (.contract,.contract,1,1)
#guard blocked (mainText "alias := sink") sink
#guard blocked taking (sink.replace ".take" ".unsupported")
#guard verdictFor "call :: proc(cb: proc(int)->int)->int {return cb(3)}\nmain :: proc(){}" == .unknown
#guard review (mainText "x := ;") != some .allow
end TestCheck
