import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.Optionals
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def single := "maybe :: proc(flag:bool) -> (int,bool) { return 42,flag }
stuck :: proc() -> int {spin();return 99}
"
def pair := "pair :: proc(flag:bool) -> (int,bool,bool) {return 5,true,flag}
other :: proc() -> (int,bool) {return 9,false}
"
def sample (source stmt : String) (cmd := "build") (flags : List String := []) :=
  files (Jobs.helpers ++ source ++ "\nmain :: proc() {" ++ stmt ++ "}") cmd "" "" flags
def ok (source stmt : String) (cmd := "build") :=
  Jobs.out (sample source stmt cmd) == Jobs.expected []
def restricted (source stmt : String) (rule := "binding-slice") :=
  (Jobs.error (sample source stmt)).any fun c =>
    c.phase == "check" && c.rule == rule && c.related.length == 1

def charged (source stmt : String) :=
  (Jobs.error (sample source stmt)).any fun c =>
    c.phase == "check" && c.rule == "attr-no-alloc" && !c.related.isEmpty

def gap (source stmt : String) := (Jobs.sample (sample source stmt)).isNone

#guard ok single "x:=maybe(true) or_else stuck();if x!=42 {spin()}"
#guard ok single "x:=maybe(false) or_else 9;if x!=9 {spin()}" "run"
#guard ok single "x:=1+(maybe(false) or_else 9);if x!=10 {spin()}" "vet"
#guard ok single "x:=plus(maybe(true) or_else stuck());if x!=43 {spin()}"
#guard ok pair "a,b:=pair(true) or_else (9,false);if a!=5 || !b {spin()}"
#guard ok pair "a,b:=pair(false) or_else (9,false);if a!=9 || b {spin()}"
#guard ok pair "a,b:=pair(false) or_else other();if a!=9 || b {spin()}"
#guard ok pair "a,_:>pair(true) or_else (9,_);if a!=5 {spin()}"
#guard ok pair "a:=3;a,_=pair(false) or_else (9,_);if a!=9 {spin()}"
#guard ok pair "_,_=pair(false) or_else (_,_)"
#guard ok pair "start,_,b:=1,pair(false) or_else (_,false);if start!=1 || b {spin()}"
#guard ok pair "_,b:=switch 1 {case 1:pair(false) or_else (_,true);case:7,false};if !b {spin()}"
#guard gap pair "a,b:=pair(false) or_else (_,true)"
#guard gap pair "_,b:=pair(false) or_else (1,true)"
#guard gap pair "a,b:=pair(false) or_else (1,2)"
#guard gap pair "a,b:=pair(false) or_else (1,true,4)"
#guard gap pair "a,b:=pair(true) or_else 4"
#guard gap single "x:=maybe(false) or_else true"
#guard gap single "x:=plus(1) or_else 7"
#guard gap single "x:=false or_else 7"

def next := pair ++ "consumer::proc(x:int,b:bool)->int {if b {spin()};return x}
forward::proc()->(int,bool){return pair(false) or_else (4,false)}
"
#guard ok next "x:=consumer(pair(false) or_else (9,false));if x!=9 {spin()}"
#guard ok next "x,b:=forward();if b || x!=4 {spin()}"
#guard gap next "x:=consumer(pair(true) or_else (9,_))"
#guard gap (pair ++ "f::proc()->(int,bool){return pair(false) or_else (_,false)}") "x,b:=f()"
#guard ok (pair ++ single) "x,b:=pair(true) or_else (stuck(),false);if !b || x!=5 {spin()}"
#guard ok pair "s:=0; b:=true; s,_,b=2,pair(false) or_else (_,false);if s!=2 || b {spin()}"
#guard gap pair "s:=0; b:=true; s,_,b=2,pair(false) or_else (0,false)"
#guard ok single "x:=maybe(false) or_else (maybe(true) or_else stuck());if x!=42 {spin()}"
#guard ok single "x:=maybe(true) or_else (maybe(false) or_panic);if x!=42 {spin()}"
#guard ok pair "x,_:=pair(false) or_else other();if x!=9 {spin()}"
#guard gap pair "a,b:=pair(false) or_else (true,1)"
#guard gap pair "_,b:=switch 1 {case 1:pair(false) or_else (4,true);case:7,false}"
#guard gap pair "a,b:=pair(true) or_else (9,_)"

end Production.Standard.General.Source.Raw.Tests.Optionals
