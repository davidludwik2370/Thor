import P3GeneralSourceContainer
import P3GeneralSourceCheckCases
import P3GeneralSourceProbeCases

namespace Production.Standard.General.Source.Raw.Tests.ContainerCases
open Sequence.Fold Check Contracts.Rows
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def slot := "@(contract={.take(xs),.owns(dst,xs)}) put::proc(dst:^[]int,xs:[]int){dst^=xs}"
def push := "@(contract={.take(xs) if ok,.owns(dst,xs) if ok}) put::proc(dst:^[dynamic][]int,xs:[]int)->(ok:bool){return append(dst,xs)==1}"
def fixed := push.replace "[dynamic]" "[dynamic; 2]"
def drain := "@(contract={.drain(xs)}) put::proc(xs:[][]int){for x in xs {delete(x)}}"
def consume := drain.replace ".drain" ".consume" |>.replace "{for" "{defer delete(xs);for"
def pair := "@(contract={.take(x),.owns(a,x),.take(y),.owns(b,y)}) put::proc(a,b:^[]int,x,y:[]int){a^=x;b^=y}"
def choose := "@(contract={.take(x) if ok,.owns(a,x) if ok}) put::proc(a:^[]int,x:[]int,b:bool)->(ok:bool){if b {a^=x};return b}"

def findProc (text : String) := do
  let s ← exampleOf (text ++ "\nmain::proc(){}")
  let a := Question.answers (← Question.solve s)
  let key ← resolve s a ⟨("/p/s.thor",0,0),"put",none,[]⟩
  Container.project s a key.site

def errorsAt (src : String) : Option (List String) := do
  let p ← findProc src
  return (← Contracts.Rows.audit p).map Cause.rule

def details (src : String) : Option (List (Option Bool × Nat)) := do
  let p ← findProc src
  return (← Contracts.Rows.exits p).map fun t => (t.value,t.log.length)

def retry := push.replace "return append(dst,xs)==1" "return append(dst,xs)==1 || append(dst,xs)==1"
def branches := push.replace "return append(dst,xs)==1"
  "done:=append(dst,xs)==1;if done{return true};return false"
def reverse := push.replace "if ok" "if !ok" |>.replace "==1" "==0"
def tables := "@(contract={.drain(left),.consume(right)}) put::proc(left,right:[][]int){
  defer delete(right)
  for row in left { delete(row) }
  for row in right { defer delete(row) }
}"
def both := "@(contract={.take(x) if ok,.take(y) if !ok,.owns(a,x) if ok,.owns(b,y) if !ok})
put :: proc(a,b:^[]int,x,y:[]int,flag:bool)->(ok:bool){
  if flag {a^=x;return true}
  b^=y
  return false
}"
def probe (t actual : String) := ProbeCases.result
  ("list::proc()->" ++ actual ++ "{}\ninside::proc(x:" ++ t ++ ")->T{}") "inside(list())"

#guard errorsAt slot == some []
#guard errorsAt push == some []
#guard errorsAt fixed == some []
#guard errorsAt pair == some []
#guard errorsAt choose == some []
#guard errorsAt drain == some []
#guard errorsAt consume == some []
#guard errorsAt tables == some []
#guard errorsAt retry == some []
#guard errorsAt branches == some []
#guard errorsAt reverse == some []
#guard errorsAt both == some []
#guard errorsAt (slot.replace "[]int" "[]bool") == some []
#guard errorsAt (slot.replace ".owns" ".write(dst),.owns") == some []
#guard errorsAt (push.replace "append(dst,xs)==1" "0!=append(dst,xs)") == some []
#guard errorsAt (push.replace "append(dst,xs)==1" "!(append(dst,xs)==0)") == some []
#guard errorsAt (push.replace "[dynamic]" "[dynamic; 2+3]") == some []
#guard errorsAt (drain.replace "delete(x)" "defer delete(x)") == some []
#guard errorsAt (consume.replace "defer delete(xs);" "" |>.replace "{delete(x)}" "{delete(x)};delete(xs)") == some []
#guard errorsAt ("Payload::[]int\n" ++ (slot.replace "[]int" "Payload")) == some []
#guard errorsAt ("when false {delete::proc(){}}\n" ++ drain) == some []
#guard errorsAt (push.replace "[]int,xs" "[]bool,xs") == none
#guard errorsAt (slot.replace "^[]int" "^[]bool") == none
#guard errorsAt (fixed.replace "[]int," "[]bool,") == none
#guard errorsAt (slot.replace "^[]int" "[]int") == none
#guard errorsAt (slot.replace "^[]int" "^[^]int") == none
#guard errorsAt (slot.replace "^[]int" "^[4][]int") == none
#guard errorsAt (slot.replace ".take(xs)," "") == none
#guard errorsAt (slot.replace ".take" ".read") == none
#guard errorsAt (slot.replace ".take" ".consume") == none
#guard errorsAt (slot.replace ".owns" ".write(dst),.write(dst),.owns") == none
#guard errorsAt (pair.replace ".owns(b,y)" ".owns(a,y)") == none
#guard errorsAt (choose.replace ".owns(a,x) if ok" ".owns(a,x) if !ok") == none
#guard errorsAt (push.replace "if ok" "if other") == none
#guard errorsAt (drain.replace "[][]int" "[]int") == none
#guard errorsAt (drain.replace "[][]int" "[][][]int") == none
#guard errorsAt (drain.replace "delete(x)" "delete(x);break") == none
#guard errorsAt (drain.replace "delete(x)" "delete(xs)") == none
#guard errorsAt ("delete::proc(y:[]int){}\n" ++ drain) == none
#guard errorsAt ("append::proc(){}\n" ++ push) == none
#guard errorsAt (push.replace "return append(dst,xs)==1" "return missing(dst,xs)") == none
#guard errorsAt (push.replace "==1" ">0") == none
#guard errorsAt (fixed.replace "; 2" "; -2") == none
#guard errorsAt (slot.replace "dst^=xs" "") == some ["contract-owns"]
#guard errorsAt (slot.replace "dst^=xs" "dst^=xs;dst^=xs") == some ["contract-owns"]
#guard errorsAt (push.replace "==1" "==0") == some ["contract-owns"]
#guard errorsAt (push.replace "return append(dst,xs)==1" "return true") == some ["contract-owns"]
#guard errorsAt (retry.replace "||" "&&") == some ["contract-owns"]
#guard errorsAt (reverse.replace "==0" "==1") == some ["contract-owns"]
#guard errorsAt (drain.replace "for x in xs {delete(x)}" "") == some ["contract-drain"]
#guard errorsAt (drain.replace "for x in xs {delete(x)}" "delete(xs)") == some ["contract-drain"]
#guard errorsAt (drain.replace "{for" "{defer delete(xs);for") == some ["contract-drain"]
#guard errorsAt (drain.replace "for x in xs {delete(x)}" "for x in xs {delete(x)};for x in xs {delete(x)}") == some ["contract-drain"]
#guard errorsAt (consume.replace "defer " "") == some ["contract-consume"]
#guard errorsAt (consume.replace "defer delete(xs);" "") == some ["contract-consume"]
#guard errorsAt (consume.replace "defer delete(xs);" "defer delete(xs);defer delete(xs);") == some ["contract-consume"]
#guard errorsAt (choose.replace "return b" "return true") == some ["contract-guard"]
#guard errorsAt (choose.replace "return b" "return false") == some ["contract-guard"]

#guard errorsAt (pair.replace "a^=x;b^=y" "a^=y;b^=x") == some ["contract-owns","contract-owns"]

#guard details slot == some [(none,1)]
#guard details consume == some [(none,2)]
#guard details tables == some [(none,3)]
#guard details push == some [(some false,1),(some true,1)]
#guard details retry == some [(some false,2),(some true,2),(some true,1)]
#guard details both == some [(some false,1),(some true,1)]
#guard probe "[dynamic;3]$T" "[dynamic;3]int" == some (.native "int")
#guard probe "[dynamic;3]$T" "[dynamic;2]int" == none
#guard probe "[dynamic;3]$T" "[dynamic]int" == none
#guard probe "[dynamic]$T" "[dynamic;3]int" == none
#guard probe "[dynamic;3][]$T" "[dynamic;3][]bool" == some (.native "bool")
#guard probe "^[dynamic;3][]$T" "^[dynamic;3][]int" == some (.native "int")

end Production.Standard.General.Source.Raw.Tests.ContainerCases
