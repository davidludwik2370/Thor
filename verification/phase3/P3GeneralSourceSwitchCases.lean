import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.Switch
open Request Jobs
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

def branches := "f :: proc(x:int) -> int {
 switch x {
 case: return 8
 case < 0: return 1
 case 0, 1: return 2
 case 2..<4: return 3
 case 4..=5: return 4
 case <= 6: return 5
 case > 9: return 6
 case != 7: return 7
 }
}
"
def checkInput (x y : String) :=
  Jobs.out (files (helpers ++ branches ++ "main :: proc() { if f(" ++ x ++ ") != " ++ y ++ " { spin() } }"))

#guard checkInput "-1" "1" == Jobs.expected []
#guard checkInput "0" "2" == Jobs.expected []
#guard checkInput "1" "2" == Jobs.expected []
#guard checkInput "2" "3" == Jobs.expected []
#guard checkInput "3" "3" == Jobs.expected []
#guard checkInput "4" "4" == Jobs.expected []
#guard checkInput "5" "4" == Jobs.expected []
#guard checkInput "6" "5" == Jobs.expected []
#guard checkInput "7" "8" == Jobs.expected []
#guard checkInput "8" "7" == Jobs.expected []
#guard checkInput "10" "6" == Jobs.expected []

def run (stmt : String) := Jobs.out (Jobs.body stmt)

#guard run "switch 2 {case > 0: return; case >= 1: spin(); case: spin()}" == Jobs.expected []
#guard run "switch {case false, true: return; case: spin()}" == Jobs.expected []
#guard run "switch true {case != false: return; case: spin()}" == Jobs.expected []
#guard run "switch 2.5 {case > 3.0: spin();case <= 2.5: return;case: spin()}" == Jobs.expected []
#guard run "switch 2 {case 1: spin()}" == Jobs.expected []
#guard run "switch 2 {case 2: fallthrough}" == Jobs.expected []
#guard run "switch 2 {case 2: fallthrough;case: return;case 4: spin()}" == Jobs.expected []
#guard run "switch 2 {case: fallthrough;case 1: return};spin()" == Jobs.expected []
#guard run "x:=5; switch x:=3; x {case 3: x=1;break;case:spin()}; if x!=5 {spin()}" == Jobs.expected []
#guard run "x:=0; switch 3 {case 3: defer {x+=1}; fallthrough;case 4: x*=10}; if x!=10 {spin()}" ==
  Jobs.expected []
#guard run "x:=0; switch 3 {case 3: defer {x+=1}; break;case:spin()}; if x!=1 {spin()}" ==
  Jobs.expected []
#guard run "x:=0; for i:=0;i<3;i+=1 {switch i {case 0:continue;case 1:break;case:x+=10};x+=1}
if x!=12 { spin() }" == Jobs.expected []

-- The bounds, labels and selector are each written once. A match
-- suppresses later tests. A fall skips testing the following case.
#guard run "switch #run plus(2) {case < 0: spin();case 3: return;case:spin()}" == Jobs.expected [3]
#guard run "switch 3 {case 3, #run plus(4): twice(1);case #run plus(5):spin()}" == Jobs.expected [2]
#guard run "switch 3 {case #run plus(0)..<#run plus(3): twice(1);case:spin()}" == Jobs.expected [1,4,2]
#guard run "switch 3 {case 3: fallthrough;case #run plus(8): twice(9)}" == Jobs.expected [18]
#guard run "switch {case false:twice(1);case true:twice(2);case:twice(3)}" == Jobs.expected [4]
#guard run "switch 2 {case: twice(1);case 2:twice(3)}" == Jobs.expected [6]
#guard run "switch 2 {case: twice(1);case #run plus(1):twice(3)}" == Jobs.expected [2,6]
#guard run "switch 3 {case: twice(1);case #run plus(1):twice(3)}" == Jobs.expected [2,2]
#guard run "switch 3 {case: twice(1);fallthrough;case #run plus(1):twice(3)}" == Jobs.expected [2,2,6]
#guard Jobs.out (files (helpers ++ branches ++ "main :: proc() { if #run f(7) != 8 {spin()} }")) ==
  Jobs.expected [8]

def missing (stmt : String) := (Jobs.sample (Jobs.body stmt)).isNone
#guard missing "switch 1 {case 2,2: return}"
#guard missing "switch 1 {case 1..=3: return;case 3: return}"
#guard missing "switch 1 {case 2..<5: return;case 4..=6: return}"
#guard missing "switch 1 {case 5..=3: return}"
#guard missing "switch 1 {case: return;case: return}"
#guard missing "switch 1 {case true: return}"
#guard missing "switch 1 {case < true: return}"
#guard missing "switch true {case > false: return}"
#guard missing "switch {case < 3: return}"
#guard missing "switch {case 3: return}"
#guard missing "switch 2 {case 2:return;case 3:absent()}"
#guard missing "switch 2 {case 2:fallthrough;return}"
#guard missing "switch 2 {case 2:continue}"
#guard missing "switch 2 {case 2:defer {break}}"
#guard missing "switch 2 {case 2:for false {fallthrough}}"
#guard missing "switch x:=2; x {case 2:return};x=2"
#guard missing "switch 1 {case 1:q:=3;case 2:q=4}"
#guard missing "fallthrough"
#guard missing "x:=1; #switch x {case 1:return;case:return}"

end Production.Standard.General.Source.Raw.Tests.Switch
