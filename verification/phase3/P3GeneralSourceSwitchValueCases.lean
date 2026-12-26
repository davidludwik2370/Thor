import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.ValueSwitch
open Request Jobs
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def run (stmt : String) := Jobs.out (Jobs.body stmt)
def unavailable (stmt : String) := (Jobs.sample (Jobs.body stmt)).isNone

-- Statements use a fallback. A scalar value switch instead requires
-- one, regardless of whether a particular execution needs it.
#guard run "x:=switch 2 {case 1:3;case:4}; if x != 4 {spin()}" == Jobs.expected []
#guard run "x:=switch 2 {case:3;case 1,2:4};if x != 4 {spin()}" == Jobs.expected []
#guard run "x:=switch {case false:3;case true:4;case:5};if x != 4 {spin()}" == Jobs.expected []
#guard run "x:=switch 2 {case < 3:42;case <= 5:1;case:2};if x!=42 {spin()}" == Jobs.expected []
#guard run "x:=switch 2 {case 1..<2:1;case 2..=3:42;case:2};if x!=42 {spin()}" == Jobs.expected []
#guard run "x:=switch 2 {case != 1:42;case:2};if x!=42 {spin()}" == Jobs.expected []
#guard run "x:=switch 2 {case 2:1;case:2} + 3;if x!=4 {spin()}" == Jobs.expected []
#guard run "x:=0; x+=switch 2 {case 2:42;case:3};if x!=42 {spin()}" == Jobs.expected []
#guard run "x:f32=switch 2 {case 2:0.25;case:3};if x!=0.25 {spin()}" == Jobs.expected []
#guard run "x:=switch true {case true:switch 3 {case 3:42;case:1};case:2}; if x!=42 {spin()}" ==
  Jobs.expected []

def program (decls use : String) (action := "build") :=
  files (helpers ++ decls ++ "\nmain :: proc() {" ++ use ++ "}") action

def mixed := "pair :: proc() -> (int,bool) {return 42,true}
f :: proc(x:int) -> (n:int,b:bool) {
 return switch x {case 1: pair(); case: switch {case x==2: 43,true;case:9,false}}
}
verify :: proc(x:int,b:bool) { if x!=42 || !b {spin()} }"

#guard Jobs.out (program mixed "x,b:=f(1); if x!=42 || !b {spin()}") == Jobs.expected []
#guard Jobs.out (program mixed "x,b:=f(2); if x!=43 || !b {spin()}") == Jobs.expected []
#guard Jobs.out (program mixed "x,b:=f(3); if x!=9 || b {spin()}") == Jobs.expected []
#guard Jobs.out (program mixed "verify(switch 2 {case 2:pair();case:9,false})") == Jobs.expected []
#guard Jobs.out (program mixed "verify(switch 1 {case 2:pair();case:42,true})") == Jobs.expected []
#guard run "a,b:=switch 1 {case 1:2,3;case:4,5}; if a!=2 || b!=3 {spin()}" == Jobs.expected []

-- The keep arm can skip the final stores only for a whole assignment.
#guard run "a:=1; a=switch 1 {case 1:break;case:2}; if a!=1 {spin()}" == Jobs.expected []
#guard run "a:=1; a=switch 1 {case 1:2;case:break}; if a!=2 {spin()}" == Jobs.expected []
#guard run "a,b:=1,2; a,b=(switch 1 {case 1:break;case:3,4}); if a!=1 || b!=2 {spin()}" ==
  Jobs.expected []
#guard run "a,b:=1,2; a,b=(switch 1 {case 1:b,a;case:break}); if a!=2 || b!=1 {spin()}" ==
  Jobs.expected []
#guard run "a:=4; a,a=switch 1 {case 1:5,6;case:break}; if a!=6 {spin()}" == Jobs.expected []
#guard run "a:=4; a,a=switch 1 {case 2:5,6;case:break}; if a!=4 {spin()}" == Jobs.expected []
#guard run "v:=0; for i:=0;i<3;i+=1 {v=switch i {case 1:break;case:v+1}};if v!=2 {spin()}" ==
  Jobs.expected []

-- Both the runtime selector and the arms support staged operands.
def classify := "f :: fn(x:int) -> int { switch x {
 case < 10: 0
 case < 20: 1
 case < 30: 2
 case: 3
} }"
#guard Jobs.out (program classify "v:=f(10); if v!=1 {spin()}") == Jobs.expected [1]
#guard Jobs.out (program classify "v:=#run f(20); if v!=2 {spin()}" "run") == Jobs.expected [2]
#guard Jobs.out (program classify "v:=#run f(30); if v!=3 {spin()}" "vet") == Jobs.expected [3]
#guard Jobs.out (program classify "v:=#runtime f(-1); if v!=0 {spin()}") == Jobs.expected []
#guard run "x:=switch #run plus(0) {case:twice(1);case 1:twice(2)};if x!=4 {spin()}" == Jobs.expected [1,4]
#guard run "x:=switch 1 {case:twice(2);case #run plus(0):twice(3)};if x!=6 {spin()}" == Jobs.expected [1,6]
#guard run "x:=switch 1 {case 1,#run plus(0):twice(2);case:twice(3)};if x!=4 {spin()}" == Jobs.expected [4]
#guard run "x,y:=switch #run plus(2) {case 3:twice(1),twice(2);case:twice(3),twice(4)}" == Jobs.expected [3,2,4]
#guard run "a:=7; a=switch #run plus(2) {case 3:break;case:twice(8)};if a!=7 {spin()}" == Jobs.expected [3]
#guard run "a:=7; a=switch #run plus(2) {case 3:twice(8);case:break};if a!=16 {spin()}" == Jobs.expected [3,16]
#guard run "a:=twice(switch 1 {case 1:21;case:20});if a!=42 {spin()}" == Jobs.expected [42]
#guard run "if switch 1 {case:true} {twice(8)} else {twice(9)}" == Jobs.expected [16]
#guard run "if (switch {case:false}) {twice(8)} else {twice(9)}" == Jobs.expected [18]
#guard run "if k:=0; switch 1 {case 1:true;case:false} {twice(8)} else {twice(9)}" == Jobs.expected [16]
#guard run "if k:=1; switch 1 {case 1:false;case:true} {twice(8)} else {twice(9)}" == Jobs.expected [18]
#guard run "a:=switch 1 {case 1:42;case:#run plus(7)};if a!=42 {spin()}" == Jobs.expected []

-- The pinned parser still splits an uninitialized if header at its
-- first nested semicolon. Keep this visible until the grammar review.
#guard (exampleOf "main::proc(){if switch 1 {case 1:true;case:false} {}}").isNone
#guard (exampleOf "main::proc(){if k:=1; switch 1 {case 1:true;case:false} {}}").isSome

#guard unavailable "a:=switch 1 {case 1:42}"
#guard unavailable "a:=switch 1 {case:42;case:1}"
#guard unavailable "a:=switch 1 {case 0,0:1;case:2}"
#guard unavailable "a:=switch 1 {case 0..=3:1;case 3:8;case:2}"
#guard unavailable "a:=switch 1 {case 1:true;case:1}"
#guard unavailable "a:=switch 1 {case 1:1;case:true}"
#guard unavailable "a,b:=switch 1 {case 1:1,true;case:3,4}"
#guard unavailable "a,b:=switch 1 {case 1:1,true;case:3}"
#guard unavailable "a:=switch 1 {case 1:1,true;case:3,false}"
#guard unavailable "a:=switch 1 {case 1:1;case:break}"
#guard unavailable "a:=0;a+=switch 1 {case 1:1;case:break}"
#guard unavailable "a:=0;a=3+(switch 1 {case 1:1;case:break})"
#guard unavailable "a:=0;a=plus(switch 1 {case 1:1;case:break})"
#guard (Jobs.error (Jobs.body "a:>0;a=switch 1 {case 1:1;case:break}")).map Cause.rule ==
    some "binding-immutable"
#guard unavailable "a:=0;a=switch 1 {case 1:1;case:switch 2 {case 2:break;case:3}}"
#guard run "a:=switch false {case true:0;case false:1;case:2};if a!=1 {spin()}" == Jobs.expected []
#guard unavailable "a:=switch true {case false:1;case false:2;case:0}"
#guard unavailable "a:=switch true {case < false:1;case:0}"
#guard unavailable "a:=switch {case 2:1;case:0}"
#guard unavailable "a:=switch {case true:1;case:absent()}"
#guard unavailable "a::switch {case true:1;case:2}"
#guard (Jobs.sample (files "a :: switch 1 {case 1:7;case:8}\nmain :: proc(){}")).isNone

end Production.Standard.General.Source.Raw.Tests.ValueSwitch
