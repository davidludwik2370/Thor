import P3GeneralSourceSwitchValueCases
import P3GeneralSourceInitialCases

namespace Production.Standard.General.Source.Raw.Tests.StaticValue
open ValueSwitch Request Jobs
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

-- The same selection returns an exact constant in constant contexts
-- and can retain a runtime expression in an ordinary value context.
#guard Jobs.out (Initial.program "answer :: #switch 2 {case 1:missing;case 2:42;case:0}") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch {case:missing;case true:42;case absent():41}" "run") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch 2 {case < 0:0;case 1..<2:0;case 2..=5:42;case:9}" "vet") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch 2 {case != 1,missing:42;case:absent()}") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch 2 {case < 1:9;case <= 2:42;case < 4:8;case:2}") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch 2 {case 1:9;case:#switch true {case false:8;case:42}}") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: (#switch {case true:20;case:never}) + 22") == Jobs.expected []
#guard Jobs.out (files "ready :: #switch 4 {case > 2:true;case:missing}\nwhen ready { main :: proc() {} }") == Jobs.expected []
#guard Jobs.out (Initial.program "answer :: #switch {case true: #run plus(41);case:0}") == Jobs.expected [42]
#guard Jobs.out (Initial.program "answer :: #switch {case false: #run plus(33);case:42}") == Jobs.expected []
#guard ValueSwitch.run "a::#switch {case true:42;case:missing};#assert(a==42)" == Jobs.expected []
#guard ValueSwitch.run "a::2;#assert(#switch a {case 1:false;case:true})" == Jobs.expected []
#guard ValueSwitch.run "when (#switch 1 {case: true}) { x:=42; if x!=42 {spin()} } else {missing()}" == Jobs.expected []
#guard ValueSwitch.run "x:=17;y:=#switch true {case true:x;case:absent()};if y!=17 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x:f32=#switch 2 {case 1:absent();case:0.25};if x!=0.25 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x:=#switch 1 {case 1:twice(21);case:twice(22)};if x!=42 {spin()}" == Jobs.expected [42]
#guard ValueSwitch.run "x:=#switch {case false:unknown;case:#run plus(41)};if x!=42 {spin()}" == Jobs.expected [42]
#guard ValueSwitch.run "x:=twice(#switch 1 {case 1:21;case:missing});if x!=42 {spin()}" == Jobs.expected [42]
#guard ValueSwitch.run "x,y:=#switch 1 {case 1:42,true;case:absent};if x!=42 || !y {spin()}" == Jobs.expected []
#guard Jobs.out (ValueSwitch.program mixed "x,y:=#switch 1 {case 1:pair();case:absent};if x!=42 || !y {spin()}") == Jobs.expected []
#guard ValueSwitch.run "x,y:=1,2;x,y=#switch 1 {case 1:break;case:unused};if x!=1 || y!=2 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x,y:=1,2;x,y=#switch 9 {case 1:break;case:y,x};if x!=2 || y!=1 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x:=#partial switch 1 {case 1:2;case:4};if x!=2 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x:=switch 1 {case 1:#switch 1 {case 1:42;case:absent};case:9};if x!=42 {spin()}" == Jobs.expected []
#guard ValueSwitch.run "x:=#switch 1 {case 1:switch 1 {case 1:42;case:8};case:absent};if x!=42 {spin()}" == Jobs.expected []

#guard unavailable "x:=#partial switch 1 {case 1:2}"
#guard unavailable "x:=#switch 1 {case 1:2}"
#guard unavailable "x:=#switch true {case:1;case:2}"
#guard unavailable "x:=#switch {case absent:true;case:false}"
#guard unavailable "x:=#switch false {case false:absent;case:9}"
#guard unavailable "x:=#switch {case true:break;case:9}"
#guard unavailable "x:=1; x+=#switch {case true:break;case:9}"
#guard unavailable "x:=1; x=#switch {case true:switch 1 {case 1:break;case:9};case:0}"
#guard unavailable "x:=1; y:=#switch x {case 1:true;case:false}"
#guard unavailable "x:=1; y:=#switch {case x==1:true;case:false}"
#guard unavailable "x,y:=#switch 1 {case 1:2;case:3,4}"
#guard unavailable "x:=#switch 1 {case 1:2,3;case:4}"
#guard unavailable "x::#switch {case true:missing;case:42}"
#guard unavailable "x::#switch 1 {case 1:switch 2 {case:42};case:0}"

-- Resolve static inputs before choosing a result. Capture the complete
-- sequence of helper results, including a default written first.
#guard Jobs.out (Initial.program "answer :: #switch #run plus(1) {case 2:42;case:0}") == Jobs.expected [2]
#guard Jobs.out (Initial.program "answer :: #switch #run plus(1) {case: #run plus(2);case 2: #run plus(41)}") ==
  Jobs.expected [2,42]
#guard Jobs.out (Initial.program "answer :: #switch 2 {case #run plus(1), #run plus(3):42;case:0}") ==
  Jobs.expected [2]
#guard Jobs.out (Initial.program "answer :: #switch 2 {case #run plus(0), #run plus(1):42;case:0}") ==
  Jobs.expected [1,2]
#guard Jobs.out (Initial.program "answer :: #switch 2 {case < #run plus(2):42;case:0}") == Jobs.expected [3]
#guard Jobs.out (Initial.program "answer :: #switch 2 {case #run plus(0)..<#run plus(2):42;case:0}") ==
  Jobs.expected [1,3]
#guard Jobs.out (Initial.program "answer :: #switch {case #run plus(0)==1:42;case #run plus(7)==8:0;case:1}") ==
  Jobs.expected [1]
#guard Jobs.out (Initial.program "answer :: #switch {case true: #switch #run plus(1) {case 2:42;case:0};case: #run plus(0)}") ==
  Jobs.expected [2]
#guard Jobs.out (Initial.program "answer :: (#switch 2 {case #run plus(1):42;case:0})" "vet") ==
  Jobs.expected [2]
#guard (Jobs.sample (Initial.program "answer :: #switch missing {case 2:42;case:42}")).isNone
#guard (Jobs.sample (Initial.program "answer :: #switch 2 {case missing, #run plus(1):42;case:42}")).isNone

end Production.Standard.General.Source.Raw.Tests.StaticValue
