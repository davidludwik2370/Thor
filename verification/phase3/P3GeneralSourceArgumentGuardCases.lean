import P3GeneralSourceArgumentCommandCases

namespace Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
open PartC RequestTests ProbeRunCases Compile
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000

-- Guard values come from earlier receipts at this particular caller.
#guard check "if #run plus(1)==2 {pick(twice(3))} else {pick(twice(4))}" [2,6]
#guard check "if #run plus(4)==2 {pick(twice(3))} else {pick(twice(4))}" [5,8]
#guard check "if #run plus(1)==2 {twice(3)} else {pick(twice(4))}" [2,6]
#guard check "if false {pick(#run plus(1))}" []
#guard check "p:=false;if p {pick(#run plus(1))}" [2]
#guard check "p:=true;if p {if pick(twice(1))!=2{spin()}}" []
#guard check "if false && pick(#run plus(1))==1{spin()}" []
#guard check "if true || pick(#run plus(1))==1{pick(twice(3))}" [6]
-- The inner #run is mandatory, the result of pick is a runtime test.
#guard check "if false || pick(#run plus(1))==1{pick(twice(3))}" [2]
#guard check "if false || pick(#run plus(1))==1{pick(#run twice(3))}" [2,6]
#guard check "if #run plus(5)==1 && pick(twice(1))==1{spin()}" [6]
#guard check "x:=true ? pick(twice(1)) : pick(twice(5));if x!=1{spin()}" [2]
#guard check "x:=false ? pick(twice(1)) : pick(twice(5));if x!=1{spin()}" [10]
#guard check "for false {pick(#run plus(1))}" []
#guard check "for i in 0..<2 {pick(#run plus(4))}" [5]
-- Use a computed empty interval. A literal 0..<0 fails the separate
-- static interval check before the body can acquire a guard.
#guard check "for i in 0..<(#run plus(-1)) {pick(#run plus(4))}" [0]
#guard check "if n:=#run plus(4);n==5 {pick(#run plus(1))}" [5,2]
#guard check "if n:=pick(twice(1));n!=1{spin()}" [2]
#guard check "switch 1 {case 1:pick(#run plus(1));case:pick(#run plus(4))}" [2]
#guard check "switch 3 {case:pick(#run plus(1));case 3:pick(#run plus(4))}" [5]
#guard check "when false {pick(#run missing(2))} else {pick(twice(4))}" [8]

end Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
