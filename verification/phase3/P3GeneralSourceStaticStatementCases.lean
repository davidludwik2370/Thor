import P3GeneralSourceSwitchValueCases

namespace Production.Standard.General.Source.Raw.Tests.StaticStatement
open ValueSwitch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

-- One branch contributes to the surrounding statement list. Its
-- ordinary bindings, constants and defers retain the enclosing scope.
#guard run "#switch 2 {case 1:x:=4;case:x:=42};if x!=42 {spin()}" == Jobs.expected []
#guard run "#switch {case true:x:=42;case:x:=1};x+=1;if x!=43 {spin()}" == Jobs.expected []
#guard run "#switch true {case false:x:>4;case true:x:>42};if x!=42 {spin()}" == Jobs.expected []
#guard run "n::2; #switch n {case 1,2:x::42;case:x::unknown};#assert(x==42)" == Jobs.expected []
#guard run "#switch {case false:missing()};x:=42;if x!=42 {spin()}" == Jobs.expected []
#guard run "#switch {case: x::42}; #assert(x==42)" == Jobs.expected []
#guard run "#switch 2 {case: missing();case 1..<2:spin();case >= 2:x:=42};if x!=42 {spin()}" == Jobs.expected []
#guard run "#switch 2 {case 2, absent():twice(5);case missing():spin();case:twice(2)}" == Jobs.expected [10]
#guard run "#switch 2 {case <= 2:twice(5);case >= 2:spin();case:twice(2)}" == Jobs.expected [10]
#guard run "#switch 1 {case 1:#switch 2 {case 2:x:=42;case:y:=absent};case:missing()};if x!=42 {spin()}" ==
  Jobs.expected []
#guard run "when true {#switch true {case true:when true {v::42}}};#assert(v==42)" == Jobs.expected []
#guard run "#switch false {case true:#switch missing {case:spin()};case:x:=42};if x!=42 {spin()}" ==
  Jobs.expected []
#guard run "q:=0; { #switch {case true: defer q+=1}; if q!=0 {spin()} };if q!=1 {spin()}" ==
  Jobs.expected []
#guard run "q:=0; #switch {case true: {x:=1;q=x}};x:=41;if q+x!=42 {spin()}" == Jobs.expected []
#guard run "q:=0;for q<4 {q+=1;#switch 1 {case 1:break;case:spin()}};if q!=1 {spin()}" ==
  Jobs.expected []
#guard run "q:=0;for q<4 {q+=1;#switch 1 {case 1:continue};spin()};if q!=4 {spin()}" ==
  Jobs.expected []
#guard run "q:=0;switch 1 {case 1:#switch {case true:break};q=1};if q!=0 {spin()}" == Jobs.expected []
#guard run "#switch 2 {case 1:twice(0);case:twice(1);twice(2)};twice(3)" == Jobs.expected [2,4,6]
#guard run "#switch 2 {case: return;case 1:spin()};spin()" == Jobs.expected []
#guard run "#switch {case false: #assert(false);case: #assert(true)}" == Jobs.expected []

-- Substitution selects the surrounding lexical frame. Re-entry into
-- an ordinary nested block must still shadow the selected declaration.
#guard run "n::2;{n::1;#switch n {case 1:y::42;case:y::0};#assert(y==42)};#assert(n==2)" == Jobs.expected []
#guard run "#switch 2 {case 2:n::42};#switch n {case 42:x:=1;case:x:=0};if x!=1 {spin()}" == Jobs.expected []
#guard run "#switch 1 {case 1:v:=7}; #switch 2 {case 2:v+=35}; if v!=42 {spin()}" == Jobs.expected []
#guard run "n::#switch 3 {case 3:2;case:1};#switch n {case 2:a:=42;case:a:=0};if a!=42 {spin()}" ==
  Jobs.expected []
#guard run "#switch 2 {case 1: x:=1; case 2: x:=2};{x:=42;if x!=42 {spin()}};if x!=2 {spin()}" ==
  Jobs.expected []
#guard (Jobs.error (Jobs.body "#switch {case true:x:>1}; #switch {case true:x=3}")).any (·.rule == "binding-immutable")
#guard unavailable "#switch 1 {case 1:x:=42};#assert(x==42)"
#guard unavailable "#switch 1 {case 1: #switch missing {case:twice(7)}}"
#guard unavailable "#switch 1 {case 1:missing();case:twice(2)}"

def f := "f :: proc(n:int)->int { #switch 1 {case 1:return n;case:missing()} }"
#guard Jobs.out (program f "if f(42)!=42 {spin()}" "run") == Jobs.expected []
#guard Jobs.out (program f "if #run f(42)!=42 {spin()}" "vet") == Jobs.expected [42]

#guard (Jobs.error (Jobs.body "#switch {case true:x:>1};x=2")).any (·.rule == "binding-immutable")
#guard unavailable "#switch {case true: {x:=1}};x=2"
#guard unavailable "#switch {case false: x:=1};x=2"
#guard unavailable "#switch {case true: missing()}"
#guard unavailable "#switch {case missing(): x:=1;case:x:=2}"
#guard unavailable "#switch missing {case: x:=1}"
#guard unavailable "#switch {case: x:=1; case:x:=2}"
#guard unavailable "#switch 1 {case 1:fallthrough;case:twice(1)}"
#guard unavailable "#switch {case true:break}"
#guard unavailable "#switch {case true:continue}"
#guard unavailable "b:=true; #switch {case b:twice(1)}"
#guard unavailable "x:=1; #switch {case true:x:=2}"
#guard unavailable "#switch {case true:x::1};x::2"

end Production.Standard.General.Source.Raw.Tests.StaticStatement
