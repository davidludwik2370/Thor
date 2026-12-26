import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.GrowthPolicyCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def fixedHeader := "a~:>make([dynamic]int,1,3);"
def ordinary := "a~:=make([dynamic]int,2);"
def unresolved (s : String) := Optionals.gap "" s
def header (s : String) := ok "" (fixedHeader ++ s)

-- A dynamic header and an immutable slice have separate permissions.
#guard header "a[0]=11;v:=a[:];v[0]+=3;b:=a;append(&b,8);if a[0]!=14 || len(a)!=1 || b[1]!=8 {spin()}"
#guard header "a[0]=11;if a[0]!=11 {spin()}"
#guard header "v:=a[:];v[0]=5;if a[0]!=5 {spin()}"
#guard header "for &x in a {x=2};if a[0]!=2 {spin()}"
#guard ok "" (ordinary ++ "b:>a;b[0]=4;if a[0]!=4 {spin()}")
#guard restricted "" (fixedHeader ++ "append(&a,2)") "binding-immutable"
#guard restricted "" (fixedHeader ++ "clear(&a)") "binding-immutable"
#guard restricted "" (fixedHeader ++ "resize(&a,2)") "binding-immutable"
#guard restricted "" (fixedHeader ++ "reserve(&a,3)") "binding-immutable"
#guard restricted "" (fixedHeader ++ "v:=pop(&a)") "binding-immutable"
#guard (Jobs.error (Optionals.sample "" (fixedHeader ++ "a=make([dynamic]int)"))).map Cause.rule ==
    some "binding-immutable"
#guard (Jobs.error (Optionals.sample "" (fixedHeader ++ "v:>a[:];v[0]=1"))).map Cause.rule ==
    some "binding-immutable"
#guard restricted "" (ordinary ++ "v:>a[:];for &x in v {x=1}")
#guard unresolved (ordinary ++ "delete(a)")
#guard unresolved (ordinary ++ "v:=a;delete(v)")
#guard unresolved (ordinary ++ "a=make([dynamic]int,1)")
#guard unresolved (ordinary ++ "v~:=a")
#guard unresolved (ordinary ++ "v~:=a[:]")
#guard unresolved "v:[]int;{a~:=make([dynamic]int,3);v=a[:]}"
#guard unresolved "a~:=make([dynamic]int,1,2,3)"
#guard unresolved "a~:=make([dynamic]int,false)"
#guard unresolved (ordinary ++ "append(a,2)")
#guard unresolved (ordinary ++ "append(&a,true)")
#guard unresolved (ordinary ++ "append(&a,..1)")
#guard unresolved (ordinary ++ "v:=[2,3];append(&a,v[:])")
#guard unresolved (ordinary ++ "reserve(&a)")
#guard unresolved (ordinary ++ "resize(&a,2,3)")
#guard unresolved (ordinary ++ "x:=pop(a)")
#guard unresolved (ordinary ++ "clear(a)")
#guard unresolved (ordinary ++ "x:=cap(a,a)")
#guard unresolved (ordinary ++ "x:=len(a,a)")
#guard Optionals.gap "escape::proc()->[]int{a~:=make([dynamic]int,2);return a[1:]}" ""
#guard Optionals.gap "escape::proc()->[dynamic]int{a~:=make([dynamic]int,2);return a}" ""
#guard Optionals.gap "t::proc(a:[dynamic]int)->[]int{return a[:]}
escape::proc()->[]int{a~:=make([dynamic]int,2);return t(a)}" ""
#guard Optionals.gap "f::proc(a:[dynamic]int){append(&a,3)}" (ordinary ++ "f(a)")
#guard Optionals.restricted "f::fn(a:[dynamic]int)->int{a[0]=2;1}" ""
#guard Optionals.charged "@(no_alloc) f::proc(){a~:=make([dynamic]int,2)}" "f()"
#guard Optionals.charged "@(no_alloc) f::proc(){a:[dynamic]int;append(&a,3)}" "f()"
#guard Optionals.charged "@(no_alloc) f::proc(){a:[dynamic]int;reserve(&a,10)}" "f()"
#guard Optionals.charged "@(no_alloc) f::proc(){a:[dynamic]int;resize(&a,1)}" "f()"
#guard ok "@(no_alloc) f::proc(){a:[dynamic]int;clear(&a);if len(a)!=0 {spin()}}" "f()"
#guard Jobs.out (Optionals.sample "compute::proc()->int{a~:=make([dynamic]int);append(&a,40,2);return a[0]+a[1]}"
  "if (#run compute())!=42 {spin()}") == Jobs.expected [42]

end Production.Standard.General.Source.Raw.Tests.GrowthPolicyCases
