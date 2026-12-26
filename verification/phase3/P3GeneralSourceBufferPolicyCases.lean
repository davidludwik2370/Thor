import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.BufferPolicyCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def missing (sourceText : String) (body := "") := Optionals.gap sourceText body
def charges := "work::proc(){v~:=make([]int,1)}"
def simple := "@(no_alloc) work::proc(){a:=[1,2];v:=a[:];v[0]=5}"
#guard ok simple "work()"
#guard Optionals.charged ("@(no_alloc) " ++ charges) "work()"
#guard Optionals.charged "@(no_alloc) work::proc(){a:=make([]int,1);delete(a)}" "work()"
#guard Optionals.charged (charges ++ "\n@(no_alloc) raw::proc(){work()}") "raw()"
#guard Optionals.charged "@(no_alloc) work::proc(){if false {a~:=make([]int,1)}}" "work()"
#guard ok "@(no_alloc) work::proc(){when false {a~:=make([]int,1)}}" "work()"
#guard ok "@(no_alloc) work::proc(){a:=[1,2];b:=[3,4];copy(a[:],b[:])}" "work()"
#guard ok "@(no_alloc) work::proc(){make(1,2)}
make::proc(x,y:int){}" "work()"
#guard Optionals.charged "w::proc(v:[]int){v[0]=1}
@(no_alloc) run::proc(){w(make([]int,2))}" "run()"
#guard Optionals.restricted "grow::proc(x:[]int,y:[]int){copy(x,y)}" "v~:>make([]int,2);a:=[1,2];grow(v,a[:])"
#guard ok "grow::proc(x:[]int,y:[]int){copy(x,y)}" "v~:>make([]int,2);a:=[1,2];grow(a[:],v)"
#guard missing "drop::proc(v:[]int){delete(v)}
forward::proc(v:[]int){drop(v)}" "v~:=make([]int,2);forward(v)"
#guard ok "drop::proc(v:[]int){delete(v)}
forward::proc(v:[]int){drop(v)}" "v:=make([]int,2);forward(v)"
#guard missing "r::proc(v:[]int)->[]int{return v}
wrap::proc(v:[]int)->[]int{return r(v)}
bad::proc()->[]int{v~:=make([]int,2);return wrap(v)}"
#guard missing "bad::proc(v:[]int){x~:=v}"
#guard missing "bad::proc(v:[]int){x~:=v[:]}"
#guard missing "bad::proc(b:bool,v:[]int){x~:=switch b {case true:make([]int,2);case:v}}"
#guard ok "good::proc(b:bool){x~:=switch b {case true:make([]int,2);case:make([]int,3)}}" "good(false)"
def pureSource := "total::fn(n:int)->int{v~:=make([]int,n);v[0]=40;v[1]=2;v[0]+v[1]}"
#guard Jobs.out (Optionals.sample pureSource "if total(2)!=42 {spin()}") == Jobs.expected [42]
#guard Jobs.out (Optionals.sample pureSource "if (#run total(2))!=42 {spin()}" "run") == Jobs.expected [42]
#guard ok pureSource "n:=2;if total(n)!=42 {spin()}" "vet"
#guard missing "bad::fn()->int{v:=make([]int,1);1}"
#guard missing "bad::fn(a:[]int)->int{delete(a);1}"
#guard Optionals.restricted "bad::fn(a:[]int)->int{v~:=make([]int,1);copy(a,v);1}" ""
#guard missing "leak::proc()->int{v:=make([]int,1);return 1}
bad::fn()->int{leak()}"
#guard ok "read::fn(a:[]int)->int{v~:=make([]int,1);copy(v,a);v[0]}" "a:=[8,9];if read(a[:])!=8 {spin()}"
def early := "compute::proc()->int{a:=make([]int,3);defer delete(a);a[0]=40;a[2]=2;return a[0]+a[2]}"
#guard Jobs.out (Optionals.sample early "if (#run compute())!=42 {spin()}") == Jobs.expected [42]

end Production.Standard.General.Source.Raw.Tests.BufferPolicyCases
