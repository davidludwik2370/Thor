import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.ViewAccessCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def writer := "put::proc(x:[]int){x[0]=9}"
def ro := "read::proc(x:[]int)->int{return x[0]}"
def tail := "tail::proc(x:[]int)->[]int{return x[1:]}"
def locked := "tail::proc(#ro x:[]int)->[]int{return x[1:]}"
def protect := "tail::proc(x:[]int)->[]int{v:>x;return v[1:]}"
def both := "tail::proc(x:[]int)->([]int,int){return x[1:],x[0]}"
def a := "a:=[1,2,3];v:>a[:];"
def refuses (src body : String) := Optionals.restricted src (a ++ body)
def unresolved (src body : String) := Optionals.gap src (a ++ body)

#guard ok writer (a ++ "put(a[:]);if v[0]!=9 {spin()}")
#guard ok ro (a ++ "if read(v)!=1 {spin()}") "vet"
#guard ok "read::fn(x:[]int)->int{x[-1]}" (a ++ "if read(v)!=3 {spin()}") "run"
#guard refuses writer "put(v)"
#guard refuses "put::proc(#mut x:[]int){}" "put(v)"
#guard refuses "put::proc(#ro x:[]int){x[0]=9}" "put(a[:])"
#guard refuses "put::proc(x:[]int){y:=x}" "put(v)"
#guard refuses "put::fn(x:[]int)->int{x[0]=9;1}" "_=put(a[:])"
#guard unresolved "put::fn(x:[]int)->[]int{x[:]}" "_=put(a[:])"
#guard unresolved "put::proc()->[]int{x:=[2,3];return x[:]}" "_=put()"
#guard unresolved "put::proc(x:[3]int)->[]int{return x[:]}" "_=put(a)"
#guard ok tail (a ++ "w:=tail(a[:]);w[0]=6;if v[1]!=6 {spin()}") "run"
#guard ok tail (a ++ "tail(a[:])[0]=6;if v[1]!=6 {spin()}")
#guard ok tail (a ++ "w:>tail(v);tail(a[:])[0]=6;if w[0]!=6 {spin()}") "vet"
#guard refuses tail "tail(v)[0]=9"
#guard refuses tail "w:=tail(v)"
#guard refuses locked "tail(a[:])[0]=9"
#guard refuses protect "tail(a[:])[0]=9"
#guard ok locked (a ++ "w:>tail(a[:]);a[1]=9;if w[0]!=9 {spin()}")
#guard ok both (a ++ "_,n:=tail(v);n+=1;if n!=2 {spin()}")
#guard refuses both "w,_:=tail(v)"
#guard ok both (a ++ "w,n:=tail(a[:]);w[0]=n;if a[1]!=1 {spin()}")
#guard refuses both "w:=a[:];w,_=tail(v)"
#guard refuses (tail ++ "\n" ++ writer) "put(tail(v))"
#guard ok (tail ++ "\n" ++ writer) (a ++ "put(tail(a[:]));if a[1]!=9 {spin()}")
def trans := writer ++ "\nforward::proc(x:[]int){put(x[:])}\nouter::proc(y:[]int){forward(y[1:])}"
#guard refuses trans "outer(v)"
#guard ok trans (a ++ "outer(a[:]);if a[1]!=9 {spin()}")
#guard refuses (writer ++ "\nunused::proc(#ro v:[]int){put(v)}") "_=a"
def pack := "send::proc(x:[]int,y:[]int)->([]int,[]int){return y,x}"
#guard ok pack (a ++ "w,_:=send(v,a[:]);w[0]=8;if v[0]!=8 {spin()}")
#guard refuses pack "_,w:=send(v,a[:])"
#guard ok pack (a ++ "w,_:=send(y=a[:],x=v);w[0]=8;if v[0]!=8 {spin()}")
#guard refuses pack "_,w:=send(y=a[:],x=v)"
def named := "tail::proc(x:[]int)->(result:[]int){result=x[1:];return}"
#guard ok named (a ++ "w:=tail(a[:]);w[0]=8;if v[1]!=8 {spin()}")
#guard refuses named "w:=tail(v)"
def recurse := "r::proc(x:[]int,n:int)->[]int{if n==0 {return x};return r(x[1:],n-1)}"
#guard ok recurse (a ++ "w:>r(v,1);if w[0]!=2 {spin()}")
#guard refuses recurse "w:=r(v,1)"
#guard ok recurse (a ++ "w:=r(a[:],1);w[0]=4;if v[1]!=4 {spin()}")
def choose := "select::proc(x:[]int,y:[]int,n:int)->[]int{return switch n {case 0:x;case:y}}"
#guard ok choose (a ++ "w:>select(v,a[1:],1);if w[0]!=2 {spin()}")
#guard refuses choose "w:=select(a[1:],v,0)"
#guard refuses choose "w:=select(v,a[1:],1)"
#guard unresolved tail "w:=a[:];{b:=[4,5];w=tail(b[:])}"
#guard unresolved "f::proc(x:[]int)->[]int{a:=[1,2];if false {return a[:]};return x}" "_=f(a[:])"

-- Each modifier belongs to a single name even under a shared type.
def copy := "f::proc(#ro src,#mut dst:[]int){dst[0]=src[1]}"
#guard ok copy (a ++ "f(v,a[:]);if v[0]!=2 {spin()}")
#guard refuses copy "f(a[:],v)"
#guard ok "f::proc(#mut x,y:[]int){x[0]=y[2]}" (a ++ "f(a[:],v);if v[0]!=3 {spin()}")
#guard refuses "f::proc(#mut x,y:[]int){}" "f(v,a[:])"
#guard refuses "f::proc(x,#mut y:[]int){}" "f(a[:],v)"
#guard refuses "f::proc(#mut x,#mut y:[]int){}" "f(a[:],v)"
#guard refuses "f::proc(x,#ro y:[]int){y[0]=2}" "f(a[:],a[:])"
#guard ok "f::proc(#ro x,y:[]int){y[0]=x[2]}" (a ++ "f(v,a[:]);if a[0]!=3 {spin()}")
#guard refuses "f::proc(x,#ro y:int){}" "f(1,2)"
#guard refuses "f::proc(x,#mut y:int){}" "f(1,2)"

-- #mut constrains the call. A pure body still has only read access.
def demands := "read::fn(#mut x:[]int)->int{x[0]}"
def modify := "bad::fn(#mut x:[]int)->int{x[0]=4;x[0]}"
def recopy := "local::fn(#mut x:[]int)->int{a:=[5];copy(a[:],x);a[0]}"
#guard ok demands (a ++ "if read(a[:])!=1{spin()}")
#guard ok demands (a ++ "if read(a[:])!=1{spin()}") "run"
#guard ok demands (a ++ "if read(a[:])!=1{spin()}") "vet"
#guard ok recopy (a ++ "if local(a[:])!=1{spin()}")
#guard refuses demands "_=read(v)"
#guard refuses modify "_=bad(a[:])"
#guard refuses (demands ++ "\ntop::proc(y:[]int)->int{return read(y)}") "_=top(v)"
#guard ok (demands ++ "\ntop::proc(y:[]int)->int{return read(y)}") (a ++ "_=top(a[:])")


end Production.Standard.General.Source.Raw.Tests.ViewAccessCases
