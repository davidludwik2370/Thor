import P3GeneralSourceStartupCases

namespace Production.Standard.General.Source.Raw.Tests.Initialization
open PartC Startup RequestTests Request InitialData StartupCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def reports (src : String) (cmd := "run") (flags : List String := []) :
    Option (List (Nat × Nat)) := do
  let z ← Jobs.sample (files (src ++ "\nmain::proc(){}") cmd "" "" flags)
  let .invalid c cs := z.leaf | none
  let causes := c::cs
  guard (causes.all fun e => e.phase == "check" && e.rule == "program-odin" &&
    e.location.1 == "/p/main.thor" && e.related.isEmpty)
  return causes.map (·.location.2)

-- A multiple-result switch is a value pack. A call with the same
-- result types in the same position cannot stand in for the switch.
def unpackCall := "a,b:=pair()\npair::proc \"contextless\"()->(int,int){return 1,2}"
#guard reports "x,y:=1" == some [(18,19)]
#guard reports "x,y:=1" "build" == some [(18,19)]
#guard reports "x,y:=1" "vet" == some [(18,19)]
#guard reports "x,y,z:=1,2" == some [(20,21)]
#guard reports "x,y:=42" == some [(18,20)]
#guard reports "x:=1,2" == some [(19,20),(16,17)]
#guard reports "x:=1,2  // hello" == some [(29,30),(16,17)]
#guard reports "x,y:=1,2,3" == some [(23,24),(18,19)]
#guard reports "x,y:=1\na,b:=2" == some [(18,19),(25,26)]
#guard reports "x:=x\nz,w:=1" == some [(23,24)]
#guard reports "when false {x,y:=1}" == some [(30,31)]
#guard reports "when true {x:=2} else {x,y:=1}" == some [(41,42)]
#guard reports unpackCall == some [(18,24)]
#guard reports ("when false {a,b:=pair()}\n" ++ unpackCall) == some [(30,36),(43,49)]
#guard reports "x,y:=switch{case true:1,2;case:3,4}" == none
#guard reports "x,y:=#switch{case true:1,2;case:3,4}" == none
#guard reports "x,y: int" == none
#guard reports "x,y:=1,2" == none

def arityFirst := "x,y:=1\nv:=#run add(2)\nadd::fn(n:int)->int{n+1}"
#guard reports arityFirst == some [(18,19)]
#guard (Jobs.sample (files (arityFirst ++ "\nmain::proc(){}"))).any (·.calls.isEmpty)

-- The expanded execution graph can have cycles even when the direct
-- declaration graph admits every type. The zero value is observable.
def viaCalls := "x:=f()+1
f::proc \"contextless\"()->int{return y}
y:=g()+10
g::proc \"contextless\"()->int{return x}"
#guard full viaCalls "x!=1||y!=11" == Jobs.expected []
#guard full viaCalls "y!=11" "build" == Jobs.expected []
#guard full viaCalls "y!=11" "vet" == Jobs.expected []
#guard full "x:=y+1\ny:=g()+10\ng::proc \"contextless\"()->int{return x}"
  "x!=1||y!=11" == Jobs.expected []
#guard full "y:=g()+10\ng::proc \"contextless\"()->int{return x}\nx:=y+1"
  "x!=11||y!=10" == Jobs.expected []
#guard full (viaCalls ++ "\nz:=x+y") "z!=12" == Jobs.expected []
#guard full "x:=f()+1
f::proc \"contextless\"()->int{return y}
y:=g()+10
g::proc \"contextless\"()->int{return z}
z:=h()+100
h::proc \"contextless\"()->int{return x}" "x!=1||y!=111||z!=101" == Jobs.expected []
-- x has two outstanding dependencies. y and z have only one.
#guard full "x:=f()+1
f::proc \"contextless\"()->int{return y+z}
y:=g()+10
g::proc \"contextless\"()->int{return x}
z:=h()+100
h::proc \"contextless\"()->int{return x}" "x!=11||y!=10||z!=111" == Jobs.expected []

-- Reaching x must keep y's observable writes, even when y follows x
-- in the final order. No live root means neither write takes place.
def traced := "trace:int
x:=f()+1
f::proc \"contextless\"()->int{trace=trace*10+1;return y}
y:=g()+10
g::proc \"contextless\"()->int{trace=trace*10+2;return x}"
#guard full traced "x!=1||trace!=12" == Jobs.expected []
#guard full traced "trace!=0" == Jobs.expected []
#guard missing "x:int=y\ny:int=x\nmain::proc(){}"
#guard missing "x:int=x\nmain::proc(){}"
#guard missing "x:int=y\ny:int=z\nz:int=x\nmain::proc(){}"

-- A copy cycle is illegal even with written types or no live reader.
-- Its diagnosis must exclude incoming tails and must follow source order.
#guard reports "x:=x" == some [(13,14)]
#guard reports "x:int=x" "vet" == some [(13,14)]
#guard reports "x:=y\ny:=x" == some [(13,14),(18,19)]
#guard reports "x,y:=y,x" == some [(13,14),(15,16)]
#guard reports "a:int=b\nb:int=a" "build" == some [(13,14),(21,22)]
#guard reports "lead:=x\nx:=y\ny:=x" == some [(21,22),(26,27)]
#guard reports "x:=z\ny:=x\nz:=y" == some [(13,14),(18,19),(23,24)]
#guard reports "x:=z\ny:=z\nz:=x" == some [(13,14),(23,24)]
#guard reports "x:=x\ny:=1\nz:=z" == some [(13,14),(23,24)]
#guard reports "x:=x when true else 3" == some [(13,14)]
#guard full "x:=x when false else 2" "x!=2" == Jobs.expected []
#guard full "when false {a:=a}\nx:=2" "x!=2" == Jobs.expected []
#guard full "x:=f()+1\nf::proc \"contextless\"()->int{return x}" "x!=1" == Jobs.expected []

def implicitContext := "x:=f()\nf::proc()->int{return 1}"
#guard reports implicitContext == some [(16,19)]
#guard reports implicitContext "build" == some [(16,19)]
#guard reports implicitContext "vet" == some [(16,19)]
#guard reports "x:=g(1)+g(2)\ng::proc(n:int)->int{return n}" == some [(16,20),(21,25)]
#guard reports "x:=one(two())\none::proc(v:int)->int{return v}\ntwo::proc()->int{return 2}" ==
  some [(16,26),(20,25)]
#guard reports "x:=one() if false else 1\none::proc()->int{return 2}" == some [(16,21)]
#guard full "x:=one() when false else 1\none::proc()->int{return 2}" "x!=1" == Jobs.expected []
def twiceDecl := "\ntwice::fn(n:int)->int{2*n}"
#guard reports ("x:=twice(21)" ++ twiceDecl) "build" ["-debug"] == some [(16,25)]
#guard reports ("x:=twice(21)" ++ twiceDecl) "vet" Jobs.required == some [(16,25)]
#guard reports ("x:=#runtime twice(21)" ++ twiceDecl) == some [(25,34)]
#guard reports ("a:=1\nx:=twice(a)" ++ twiceDecl) == some [(21,29)]
#guard full "x:=#run twice(21)" "x!=42" "build" ["-debug"] == Jobs.expected [42]
#guard full "x:=twice(21)" "x!=42" == Jobs.expected [42]

-- Discarding the presence bit requires the optional signature marker.
def optional := "x:=foo()\nfoo::proc \"contextless\"()->(v:int,ok:bool) #optional_ok {return 42,true}"
#guard reports "x:=pair()\npair::proc \"contextless\"()->(int,int){return 1,2}" == some [(16,22)]
#guard reports "x:=foo()\nfoo::proc \"contextless\"(){}" == some [(16,21)]
#guard reports optional == none
#guard reports "a:int=true" == some [(19,23)]
#guard reports "a,b:int=2,false" == some [(23,28)]
#guard reports "a:bool=1" == some [(20,21)]
#guard reports "a:string=1" == some [(22,23)]
#guard reports "a:int=\"no\"" == some [(19,23)]
#guard full "a:int=1" "a!=1" == Jobs.expected []
#guard full "a:bool=false" "a" == Jobs.expected []
#guard (Jobs.sample (files "x:=absent()\nmain::proc(){}")).isNone


end Production.Standard.General.Source.Raw.Tests.Initialization
