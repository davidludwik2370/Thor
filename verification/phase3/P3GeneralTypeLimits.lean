import P3GeneralTypeCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- The native tests assert each actual error and its source span.
-- The successful reference derivation must stay unavailable.
theorem wrongTypeSlots :
    [fieldChange wt_basic
       "    fmt.println(pick(int,4),pick(bool,true))"
       "    fmt.println(pick(x=7))",
     fieldChange wt_basic
       "    fmt.println(pick(int,4),pick(bool,true))"
       "    fmt.println(pick(T=int,x=5))",
     fieldChange wt_basic
       "    fmt.println(pick(int,4),pick(bool,true))"
       "    fmt.println(pick(int,true))",
     fieldChange wt_strings
       "    fmt.println(pass(string,\"echo\"))"
       "    x := 6\n    fmt.println(pass(bool,x))",
     fieldChange wt_strings
       "    fmt.println(pass(string,\"echo\"))"
       "    fmt.println(pass(Missing,2))",
     fieldChange wt_basic
       "pick :: fn($T: typeid, x: T) -> T { x }\nmain :: proc() {\n    fmt.println(pick(int,4),pick(bool,true))"
       "pick :: proc($T:typeid, $T:typeid, x:T)->T {return x}\nmain :: proc() {\n    fmt.println(pick(int,int,5))",
     fieldChange wt_strings
       "    fmt.println(pass(string,\"echo\"))"
       "    n := 3\n    fmt.println(pass(n,2))",
     fieldChange wt_basic
       "    fmt.println(pick(int,4),pick(bool,true))"
       "    fmt.println(pick(int,4,6))",
     fieldChange wt_pair
       "    x,y := pair(int,3,bool,false)"
       "    x,y:=pair(int,3,false)",
     fieldChange wt_unused
       "f :: proc($T:typeid, n:int)->int {return n+1}\nmain :: proc() {\n    fmt.println(f(bool,8),f(int,4))"
       "f :: proc($T:typeid)->int{return 4}\nmain :: proc() {\n    fmt.println(f())"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem wrongTypeBodies :
    [fieldChange wt_strings
       "    fmt.println(pass(string,\"echo\"))"
       "    fmt.println(pass(x=3,int))",
     fieldChange wt_staticmix
       "f :: proc($T:typeid,x:T,$N:int) -> T { when N == 2 {return x+x} else {return x} }\nmain :: proc() {\n    fmt.println(f(int,5,2),f(int,7,1))"
       "f :: proc($T:typeid,x:T,$N:int) -> T {return x}\nmain :: proc() {\n    n := 3\n    fmt.println(f(bool,true,n))",
     fieldChange wt_staticmix
       "f :: proc($T:typeid,x:T,$N:int) -> T { when N == 2 {return x+x} else {return x} }\nmain :: proc() {\n    fmt.println(f(int,5,2),f(int,7,1))"
       "f :: proc($T:typeid,x:T,$N:int) -> T {return x}\nmain :: proc() {\n    fmt.println(f(bool,true,false))",
     fieldChange wt_callback
       "    fmt.println(apply(int,7,inc))"
       "    fmt.println(apply(bool,false,inc))",
     fieldChange wt_condition
       "choose :: fn($T:typeid, x:T) -> T { when T != bool { return x+1 } else { return !x } }\nmain :: proc() {\n    fmt.println(choose(int,8),choose(bool,true))"
       "f :: proc($T:typeid,x:T)->T {when T == int {return x+1} else {return 42}}\nmain :: proc() {\n    fmt.println(f(int,4), f(bool,false))",
     fieldChange wt_strings
       "    fmt.println(pass(string,\"echo\"))"
       "    fmt.println(pass(int,x=7,x=5))",
     fieldChange wt_defaulted
       "twice :: fn($T:typeid, x:T, y:T = 2) -> T { x+y }\nmain :: proc() {\n    fmt.println(twice(int,3),twice(int,4,5))"
       "f :: proc($T:typeid,x:T = 2)->T {return x}\nmain :: proc() {\n    fmt.println(f(bool))",
     fieldChange wt_strings
       "pass :: proc($T: typeid, x: T) -> T { return x }\nmain :: proc() {\n    fmt.println(pass(string,\"echo\"))"
       "f :: fn($T:typeid,x:T)->T {return x}\nmain :: proc() {\n    fmt.println(f(string,\"A\"))",
     fieldChange wt_alias
       "    fmt.println(pick(Number,8),pick(int,5))"
       "    Number:=3\n    fmt.println(pick(Number,5))"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Reconstruct the declaration from a key independently of the call
-- router. Challenge slot order, site, payload, width and value tags.
private def witnessChecks : Option Bool := do
  let pair ← (← table host (input wt_pair .build)).lookup "pair"
  let f ← (← table host (input wt_flag .build)).lookup "offset"
  let a := ("$A", Value.mk "int" [] [])
  let b := ("$B", Value.mk "bool" [] [])
  let t := ("$T", Value.mk "int" [] [])
  let v ← Calls.encode (.number 4)
  let k := (f.head.key.1,[t,("N",v)])
  let valid ← pair.atKey (pair.head.key.1,[a,b])
  let known ← f.atKey k
  let concrete ← bindings known k
  let some (.exact (.whole 4)) := concrete.lookup "N" | return false
  let corrupt := (f.head.key.1,[t,("N",Value.mk "int" [] [])])
  return (valid.head.inputs.map (·.param.type) == [.base .int,.base .bool] &&
    valid.head.signature.results == [.base .int,.base .bool] &&
    (known.runtime.map (·.name)) == ["x"] && (concrete.lookup "$T").isNone &&
    (pair.atKey (pair.head.key.1,[b,a])).isNone &&
    (pair.atKey (pair.head.key.1,[a])).isNone &&
    (pair.atKey (pair.head.key.1,[a,a])).isNone &&
    (pair.atKey (pair.head.key.1,[a,b,b])).isNone &&
    (pair.atKey (pair.head.key.1,[("$A",Value.mk "int" [0] []),b])).isNone &&
    (pair.atKey (pair.head.key.1,[("$A",Value.mk "#scalar.i7" [] []),b])).isNone &&
    (pair.atKey (("other.thor",0,1),[a,b])).isNone &&
    (f.atKey (f.head.key.1,[t,("T",v)])).isNone &&
    (f.atKey (f.head.key.1,[("N",v),t])).isNone &&
    ((f.atKey corrupt).bind (bindings · corrupt)).isNone)

theorem onlyCanonicalKeys : witnessChecks = some true := by decide +kernel

-- Deliberately change the effect order, execute an argument twice,
-- swap the destination, conflate types or forget the static value.
theorem wrongTypeObservations :
    let agreesWith := fun fs out => confirm api requested host (input fs .build) 4800 = some (printed out)
    ¬agreesWith wt_labels ["3","2","32 47"] ∧
    ¬agreesWith wt_labels ["2","3","2","32 47"] ∧
    ¬agreesWith wt_labels ["2","3","23 47"] ∧
    ¬agreesWith wt_namedOrder ["2","5","7"] ∧
    ¬agreesWith wt_narrow ["true true true"] ∧
    ¬agreesWith wt_shape ["1 3"] ∧
    ¬agreesWith wt_flag ["3 3 3"] ∧
    ¬agreesWith wt_mixeddef ["6 8"] := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
