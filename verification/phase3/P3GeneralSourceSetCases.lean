import P3GeneralSourceSets
import P3GeneralSourceGatherCases
import P3GeneralGatherCases

namespace Production.Standard.General.Source.Raw.Tests.SetCases
open Raw.Sets GatherCases
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000

def select (expr : String) (params := "a,b:set[int]") : Option Action := do
  let ⟨c,env,t⟩ ← inside (GatherCases.sample expr params)
  return (← Sets.read c env t).action

def update (stmt : String) (params := "b:set[int]") : Option Action := do
  let ⟨c,env,t⟩ ← scope ("sample::proc(" ++ params ++ ")->(a:set[int]){" ++ stmt ++ "}")
  return (← Sets.read c env t).action

#guard select "set[int]{1,2,2}" == some .literal
#guard select "set[string]{}" == some .literal
#guard select "set[int]{1,x}" "x:int" == some .literal
#guard select "set[int]{1,false}" == none
#guard select "set[int]{1=2}" == none
#guard select "set[string]{x}" "x:int" == none
#guard select "set[int]{i for i in 0..<3}" == none
#guard select "a|b" == some (.combine .union false)
#guard select "(a & b)" == some (.combine .intersection false)
#guard select "a-b" == some (.combine .difference false)
#guard select "a~b" == some (.combine .symmetric false)
#guard select "a==b" == some (.equals false)
#guard select "a!=b" == some (.equals true)
#guard select "1 in a" == some (.contains false)
#guard select "1 not_in a" == some (.contains true)
#guard select "x in a" "a:set[string],x:string" == some (.contains false)
#guard select "a|b" "a:set[int],b:set[string]" == none
#guard select "a|b" "a,b:int" == none
#guard select "a==b" "a:set[int],b:set[uint]" == none
#guard select "a+b" == none
#guard select "a|1" == none
#guard select "a in b" == none
#guard select "false in b" == none
#guard select "1 in a" "a:[]int" == none
#guard update "a+=1" == some (.change false)
#guard update "a-=1" == some (.change true)
#guard update "a-=b" == some (.combine .difference true)
#guard update "a-=a" == some (.combine .difference true)
#guard update "a|=b" == some (.combine .union true)
#guard update "a&=b" == some (.combine .intersection true)
#guard update "a~=a" == some (.combine .symmetric true)
#guard update "a+=b" == none
#guard update "a-=false" == none
#guard update "a|=7" == none
#guard update "a&=7" == none
#guard update "a~=7" == none
#guard update "a-=b" "b:set[string]" == none
#guard update "b+=1" == none
#guard update "b|=a" == none
#guard update "a=b" == none

open Gather.Tests
-- Equal text from different allocations. Neither deduplication nor
-- insertion into a different set may invent a fresh string owner.
def stored := Sets.literal sameText [a,b]
#guard stored.map refs == [refs a]
#guard (change sameText false stored b).map refs == [refs a]
#guard (change sameText true stored b).isEmpty
#guard (change (fun _ _ => false) true stored b).map refs == [refs a]
#guard (change (fun _ _ => false) false stored b).map refs == [refs a,refs b]
#guard stored.map (fun v => v.epoch 0) == [some 7]
#guard stored.map (fun v => v.stored.authority []) == [none]
#guard stored.map (fun v => v.stored.authority [.backing]) == [some mark]

def selfOp (op : Table.Op) :=
  Table.Native.apply ⟨sameText,false⟩ stored stored true op
#guard (selfOp .union).map refs == [refs a]
#guard (selfOp .intersection).map refs == [refs a]
#guard (selfOp .difference).isEmpty
#guard (selfOp .symmetric).isEmpty

-- Missing native set storage and indirect call plans must not
-- produce a selected action on the strength of the syntax alone.
#guard update "p^-=a" "p:^set[int]" == none
#guard update "p^+=1" "p:^set[int]" == none
#guard update "p^|=a" "p:^set[string]" == none
#guard select "x in b()" "x:int,b:proc()->set[int]" == none
#guard select "set[string]{s,s}" "s:string" == some .literal
#guard select "x in xs" "x:int,xs:map[int]int" == none
#guard update "a-=b" "b:int" == some (.change true)
#guard update "a~=a" "b:int" == some (.combine .symmetric true)


end Production.Standard.General.Source.Raw.Tests.SetCases
