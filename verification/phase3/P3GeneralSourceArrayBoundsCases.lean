import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.ArrayBounds
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

-- Deliberately change only the indexed file. The caller's file
-- and the operation that supplies the argument do not set the policy.
def mixed (marker := "") (cmd := "run") (flags : List String := []) : Input :=
  files ("import c \"calc\"\n" ++ Jobs.helpers ++
    "main::proc(){v:=[2]int{3,9};i:=-1;if c.get(v,i)!=9 {spin()}}") cmd
    ("package calc" ++ marker ++ "\nget::proc(a:[2]int,i:int)->int{return a[i]}\n") "" flags
def marker := " /*odin-bounds*/"
def failureAt (marker : String) : Site × String :=
  let start := ("package calc" ++ marker ++ "\nget::proc(a:[2]int,i:int)->int{return ").utf8ByteSize
  (("/p/calc/math.thor",start,start+4),"bounds")
#guard Jobs.out (mixed "") == Jobs.expected []
#guard Jobs.out (mixed "\n/*odin-bounds*/") == Jobs.expected []
#guard Jobs.out (mixed " /*odin-bounds */") == Jobs.expected []
#guard crashed (mixed marker) == some (failureAt marker)
#guard crashed (mixed marker "build") == some (failureAt marker)
#guard crashed (mixed marker "vet") == some (failureAt marker)
#guard crashed (mixed "" "run" ["--odin-compatible"]) == some (failureAt "")
#guard crashed (mixed "" "build" ["--odin-compatible"]) == some (failureAt "")
#guard crashed (mixed "" "vet" ["--odin-compatible"]) == some (failureAt "")

def dynamic (decl index : String) (flags : List String := []) :=
  Optionals.sample "" (decl ++ ";x:=" ++ index) "run" flags
def atIndex (decl index : String) : Site × String :=
  (whereAt ("\nmain :: proc() {" ++ decl ++ ";x:=") index,"bounds")
def trapAt (decl index : String) :=
  crashed (dynamic decl index) == some (atIndex decl index)
#guard trapAt "a:=[1,2];i:=-3" "a[i]"
#guard trapAt "a:=[1,2];i:=2" "a[i]"
#guard trapAt "a:[0]int;i:=0" "a[i]"
#guard trapAt "a:=[4,5];i:u64=18446744073709551615" "a[i]"
#guard trapAt "a:=[4,5];i:u128=18446744073709551616" "a[i]"
#guard trapAt "a:=[4,5];i:i128=-18446744073709551616" "a[i]"
#guard crashed (dynamic "a:=[1,2];i:=-3" "a[i]" ["-disable-assert"]) ==
  some (atIndex "a:=[1,2];i:=-3" "a[i]")
#guard Jobs.out (dynamic "a:=[1,2];i:=-2" "a[i]" ["-disable-assert","-no-bounds-check","-o:speed"]) ==
  Jobs.expected []
#guard Slot.offset 2 true (-1) == none
#guard Slot.offset 2 false (-1) == some 1
#guard Slot.offset 0 false (-1) == none
#guard Slot.offset 2 false (-2) == some 0
#guard Slot.offset 2 false (-3) == none
#guard Slot.offset 2 false (2^64) == none

-- The first failing operand identifies order. In particular the tail
-- of a membership literal runs even if the first element would match.
def failsFirst (before use after : String) :=
  let rhs := before ++ use ++ after
  crashed (Optionals.sample "" rhs) == some (whereAt ("\nmain :: proc() {" ++ before) use,"bounds")
#guard failsFirst "a:=[1,2];i:=9;if 1 in [1," "a[i]" "] {spin()}"
#guard failsFirst "a:=[1,2];i:=9;if " "a[i]" " in [a[i],1] {spin()}"
#guard failsFirst "a:=[1,2];i:=9;b:=[" "a[i]" ",a[i]]"
#guard failsFirst "a:=[1,2];i:=9;" "a[i]" "=a[i]"
#guard failsFirst "a:=[1,2];i:=9;" "a[i]" "=switch 1 {case 1:break;case:5}"
#guard failsFirst "a:[2][2]int;i:=9;x:=" "a[i]" "[a[i][0]]"
#guard failsFirst "a:=[1,2];i:=9;for v in [0," "a[i]" "] {break}"
#guard Jobs.out (Optionals.sample "" "a:=[1,2];i:=9;if len([a[i]])!=1 {spin()}") == Jobs.expected []

end Production.Standard.General.Source.Raw.Tests.ArrayBounds
