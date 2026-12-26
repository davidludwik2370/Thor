import P3Stops
import P3PlaceProofs

namespace Production.Standard.Packages.Trips
open PartC Flow Calls
open Calibration (trial diagnoses visit)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def sample (decls line : String) := "package main\n" ++ decls ++ "\nmain :: proc() { " ++ line ++ " }\n"
def site (p : Nat × Nat) : Site := ("/p/main.thor",p)
def fixture (line : String) := sample "import \"core:fmt\"" line
def rangeBad := fixture "for i:int in 1..<4 { if i==2 { i=5 }; fmt.println(i) }"
def indexBad := fixture "row ~:= make([]int,3); for v,(i:i8) in row { i = 6; fmt.println(v+int(i)) }"
def mixed := fixture "row ~:= make([]int,3); for v,(i:i8) in row { fmt.println(v+i) }"
def edges := sample "import \"core:fmt\"\nmark :: proc(x:int)->int { fmt.println(x); return x }" "for i:int in -2..<0 do fmt.println(i); last:=2; for j:int in 1..=last { fmt.println(j); last=0 }; for i:int in mark(4)..=mark(7) { if i==5 do break; fmt.println(i) }; for j:int in 9223372036854775806..=9223372036854775807 { fmt.println(j); if j<0 do break }; for k:int in 1..=2 { k:=42; fmt.println(k) }"
def over (action : String) := fixture ("row ~:= make([]int,129); for _,(i:i8) in row { if int(i)==127 { fmt.println(int(i)); " ++ action ++ " } }")

def raw := include_str "fixtures/iteration/main.thor"
def output (xs : List (BitVec 64)) := xs.map Blocks.newline
def out := output [1,3,11,3,3,13,4,6,24,6,25,6,9,8,31,32,40,47,42,50,51]
theorem delivered : trial raw 240 1000 = some out := by decide +kernel
theorem reachesMax : trial edges 240 1000 =
    some (output [-2,-1,1,4,7,4,7,9223372036854775806,9223372036854775807,42,42]) := by decide +kernel

def fixed : Cause := ⟨"check","binding-immutable",site (93,94),[site (78,79)]⟩
def native : Cause := ⟨"check","loop-typed",site (79,80),[]⟩
theorem readOnly : diagnoses indexBad = some [fixed] := by decide +kernel
theorem byRange : diagnoses rangeBad = some [native] := by decide +kernel
-- No derivation by implicitly treating i8 as int.
example : (visit mixed).isNone = true := by decide +kernel
example : (visit (sample "" "break")).isNone = true := by decide +kernel
example : trial (fixture "row ~:= make([]int,2); for v,(j:u16) in row[1:1] { fmt.println(v+int(j)) }")
    120 200 = some [] := by decide +kernel
example : trial (fixture "row ~:= make([]int,3); for v,(i:int) in row { i:=2; v:=9; fmt.println(v+i) }")
    120 400 = some (output [11,11,11]) := by decide +kernel
example : trial (fixture "for i:int in 0..=1 { x := 0; for x<2 { x=x+1; if x==1 do continue;fmt.println(i+x) } }")
    120 400 = some (output [2,3]) := by decide +kernel
def sum := sample "import \"core:fmt\"\nf :: fn(n: int) -> int { total := 0; for i:int in 0..=n { total = total+i }; return total }" "fmt.println(#run f(4))"
theorem staged : trial sum 240 500 = some (output [10]) := by decide +kernel

def switching (action : String) := fixture
  ("for i:int in 1..=3 { switch i { case 2: row ~:= make([]int,2); row[1]=i; if row[1]==2 { " ++
    action ++ " }; fmt.println(99); case: fmt.println(i) }; fmt.println(i+10) }")
theorem breaksSwitch : trial (switching "break") 240 700 =
    some (output [1,11,12,3,13]) := by decide +kernel
theorem continuesLoop : trial (switching "continue") 240 700 =
    some (output [1,11,3,13]) := by decide +kernel

def indexTypes := ["int","uint","i8","u8","i16","u16","i32","u32","i64","u64"]
def sequence := sample "import \"core:fmt\""
  ("row ~:= make([]int,2); row[1]=7; " ++ String.intercalate "; " (indexTypes.map fun ty =>
     "for v,(i:" ++ ty ++ ") in row { fmt.println(v+" ++
       (if ty == "int" then "i" else "int(i)") ++ ") }"))
theorem allWidths : trial sequence 200 1600 = some (output (List.replicate 10 [0,8]).flatten) := by
  decide +kernel

end Production.Standard.Packages.Trips
