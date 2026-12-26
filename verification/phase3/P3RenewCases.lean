import P3RenewTests

namespace Production.Standard.Packages.Renew
open Tests (substitute)
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def variant (x y : String) := substitute raw x y
def scope := substitute (variant "row :=" "row ~:=") "    defer delete(row)\n" ""
def fast := substitute (variant "old := row" "delete(row)") "    delete(old)\n" ""
def factory := substitute (variant "value ::" "make_row :: fn() -> []int { return make([]int, 1) }\nvalue ::")
    "row = make([]int, 1)" "row = make_row()"
def nested := variant "    delete(old)" "    if n > 0 { defer delete(old) } else { delete(old) }"
def fresh := variant "    delete(old)\n" ""
def short := variant "i < n" "i < n && row[0] < 3"
def stale := variant "row[0] = row[0]" "row[0] = old[0]"
def twice := variant "if i == 3 { return" "if i == 3 { defer delete(old); return"

example : trial scope 40 500 = some out := by decide +kernel
example : trial fast 40 500 = some out := by decide +kernel
example : trial factory 40 500 = some out := by decide +kernel
example : trial nested 40 500 = some out := by decide +kernel
example : trial short 40 500 =
    some [Blocks.newline 0,Blocks.newline 3,Blocks.newline 3] := by decide +kernel
-- No immediate debt credit for a deferred operation. A replacement
-- with no cleanup of the old owner, reads of the retired alias and
-- double release must not obtain a derivation through this reader.
example : (visit fresh).isNone := by decide +kernel
example : (visit stale).isNone := by decide +kernel
example : (visit twice).isNone := by decide +kernel
example : (visit (variant "row = make([]int, 1)" "row = old[:]")).isNone := by decide +kernel
example : (visit (variant "for i < n {" "for i < n { delete(row);")).isNone := by decide +kernel
example : (visit (variant "for i < n {" "for i < n { defer delete(row);")).isNone := by decide +kernel
example : (visit (variant "for i < n {" "for i < n { another ~:= make([]int, 1);")).isNone := by decide +kernel
example : trial raw 40 1 = none := by decide +kernel

end Production.Standard.Packages.Renew
