import P3SignedTests
import P3ReadOnlyCases

namespace Production.Standard.Packages.Signed
open PartC Flow
open Tests (substitute)
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

-- Every marker is an observable call. Swapping operands, evaluating
-- omitted endpoints, losing the alias or counting bytes changes output.
example : trial (limits "mark(1):") 60 450 =
    some (output [1,-2,6,4,0,23]) := by decide +kernel
example : trial (limits ":mark(-1)") 60 450 =
    some (output [-1,-2,6,4,6,23]) := by decide +kernel
example : trial (limits "mark(-4):mark(4)") 60 450 =
    some (output [-4,4,-2,6,3,6,23]) := by decide +kernel
example : trial (limits "mark(-5):mark(5)") 60 450 =
    some (output [-5,5,-2,6,5,0,23]) := by decide +kernel
example : trial equalEnds 60 450 =
    some (output [4,4,0,0,17]) := by decide +kernel

example : Stops.trap (limits "mark(-6):mark(4)") 60 450 =
    some (output [-6,4],("/p/main.thor",338,359),1) := by decide +kernel
example : Stops.trap (limits "mark(1):mark(6)") 60 450 =
    some (output [1,6],blame,1) := by decide +kernel
example : Stops.trap (substitute raw "row[2]" "row[5]") 60 450 =
    some (output [1,-1,-2,6,3],("/p/main.thor",436,442),1) := by decide +kernel
example : trial reversed 60 450 = none := by decide +kernel
example : Stops.trap reversed 60 1 = none := by decide +kernel
example : Stops.trap raw 60 450 = none := by decide +kernel
example : (visit (limits "1:2:3")).isNone := by decide +kernel
example : (visit (limits "false:2")).isNone := by decide +kernel
example : (visit (limits "1:9223372036854775808")).isNone := by decide +kernel

def w : Window := ⟨⟨37,5,16⟩,40,false,none⟩
open Calls (selectWindow)
example : selectWindow w .item [-5] = some ⟨⟨37,5,16⟩,8,false,none⟩ := by decide +kernel
example : selectWindow w .item [-1] = some ⟨⟨37,5,48⟩,8,false,none⟩ := by decide +kernel
example : selectWindow w .item [-9223372036854775808] = none := by decide +kernel
example : selectWindow w .item [9223372036854775807] = none := by decide +kernel
example : selectWindow w (.range true true) [5,5] =
    some ⟨⟨37,5,56⟩,0,false,none⟩ := by decide +kernel
example : selectWindow w (.range true true) [-2,2] = none := by decide +kernel
example : selectWindow w (.range true true) [0] = none := by decide +kernel
example : selectWindow {w with size := 0} .item [0] = none := by decide +kernel

example : Owned.fault (Owned.replaceUse "alias := #runtime(b[-1:1]); alias[-1] = 4") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : Owned.fault (Owned.replaceUse "alias :> #runtime(b[-1:1]); alias[-1] = 4") =
    some ("binding-slice",(295,304),[(248,249),(267,272)]) := by decide +kernel
example : Owned.fault (Owned.replaceUse "alias := #runtime(b[0:1]); alias[0] = 4") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : Owned.fault (Owned.replaceUse "alias :> #runtime(b[0:1]); alias[0] = 4") =
    some ("binding-slice",(294,302),[(248,249),(267,272)]) := by decide +kernel

end Production.Standard.Packages.Signed
