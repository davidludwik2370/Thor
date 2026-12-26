import P3PackageCases

namespace Production.Standard.Packages.Tests
open Calls.Tests (prints)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 55000000

-- The two constants are evaluated in the imported package, with a
-- forward dependency. A change to N affects ordinary runtime output
-- even if the entry bytes and all other dependencies are unchanged.
def inputs (n : String) :=
  arithmetic ++ "\nCODE :: \"x\" * N\nNUMS :: [1] ++ [2]\nN :: " ++ n ++ "\n"

def extended :=
  substitute raw "answer(5)" "answer(len(calc.NUMS ++ [3]) + len(calc.CODE))"

def selectedNames := substitute
  (substitute (substitute extended "calc.NUMS" "NUMS") "calc.CODE" "CODE")
  "answer, twice" "answer, twice, CODE, NUMS"

example : edit extended [] (inputs "2") = prints 21 := by decide +kernel
example : edit extended [] (inputs "3") = prints 23 := by decide +kernel
example : edit selectedNames [] (inputs "2") = prints 21 := by decide +kernel

end Production.Standard.Packages.Tests
