import P3OwnerTests
import P3SeriesProofs

namespace Production.Standard.Packages.SeriesCases
open PartC Flow
open Calibration (visit trial)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000

def lines (xs : List String) : List Effect :=
  xs.map fun s => .io "stdout" (ThorFrontResolve.spelling s ++ [10])

def raw := include_str "fixtures/series/main.thor"
def reductions := include_str "fixtures/reductions/main.thor"
def output := lines ["4","-3","4","1","-6","2","8","8","[2, 8, 8]","16",
  "[8, -6, 8, 2]","[4, -3, 4, 1]"]
def reduced := lines ["true","false","-1","2","false","3","-4","true",
  "true","true","-9223372036854775808","0"]

theorem effects : trial raw 250 1000 = some output := by decide +kernel
theorem identities : trial reductions 250 1000 = some reduced := by decide +kernel

def program (body : String) :=
  "package main\nimport * \"thor:basic\"\nmain :: proc() { " ++ body ++ " }\n"

def stale := program "x := make([]int, 1); y := x; delete(x); print(sum(y))"
def sites : List Site := [(43,107),(57,71),(52,53),(73,74),(81,90),(98,104)].map
  (fun (a,b) => ("/p/main.thor",a,b))
theorem firstRead : Owned.path stale 100 120 = some sites := by decide +kernel

-- No dereference at length zero and no callback until a value exists.
example : trial (program "x ~:= make([]int, 2); y ~:= sorted(x[:0]); print(y)") 80 120 =
    some (lines ["[]"]) := by decide +kernel
example : trial (program "x ~:= make([]int, 2); y ~:= filter(x[:0], nil); print(y)") 80 120 =
    some (lines ["[]"]) := by decide +kernel
example : trial (program "x ~:= make([]int, 2); print(and(true, false)); print(or(true,false)); print(sum(x))")
    80 120 = some (lines ["false","true","0"]) := by decide +kernel

-- A wrong type, missing formal or unsupported option cannot silently
-- turn into a default library operation.
def outside := ["sum()", "sum(true)", "or(0)", "and(false, 1)", "sorted(x, nil)",
  "sorted(vals=x)", "filter(x)", "filter(x, true)", "fmap(vals=x, vals=x)",
  "fmap(func=nil, x)", "sum(x, x)"]

example : outside.all (fun call =>
    (visit (program ("x ~:= make([]int, 1); print(" ++ call ++ ")"))).isNone) = true :=
  by decide +kernel

end Production.Standard.Packages.SeriesCases
