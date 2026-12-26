import P3ContractTests
import P3OwnerCases

namespace Production.Standard.Packages.ContractExample
open Calibration (trial visit)
open Tests (substitute)
open Owned (fault)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def cleanup := substitute raw "release(moved)"
example : trial (cleanup "defer delete(moved)") 120 500 = some out := by decide +kernel
example : trial (cleanup "delete(moved)") 120 500 = some out := by decide +kernel
example : trial (substitute raw "fill(row)" "fill(row[:])") 120 500 = some out := by decide +kernel
example : trial (substitute raw "part :>" "part :=") 120 500 = some out := by decide +kernel
example : fault (cleanup "") =
    some ("contract-return-owned",(596,608),[]) := by decide +kernel
example : fault (cleanup "release(moved[:])") =
    some ("contract-check",(613,630),[]) := by decide +kernel
example : fault (cleanup "defer delete(moved)\n    release(moved)") =
    some ("contract-check",(619,632),[]) := by decide +kernel
example : fault (substitute raw "row := make_row()" "row ~:= make_row()") =
    some ("contract-check",(502,505),[]) := by decide +kernel
example : fault (cleanup "release(moved)\n    fmt.println(row[0])") =
    some ("contract-check",(644,647),[(596,608)]) := by decide +kernel
example : fault (cleanup "release(moved)\n    fmt.println(moved[0])") =
    some ("contract-check",(644,649),[(613,627)]) := by decide +kernel

-- The callee's promises are checked without assuming the caller uses the result.
example : fault (substitute raw "delete(xs)" "") =
    some ("contract-consume",(423,435),[(454,456)]) := by decide +kernel
example : fault (substitute raw "return xs }\n\n@(contract={.consume" "return xs[:] }\n\n@(contract={.consume") =
    some ("contract-take",(333,342),[(376,378)]) := by decide +kernel
example : fault (substitute raw "return make([]int, 3)" "a := make([]int, 3); return a[:]") =
    some ("contract-return-owned",(111,122),[]) := by decide +kernel
example : fault (substitute raw "return xs }\n    return" "return make([]int, 2) }\n    return") =
    some ("contract-return-view",(287,301),[]) := by decide +kernel

-- Never silently ignore a malformed, duplicate or unresolved clause.
example : (visit (substitute raw ".write(xs)" ".write(other)")).isNone := by decide +kernel
example : (visit (substitute raw ".write(xs)" ".write(xs), .read(xs)")).isNone := by decide +kernel
example : (visit (substitute raw ".write(xs)" ".write(xs) if bad")).isNone := by decide +kernel
example : (visit (substitute raw ".write(xs)" ".unknown(xs)")).isNone := by decide +kernel
example : (visit (substitute raw ".return_view(xs)" ".return_view(missing)")).isNone := by decide +kernel

end Production.Standard.Packages.ContractExample
