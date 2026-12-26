import P3PlaceTests

namespace Production.Standard.Packages.Places
open PartC Flow
open Tests (substitute)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000

def picks (s : String) := substitute raw
  "row[mark(-2)], view[mark(0)], row[mark(2)] = mark(row[2]), mark(7), mark(row[1])" s
def fields (s : String) := substitute raw
  "box.pair.left, box.pair.right, box.tag = box.tag, box.pair.left, box.pair.right" s

-- Whole-record and subrecord replacement, both orders of overlapping
-- writes and a mixed operand stack with the captured address in the middle.
example : trial (fields "box, box.pair.left = Box{Pair{11, 12}, 13}, box.tag") 100 600 =
    some (output [-2,0,2,6,7,5,7,5,3,12,13,1,32]) := by decide +kernel
example : trial (fields "box.pair, box.pair.left = Pair{8,9}, 10") 100 600 =
    some (output [-2,0,2,6,7,5,7,5,10,9,3,1,32]) := by decide +kernel
example : trial (fields "box.pair.left, box.pair = 10, Pair{8,9}") 100 600 =
    some (output [-2,0,2,6,7,5,7,5,8,9,3,1,32]) := by decide +kernel
example : trial (fields "box.pair.left, row[0], box.tag = row[1], box.pair.right, box.pair.left") 100 600 =
    some (output [-2,0,2,6,7,5,7,5,7,2,1,1,32]) := by decide +kernel

-- Effects on discarded operands still occur. A computed base runs
-- before its own index, before the next address and before the values.
example : trial (picks "_, view[mark(0)], _ = mark(17), mark(23), mark(27)") 100 600 =
    some (output [0,17,23,27,23,6,3,1,2,1,32]) := by decide +kernel
example : trial (picks "row[mark(1):][mark(-1)], row[mark(-2)] = mark(9), mark(18)") 100 600 =
    some (output [1,-1,-2,9,18,18,9,3,1,2,1,32]) := by decide +kernel
def rebound := substitute raw "i, row[i] = 1, 32"
  "other ~:= make([]int, 3)\n    cur := row\n    cur, cur[mark(0)] = other, mark(32)\n    fmt.println(cur[0])"
example : trial rebound 100 600 =
    some (output [-2,0,2,6,7,5,7,5,3,1,2,0,32,0,0,32]) := by decide +kernel

example : refusal (substitute raw "view :=" "view :>") 100 =
    some ⟨"check","binding-slice",blame,[("/p/main.thor",251,255)]⟩ := by decide +kernel
example : refusal (substitute raw "i := 0" "i :> 0") 100 =
    some ⟨"check","binding-immutable",("/p/main.thor",618,619),[("/p/main.thor",607,608)]⟩ := by decide +kernel
example : trial fixed 100 600 = none := by decide +kernel
example : trial off 100 600 = none := by decide +kernel
example : (visit (fields "box.pair.wrong = 4")).isNone := by decide +kernel
example : (visit (fields "box.pair.left, box.tag = 1")).isNone := by decide +kernel
example : (visit (picks "view[false], _ = 1, 2")).isNone := by decide +kernel
example : (visit (picks "row[0], view[1] = true, 2")).isNone := by decide +kernel
example : (visit (picks "view[1:], row[0] = view, 2")).isNone := by decide +kernel
example : Calls.Parallel.arrange [true,false] [1,2] = none := by decide +kernel
example : Calls.Parallel.arrange [false,true,false] [1] = none := by decide +kernel
example : Calls.coordinated [frozen 450 464,frozen 435 448] = false := by decide +kernel
example : Calls.coordinated [frozen 435 448,frozen 447 457] = false := by decide +kernel

end Production.Standard.Packages.Places
