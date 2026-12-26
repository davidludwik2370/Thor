import P3PlaceTests

namespace Production.Standard.Packages.Places
open PartC Flow
open Tests (substitute)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000

def swap := include_str "fixtures/places-scope.thor"
def change (s : String) := substitute swap "a, b = b, a" s
def explicitCleanup := substitute (substitute swap
    "a ~:= make([]int, 2)" "a := make([]int, 2)\n    defer delete(a)")
    "b ~:= make([]int, 2)" "b := make([]int, 2)\n    defer delete(b)"
def conflict (i j : Nat) : Cause :=
  ⟨"check","scope-owner",("/p/main.thor",i,j),[("/p/main.thor",88,89)]⟩
theorem scopedConflict : refusal swap 100 = some (conflict 135 146) := by decide +kernel
example : refusal (change "if true { a, b = b, a }") 100 =
    some (conflict 145 156) := by decide +kernel
example : refusal (change "alias := b\n    a, b = alias, a") 100 =
    some (conflict 150 165) := by decide +kernel
example : refusal (change "a = b") 100 = some (conflict 135 140) := by decide +kernel
example : refusal (change "a, _ = b, a[0]") 100 = some (conflict 135 149) := by decide +kernel
example : trial swap 100 600 = none := by decide +kernel

-- Swapping the *values* inside the two scoped allocations is legal.
-- Ordinary deferred cleanup reads the two headers after a swap.
example : trial (change "a[0], b[1] = b[1], a[0]") 100 600 =
    some (output [0]) := by decide +kernel
example : trial explicitCleanup 100 600 = some (output [93]) := by decide +kernel
example : trial (substitute explicitCleanup "a, b = b, a" "a, b = b, b") 100 600 =
    none := by decide +kernel

def inputWrite := include_str "fixtures/places-input.thor"
example : refusal inputWrite 100 =
    some ⟨"check","fn-input",("/p/main.thor",66,93),[]⟩ := by decide +kernel

def staged := include_str "fixtures/places-stage.thor"
def hostRecords : Option Stage.Values := do
  let graph ← visit staged
  let w ← Stage.replay 100 (Stage.schedule graph.code)
  return w.values

-- Check the host witness itself. The same two output lines would
-- result if the ordinary policy had precomputed the second call.
theorem oneHost : hostRecords = some [(("main","/p/main.thor",145,159),.number 32)] :=
  by decide +kernel
theorem twoStages : trial staged 100 600 = some (output [32,54]) := by decide +kernel
def permission := substitute (include_str "fixtures/permissions/main.thor")
    "dst[0] = src[0] + 3" "dst[0], dst[1] = src[0]+3, 1"
example : trial permission 100 600 = some (output [3]) := by decide +kernel
-- A direct and a propagated error require a richer diagnostic group.
example : (visit (substitute permission "dst[0], dst[1]" "dst[0], src[1]")).isNone :=
  by decide +kernel

-- The reviewed compiler still declines this body at the statement.
-- Do not change the independent judgment to copy that limitation.
def contracted := substitute (include_str "fixtures/contracts/main.thor")
    "xs[2] = 42" "xs[0], xs[2] = 7, 42"
theorem twoWrites : trial contracted 100 600 = some (output [42]) := by decide +kernel
example : trial (substitute contracted "xs[0], xs[2] = 7, 42" "xs[0] = 7; xs[2] = 42") 100 600 =
    some (output [42]) := by decide +kernel
example : refusal (substitute contracted ".write(xs)" ".read(xs)") 100 =
    some ⟨"check","contract-read",("/p/main.thor",127,136),[("/p/main.thor",165,170)]⟩ :=
  by decide +kernel

end Production.Standard.Packages.Places
