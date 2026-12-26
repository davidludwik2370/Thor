import P3GeneralBinary

namespace Production.Standard.General.Floating.Tests
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

-- Check both parities at the unit boundary and the subnormal boundary.
theorem ties :
    round (Rat.divInt (2^53+1) (2^53)) = some 1 ∧
    round (Rat.divInt (2^53+3) (2^53)) = some (Rat.divInt (2^51+1) (2^51)) ∧
    round (Rat.divInt 1 (2^1075)) = some 0 ∧
    round (Rat.divInt 3 (2^1075)) = some (Rat.divInt 1 (2^1073)) ∧
    round (Rat.divInt (2^52-1) (2^1074)) = some (Rat.divInt (2^52-1) (2^1074)) ∧
    round (Rat.divInt 1 (2^1022)) = some (Rat.divInt 1 (2^1022)) := by
  decide +kernel

theorem overflow :
    round (Rat.ofInt ((2^53-1)*2^971)) = some (Rat.ofInt ((2^53-1)*2^971)) ∧
    round (Rat.ofInt (2^1024-2^970)) = none ∧
    round (Rat.ofInt (2^1024)) = none := by decide +kernel

theorem displays :
    render 0 = some "0" ∧ (make 0 true).map Value.text = some "-0" ∧
    render (Rat.divInt (-7) 2) = some "-3.5" ∧
    render (Rat.divInt 1 10000) = some "0.0001" ∧
    render (Rat.divInt 1 100000) = some "1e-05" ∧
    render (Rat.divInt 1 3) = some "0.3333333333333333" ∧
    render (Rat.divInt 1 10) = some "0.1" ∧
    render 1000000 = some "1e+06" ∧
    render (Rat.divInt 1 (2^1074)) = some "5e-324" ∧
    render (Rat.ofInt ((2^53-1)*2^971)) = some "1.7976931348623157e+308" := by
  decide +kernel

-- The first integers missing from each format, with the two possible
-- tie directions, smallest positive subnormal and overflow midpoint.
theorem widths :
    round 2049 .half = some 2048 ∧ round 2051 .half = some 2052 ∧
    round 16777217 .single = some 16777216 ∧
    round 16777219 .single = some 16777220 ∧
    round 16777217 .double = some 16777217 ∧
    round (Rat.divInt 1 (2^25)) .half = some 0 ∧
    round (Rat.divInt 1 (2^24)) .half = some (Rat.divInt 1 (2^24)) ∧
    round (Rat.divInt 1 (2^150)) .single = some 0 ∧
    round (Rat.divInt 1 (2^149)) .single = some (Rat.divInt 1 (2^149)) ∧
    round 65504 .half = some 65504 ∧ round 65520 .half = none ∧
    round (Rat.ofInt (2^128-2^103)) .single = none ∧
    render (Rat.divInt 1 (2^24)) .half = some "6e-08" ∧
    render (Rat.divInt 1 (2^149)) .single = some "1e-45" := by
  decide +kernel

end Production.Standard.General.Floating.Tests
