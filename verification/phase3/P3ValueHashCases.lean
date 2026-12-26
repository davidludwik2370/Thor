import P3ActiveSource
import P3PackageCases
import P3CalibrationCases

namespace Production.Standard.ValueHash.Tests
open PartC Reviewed Reviewed.Coverage
open RequestTests (host)
open Packages.Tests (substitute)
open Packages.Calibration (loaded single store)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

inductive Example where
  | text | bytes | direct

def file : Example → String
  | .text => include_str "fixtures/value_hash/text.thor"
  | .bytes => include_str "fixtures/value_hash/bytes.thor"
  | .direct => include_str "fixtures/value_hash/direct.thor"

def expected : Example → List String
  | .text => ["11831194018420276491 14695981039346656037\n","6208927799098176170\n"]
  | .bytes => ["15657387632538499263 15657387632538499263\n",
      "775192014602372663 12638352127299873646\n"]
  | .direct => ["17249556772767078167 17249556772767078167 true\n"]

def source (s : String) := recognize host (single s)
def program (e : Example) := (source (file e)).getD []

theorem examples (e : Example) :
    loaded (file e) ∧ probe (store (file e)) host (single (file e)) 1 = some .remainder ∧
    source (file e) = some (program e) ∧
    Extension.classify Extension.active (store (file e)) host (single (file e)) 1 = some .added ∧
    (program e).map Prod.snd = expected e := by
  cases e <;> decide +kernel

theorem outputs (e : Example) (args stdin) :
    (Flow.runtime (run (program e)) []).must (Flow.initial args stdin)
      (.finite ((expected e).map (fun t => .io "stdout" (ThorFrontResolve.spelling t)))
        (.returned []) (start (program e) stdin).1.shared) := by
  rw [← (examples e).2.2.2.2, List.map_map]
  exact required _ _ _

def changed (e : Example) (fromText toText : String) :=
  source (substitute (file e) fromText toText)

example : (changed .bytes "255" "256").isNone := by decide +kernel
example : (changed .direct "19)" "18446744073709551616)").isNone := by decide +kernel
example : (changed .direct "hashing.try_hash" "basic.hash").isNone := by decide +kernel
example : (changed .direct "b, err" "b, b").isNone := by decide +kernel
example : (changed .direct "err == .None" "a == .None").isNone := by decide +kernel
example : (changed .text "algorithm=.FNV64a" "algorithm=.XXH64").isNone := by decide +kernel
example : (changed .text ", algorithm=.FNV64a" "").isNone := by decide +kernel
example : (changed .text "thor:basic" "elsewhere:basic").isNone := by decide +kernel
example : (changed .text "seed=7" "7").isNone := by decide +kernel
example : (changed .direct "hashing" "basic").isNone := by decide +kernel

end Production.Standard.ValueHash.Tests
