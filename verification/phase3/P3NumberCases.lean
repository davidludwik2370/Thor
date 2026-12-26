import P3NumberRuntime
import P3MapTrace
import P3DefinitionCases
import P3BlockTests
import P3PackageCases
import P3CalibrationCases

namespace Production.Standard.Numbers.Tests
open PartC Reviewed Reviewed.Coverage
open RequestTests (host)
open Packages.Tests (substitute)
open Packages.Calibration (loaded single store)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

inductive Example where
  | whole | fraction | large | scopedValues | operators

def file : Example → String
  | .whole => include_str "fixtures/numbers/whole.thor"
  | .fraction => include_str "fixtures/numbers/fraction.thor"
  | .large => include_str "fixtures/numbers/large.thor"
  | .scopedValues => include_str "fixtures/numbers/scoped.thor"
  | .operators => include_str "fixtures/numbers/operators.thor"

def lines : Example → List String
  | .whole => ["40 11 10"]
  | .fraction => ["27/8 7 12"]
  | .large => ["123456789012345678901234567890000000000000000000000 1267650600228229401496703205376",
      "-2 -1 -2"]
  | .scopedValues => ["5 2/3 5/1 0"]
  | .operators => ["1 -5 -8 -6 6 -4 -14","2 -1 -1 512","-3/2 1/2 1/1 -2/7"]

def output (e : Example) : List Effect :=
  (lines e).map fun line => .io "stdout" (ThorFrontResolve.spelling (line ++ "\n"))

def source (s : String) := recognize host (single s)
def program (e : Example) := (source (file e)).getD []

theorem numbers (e : Example) :
    loaded (file e) ∧ coreProbe (store (file e)) host (single (file e)) 1 = some .remainder ∧
      Workers.recognize host (single (file e)) = none ∧
      source (file e) = some (program e) ∧ complete (program e) = true ∧
      Coverage.Tests.classify (file e) 1 = some .numbers := by
  cases e <;> decide +kernel

def expect (e : Example) : Flow.Answer :=
  ⟨output e,.returned [],(Blocks.Tests.initialHeap []).shared⟩

def begin (ops : List Op) : Flow.Config (machine ops) := (Blocks.Tests.initialHeap [], {todo := ops})

theorem replay (e : Example) :
    Flow.play (m := machine (program e)) (fun _ => 0) 80 (begin (program e)) =
      some (expect e) := by
  cases e <;> decide +kernel

theorem possible (e : Example) :
    (Flow.runtime (runtime (program e)) []).may (Flow.initial [] [])
      (.finite (output e) (.returned []) (Blocks.Tests.initialHeap []).shared) :=
  ⟨begin (program e),rfl,Or.inl
    (Flow.played (m := machine (program e)) (fun _ => 0) (replay e))⟩

def changed (e : Example) (fromText toText : String) :=
  source (substitute (file e) fromText toText)

example : (changed .whole "a *= 2" "a = Rational(3, 2)").isNone := by decide +kernel
example : (changed .whole "a *= 2" "a = Integer(1) ** -1").isNone := by decide +kernel
example : (changed .fraction "Rational(-2, -3)" "Rational(2, 0)").isNone := by decide +kernel
example : (changed .fraction "x = Rational(-2, -3) ** -3" "x.numerator = Integer(9)").isNone :=
  by decide +kernel
example : (changed .large "Integer(-7) / 3" "Integer(-7) / 0").isNone := by decide +kernel
example : (changed .scopedValues "a += 3" "x = Rational(1, 2)").isNone := by decide +kernel
example : (changed .whole "a, b =" "a, a =").isNone := by decide +kernel
example : (changed .whole "delete(c)" "").isNone := by decide +kernel
example : (changed .whole "delete(c)" "delete(b)").isNone := by decide +kernel
example : (changed .whole "c := a" "c := #run Integer(a)").isNone := by decide +kernel
example : (changed .whole "thor:basic" "other:basic").isNone := by decide +kernel

end Production.Standard.Numbers.Tests
