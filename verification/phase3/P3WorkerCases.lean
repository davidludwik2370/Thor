import P3DefinitionCases
import P3MapTrace
import P3BlockTests
import P3PackageCases
import P3CalibrationCases

namespace Production.Standard.Workers.Tests
open PartC Reviewed Reviewed.Coverage
open Reviewed.Tests (prepared ask)
open RequestTests (host)
open Packages.Tests (substitute)
open Packages.Calibration (loaded single store)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

inductive Example where
  | ranges | readers | owner | endpoint

def file : Example → String
  | .ranges => include_str "fixtures/workers/ranges.thor"
  | .readers => include_str "fixtures/workers/readers.thor"
  | .owner => include_str "fixtures/workers/owner.thor"
  | .endpoint => include_str "fixtures/workers/endpoint.thor"

def output : Example → List Effect
  | .ranges => [Blocks.newline 2, Blocks.newline 2]
  | .readers => [Blocks.newline 0]
  | .owner => [Blocks.newline 3]
  | .endpoint => [Blocks.newline 1]

def source (s : String) := recognize host (single s)
def program (e : Example) := (source (file e)).getD ⟨0,("",0,0),[]⟩

theorem worker (e : Example) :
    loaded (file e) ∧ coreProbe (store (file e)) host (single (file e)) 1 = some .remainder ∧
      source (file e) = some (program e) ∧ Coverage.Tests.classify (file e) 1 = some .worker := by
  cases e <;> decide +kernel

def expect (e : Example) : Flow.Answer :=
  ⟨output e,.returned [],(Blocks.Tests.initialHeap []).shared⟩

inductive Order where
  | delayed | inlineFirst | early

def schedule (order : Order) : Stage → Nat
  | .setup => 0
  | .active s => match order with
    | .delayed => 0
    | .early => s.remote.length
    | .inlineFirst => match s.todo with
      | .launch .. :: _ => s.remote.length + 1
      | _ => 0

def begin (p : Program) : Flow.Config (machine p) := (Blocks.Tests.initialHeap [],.setup)

theorem replay (e : Example) (order : Order) :
    Flow.play (m := machine (program e)) (schedule order) 160 (begin (program e)) =
      some (expect e) := by
  cases e <;> cases order <;> decide +kernel

theorem possible (e : Example) (order : Order) :
    (Flow.runtime (runtime (program e)) []).may (Flow.initial [] [])
      (.finite (output e) (.returned []) (Blocks.Tests.initialHeap []).shared) :=
  ⟨begin (program e),rfl,Or.inl
    (Flow.played (m := machine (program e)) (schedule order) (replay e order))⟩

def changed (e : Example) (fromText toText : String) :=
  source (substitute (file e) fromText toText)

-- Failure to read a program leaves it for the remaining rules. It
-- does not constitute a verdict or a proof of a particular diagnostic.
example : (changed .ranges "a, 2, 5" "a, 1, 5").isNone := by decide +kernel
example : (changed .ranges "w.wait(left)" "w.wait(right)").isNone := by decide +kernel
example : (changed .ranges "w.wait(left)" "").isNone := by decide +kernel
example : (changed .ranges "w.wait(right)" "fmt.println(a[0])").isNone := by decide +kernel
example : (changed .readers "_ = xs[i]" "xs[i] = xs[i] + 1").isNone := by decide +kernel
example : (changed .readers "defer delete(a)" "delete(a)").isNone := by decide +kernel
example : (changed .readers "w.wait(two)" "delete(a)").isNone := by decide +kernel
example : (changed .owner "w.join(send)" "w.join(left)").isNone := by decide +kernel
example : (changed .owner "delete(b)" "delete(a)").isNone := by decide +kernel
example : (changed .owner "w.wait(next)" "w.wait(send)").isNone := by decide +kernel
example : (changed .owner "w.write(b" "w.write(a").isNone := by decide +kernel
example : (changed .endpoint "w.wait(k)" "defer w.wait(k)").isNone := by decide +kernel
example : (changed .endpoint "thor:workers" "local:workers").isNone := by decide +kernel
example : (changed .endpoint "bump)" "other)").isNone := by decide +kernel
example : (changed .ranges "w.wait(left)" "defer w.wait(left)").isNone := by decide +kernel

def deferAround (before release : String) :=
  substitute (substitute (file .owner) before (release ++ "\n    " ++ before)) "    delete(b)\n" ""

example : (source (deferAround "send :=" "defer delete(a)")).isNone := by decide +kernel
example : (source (deferAround "next :=" "defer delete(b)")).isSome := by decide +kernel

def stop (s : Option Program) (choice : Nat) : Option Stop := do
  let p ← s
  let result ← Flow.play (m := machine p) (fun _ => choice) 160 (begin p)
  return result.result

def trap (s : Option Stop) (why : String) : Bool :=
  match s with
  | some (.trapped _ note) => note == why
  | _ => false

example : trap (stop (source (file .owner)) 2) "cannot allocate a worker" := by decide +kernel
example : trap (stop (source (file .ranges)) 1) "cannot allocate worker jobs" := by decide +kernel
example : trap (stop (changed .ranges "a, 3, bump" "a, 0, bump") 0)
    "workers.partition needs a positive count" := by decide +kernel
example : trap (stop (changed .owner "a, 0, bump" "a, 6, bump") 0)
    "workers.split_write cut outside slice" := by decide +kernel
example : trap (stop (changed .endpoint "5, 5, bump" "5, 6, bump") 0)
    "workers.write_range outside slice" := by decide +kernel

end Production.Standard.Workers.Tests
