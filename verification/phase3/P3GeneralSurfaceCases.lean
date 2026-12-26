import P3GeneralSurface
import P3ProjectReplay
import P3GeneralReferenceCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open Resolved.Core.Tests (starts out)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000

def front := include_str "fixtures/linked-recursion/main.thor"
def helper := include_str "fixtures/linked-recursion/total.thor"
def recursive : Files := [("main.thor",front),("total.thor",helper)]

def loaded (fs : Files) (a : ThorShipPlan.Action) :=
  decide (ThorShipReads.run (Physical.effective (ask fs a)) (Origins.prepare host
    (Origins.request (ask fs a))) = some (input fs a))

def openMain (fs : Files) := project api requested host (input fs .build)

def execution (fs : Files) : Option Flow.Answer := do
  let p ← openMain fs
  let q ← starts p.project
  Flow.finish 480 q

theorem recursiveOutput :
    modes.all (loaded recursive) ∧ execution recursive = some out ∧
    execution [("aa.thor",helper),("main.thor",front)] = some out := by
  decide +kernel

theorem commandResult {a} (ok : a ∈ modes) (rest : Flow.Source) :
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask recursive a) = some ((input recursive a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite out.output out.result out.shared) ∧
      Vetting.Safe b.memory := by
  have entry : Production.Scope.Entry Reviewed.Tests.installed host
      (ask recursive a) (input recursive a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp recursiveOutput.1 _ ok),
     store _ _,by simp [input,recursive],trivial⟩
  have canon : Reviewed.canonical (input recursive a) = input recursive .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  have run : confirm api requested host (Reviewed.canonical (input recursive a)) 480 =
      some out := by
    rw [canon]
    decide +kernel
  obtain ⟨m,_,same,witness,safe⟩ := duties entry run rest
  exact ⟨_,same,witness,safe⟩

def mainWith (arg : String) : Files :=
  [("main.thor","package main\nimport \"core:fmt\"\nmain :: proc() {\n" ++
    "fmt.println(total(" ++ arg ++ "))\nfmt.println(total(0))\n}\n"),("total.thor",helper)]

def joined := include_str "fixtures/source-composition/main.thor"

theorem locals :
    confirm api requested host (input [("main.thor",joined)] .build) 480 =
      some (Resolved.Core.Tests.expected [16,4,0,1]) := by decide +kernel

theorem changed :
    (openMain [("main.thor",front)]).isSome = false ∧
    (openMain (recursive ++ [("copy.thor",helper)])).isSome = false ∧
    (openMain (mainWith "false")).isSome = false ∧
    execution (mainWith "3") = some (Resolved.Core.Tests.expected [1,2,3,6,0]) ∧
    execution (mainWith "3") ≠ some out := by
  decide +kernel

def withBody (code : String) : Files :=
  [("main.thor",Reviewed.Coverage.Tests.exampleFile code)]

theorem incompleteCases :
    (openMain (withBody "x := x; fmt.println(x)")).isSome = false ∧
    (openMain (withBody "x :> 7; x = 8; fmt.println(x)")).isSome = false ∧
    (openMain (withBody "x := true ? 3 : false; fmt.println(x)")).isSome = false ∧
    (openMain (withBody "x := false && 1; fmt.println(9)")).isSome = false ∧
    (openMain (withBody "x := true || 1; fmt.println(9)")).isSome = false ∧
    (openMain (withBody "fmt.println(9223372036854775808)")).isSome = false ∧
    (openMain (withBody "fmt.println(9223372036854775807 + 1)")).isSome = false ∧
    (openMain recursive).isSome ∧
    (confirm api requested host (input recursive .build) 1).isSome = false := by
  decide +kernel

open Reviewed.Coverage.Tests (fraction)

def printed (texts : List String) : Flow.Answer :=
  ⟨texts.map fun s => Effect.io "stdout" (ThorFrontResolve.spelling (s ++ "\n")),
    .returned [],Literal.initial⟩

def numbers := include_str "fixtures/native-number/main.thor"
def more := ["999999","1e+06","0.0001","1e-05","1.2345678901234567","9.007199254740992e+15","1.25"]

theorem decimalOutput :
    confirm api requested host (input [("main.thor",numbers)] .build) 480 =
      some (printed (["3.5"] ++ more ++ ["0.1"] ++ more)) ∧
    execution (withBody "x :> -3.5; fmt.println(x)") = some (printed ["-3.5"]) ∧
    execution (withBody "fmt.println(2.5e-4)") = some (printed ["0.00025"]) ∧
    (openMain (withBody "fmt.println(1.0e9999)")).isSome = false ∧
    (openMain (withBody "fmt.println(true ? 0.5 : false)")).isSome = false := by
  decide +kernel

-- The older reader alone delegates this input. Both orders of
-- composition now select a plan. Also check what that plan means.
theorem fractional {a} (ordinary : a ∈ modes) (rest : Flow.Source) :
    let old := Extension.active
    let added := reader api requested
    let x := Reviewed.Tests.ask fraction a
    let i := Reviewed.Tests.prepared fraction a
    Extension.FixedBy (Extension.next old added) Reviewed.Tests.installed host x ∧
    Extension.FixedBy (Extension.next added old) Reviewed.Tests.installed host x ∧
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo added rest)
        host x = some (i.settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite (printed ["3.5"]).output (.returned []) Literal.initial) ∧
      Vetting.Safe b.memory := by
  have e := Reviewed.Coverage.Tests.mains ordinary (s := fraction) (by simp)
  have miss := (Extension.missingBy e).mp (Extension.stillOpen ordinary trivial)
  have canon : Reviewed.canonical (Reviewed.Tests.prepared fraction a) =
      input (withBody "fmt.println(3.5)") .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl|rfl|rfl <;> rfl
  have run : confirm api requested host (Reviewed.canonical (Reviewed.Tests.prepared fraction a))
      100 = some (printed ["3.5"]) := by rw [canon]; decide +kernel
  obtain ⟨m,found,same,witness,safe⟩ := duties e run rest
  refine ⟨?_,?_,_,same,witness,safe⟩
  · apply Classical.byContradiction
    intro no
    have h := ((Extension.missingBy e).mp no).2
    simp [Extension.next,miss.2,reader,found] at h
  · apply Classical.byContradiction
    intro no
    have h := ((Extension.missingBy e).mp no).2
    simp [Extension.next,reader,found] at h

def constants := include_str "fixtures/constant-expressions/main.thor"
def common := ["0.3","7","16","-0","9223372036854775807","-9223372036854775808"]

theorem arithmetic :
    execution [("main.thor",constants)] =
      some (printed (common ++ ["0.4","1"] ++ common ++ ["-0","1"])) ∧
    execution (withBody "fmt.println(3.5 + 1.25)") = some (printed ["4.75"]) ∧
    execution (withBody "fmt.println(1.0e+100 + 1.0 - 1.0e+100)") = some (printed ["1"]) ∧
    execution (withBody "fmt.println(-0.0 - -0.0)") = some (printed ["0"]) ∧
    execution (withBody "fmt.println(-0.0 + -0.0)") = some (printed ["-0"]) ∧
    execution (withBody "fmt.println(!(3 < 1) ? 11 : 12)") = some (printed ["11"]) := by
  decide +kernel

theorem invalidExpressions :
    (openMain (withBody "fmt.println(-9223372036854775809)")).isSome = false ∧
    (openMain (withBody "fmt.println(true + 1)")).isSome = false ∧
    (openMain (withBody "fmt.println(0.1 * false)")).isSome = false ∧
    (openMain (withBody "fmt.println(-(1 == 2))")).isSome = false ∧
    (openMain (withBody "fmt.println(2 < false ? 1 : 2)")).isSome = false ∧
    (openMain (withBody "fmt.println(0.0 + 1.0e350)")).isSome = false := by
  decide +kernel

def typed := include_str "fixtures/typed-signatures/main.thor"
def typedFiles : Files := [("main.thor",typed)]
def typedOutput := printed ["2","3","0.3","0.25","2","3","4","5"]

def callWith (ty body : String) : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nshow :: proc(x: " ++ ty ++
    ") { fmt.println(x) }\nmain :: proc() { " ++ body ++ " }\n")]

theorem typedSignatures :
    execution typedFiles = some typedOutput ∧
    execution (callWith "f64" "show(0.25)") = some (printed ["0.25"]) ∧
    execution (callWith "int" "show(9.0 + 1.0)") = some (printed ["10"]) ∧
    execution (callWith "f64" "show(9007199254740993)") = some (printed ["9.007199254740992e+15"]) ∧
    (openMain (callWith "int" "show(0.25)")).isSome = false ∧
    (openMain (callWith "f64" "n := 2; show(n)")).isSome = false ∧
    (openMain (callWith "f64" "show(false)")).isSome = false ∧
    (openMain (callWith "f64" "if false { show(true) }")).isSome = false ∧
    (openMain (withBody "n: f64 = 2.0; k: int = n; fmt.println(k)")).isSome = false ∧
    (openMain (withBody "n: int = 2.5; fmt.println(n)")).isSome = false := by
  decide +kernel

theorem typedCommands {a} (ok : a ∈ modes) (rest : Flow.Source) :
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask typedFiles a) = some ((input typedFiles a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite typedOutput.output typedOutput.result typedOutput.shared) ∧
      Vetting.Safe b.memory := by
  have all : modes.all (loaded typedFiles) := by decide +kernel
  have e : Production.Scope.Entry Reviewed.Tests.installed host
      (ask typedFiles a) (input typedFiles a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,
      by simp [input,typedFiles],trivial⟩
  have run : confirm api requested host (Reviewed.canonical (input typedFiles a)) 480 =
      some typedOutput := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨m,_,same,witness,safe⟩ := duties e run rest
  exact ⟨_,same,witness,safe⟩

def widths := include_str "fixtures/native-widths/main.thor"

theorem declaredWidths :
    execution [("main.thor",widths)] = some (printed ["0.1","0.1","0.1","2048","2052",
      "1.6777216e+07","1.677722e+07","9.007199254740992e+15","9.007199254740996e+15",
      "0.1235","0.12345679","0.123456789","-0"]) ∧
    execution (callWith "f32" "show(0.25)") = some (printed ["0.25"]) ∧
    (openMain (callWith "f16" "a: f32 = 1.0; show(a)")).isSome = false ∧
    (openMain (callWith "f32" "a: f64 = 1.0; show(a)")).isSome = false ∧
    (openMain (callWith "f64" "a: f16 = 1.0; show(a)")).isSome = false ∧
    (openMain (callWith "f16" "show(65520.0)")).isSome = false ∧
    (openMain (callWith "f32" "show(3.5e38)")).isSome = false := by
  decide +kernel

def pairFiles := callWith "[2]int" "show([2]int{1, 2})"

theorem pairOutput : modes.all (loaded pairFiles) ∧
    execution pairFiles = some (printed ["[1, 2]"]) := by decide +kernel

def recordFiles : Files := [("main.thor",include_str "fixtures/record-argument/main.thor")]

theorem recordArray : execution recordFiles = some (printed ["2"]) := by decide +kernel

def textFiles : Files := [("main.thor",include_str "fixtures/text-argument/main.thor")]

theorem textArray : execution textFiles = some (printed ["[\"a\", \"b\"]"]) := by decide +kernel

def multiple : Files := [("main.thor",include_str "fixtures/multi-argument/main.thor")]

theorem pairBinding : execution multiple = some (printed ["42"]) := by decide +kernel

def loopFiles : Files := [("main.thor",include_str "fixtures/loop-array/main.thor")]

theorem arrayLoop : execution loopFiles = some (printed ["6"]) := by decide +kernel

def switchFiles : Files := [("main.thor",include_str "fixtures/loop-switch/main.thor")]

theorem switchLoop : execution switchFiles = some (printed ["5"]) := by decide +kernel

def omittedFiles : Files := [("main.thor",include_str "fixtures/parameter-default/main.thor")]

theorem omission : execution omittedFiles = some (printed ["6"]) := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
