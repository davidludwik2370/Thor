import P3GeneralSurfaceCases
import P3ConstantProofs

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 45000000

-- The two source spellings share the same byte bound. No runtime
-- parameter or binding occurs in this rule. The zero-length case does
-- not build a temporary list proportional to the count.
theorem mirrored (p : Site) (t : Constants.Text) (n : Int) :
    binary (.text t) (.exact (.whole n)) (.mk "*" p []) =
    binary (.exact (.whole n)) (.text t) (.mk "*" p []) := by rfl

theorem repetition {p : Site} {t v : Constants.Text} {n : Int}
    (ok : binary (.text t) (.exact (.whole n)) (.mk "*" p []) = some (.text v)) :
    0 ≤ n ∧ v.bytes.length = t.bytes.length * n.toNat ∧ v.bytes.length ≤ Constants.limit ∧
    v.nominal = t.nominal ∧ v.bytes = (List.replicate n.toNat t.bytes).flatten := by
  change (Constants.times t n).bind (fun result => some (Operand.text result)) = some (.text v) at ok
  obtain ⟨r,found,h⟩ := Option.bind_eq_some_iff.mp ok
  cases h
  obtain ⟨valid,width,bound⟩ := Constants.measured found
  exact ⟨valid,width,bound,((Constants.product _ _ _).mp found).2⟩

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def words : Files := [("main.thor",include_str "fixtures/constant-text/main.thor")]
def textOut := printed ["6","ababab","θ!θ!","","[\"A\", \"B\", \"C\"]",
    "[\"a\\nb\", \"\\t\\\"\\\\\"]","[\"\\u03b2\", \"\\u03bb\"]","2","[\"\", \"\"]","1","true"]

theorem literalText :
    confirm api requested host (input words .build) 1200 = some textOut ∧
    execution (withBody "a :: \"hi\"; fmt.println(a * 2)") = some (printed ["hihi"]) ∧
    execution (withBody "fmt.println(len(\"\\xff\")); fmt.println(len(\"\\u00ff\"))") =
      some (printed ["1","2"]) ∧
    execution (withBody "fmt.println(\"\" * 9223372036854775807)") =
      some (printed [""]) := by decide +kernel

theorem constantOnly :
    (openMain (withBody "x :> \"ab\"; fmt.println(x * 3)")).isSome = false ∧
    (openMain (withBody "n := 3; fmt.println(\"ab\" * n)")).isSome = false ∧
    (openMain (withBody "n := 3; k :: n; fmt.println(\"ab\" * k)")).isSome = false ∧
    (openMain (withBody "fmt.println(\"x\" * -1)")).isSome = false ∧
    (openMain (withBody "fmt.println(\"x\" * 16777217)")).isSome = false ∧
    (openMain (withBody "fmt.println(8388609 * \"β\")")).isSome = false ∧
    (openMain (withBody "n :: n + 1; fmt.println(n)")).isSome = false ∧
    (openMain (withBody "n :: 3; n = 7; fmt.println(n)")).isSome = false ∧
    (openMain (withBody "n :: 3; n := 7; fmt.println(n)")).isSome = false ∧
    (openMain (callWith "string" "show(1)")).isSome = false := by decide +kernel

theorem textCommands {a} (ok : a ∈ modes) (rest : Flow.Source) :
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask words a) = some ((input words a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite textOut.output textOut.result textOut.shared) ∧
      Vetting.Safe b.memory := by
  have all : modes.all (loaded words) := by decide +kernel
  have entry : Production.Scope.Entry Reviewed.Tests.installed host
      (ask words a) (input words a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,by simp [input,words],trivial⟩
  have canon : Reviewed.canonical (input words a) = input words .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  have run : confirm api requested host (Reviewed.canonical (input words a)) 1200 =
      some textOut := by rw [canon]; exact literalText.1
  obtain ⟨m,_,same,witness,safe⟩ := duties entry run rest
  exact ⟨_,same,witness,safe⟩
end Tests
end Production.Standard.General.Reference.Surface
