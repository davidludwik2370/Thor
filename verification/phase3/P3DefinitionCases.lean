import P3DefinitionCoverage
import P3SameProjectTests

namespace Production.Standard.Reviewed.Coverage.Tests
open PartC
open Reviewed.Tests (ask prepared)
open RequestTests (host)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

def exampleFile (body : String) :=
  "package main\nimport \"core:fmt\"\nmain :: proc() {\n    " ++ body ++ "\n}\n"

def repeatText := exampleFile "fmt.println(\"ab\" * 3)"
def concat := exampleFile "fmt.println([1, 2] ++ [3, 4])"
def fraction := exampleFile "fmt.println(3.5)"
def interpolation := exampleFile "n := 42; fmt.println(f\"{n}\")"

def classify (s : String) (n := 1) :=
  probe (Physical.effective (ask s .build)) host (prepared s .build) n

def numeric := exampleFile "fmt.println(6 * 7)"

example : classify Blocks.Tests.source = some .block := by decide +kernel
example : classify Blocks.Tests.stale = some .block := by decide +kernel
example : classify Blocks.Tests.locked = some .block := by decide +kernel
example : classify numeric = some .calls := by decide +kernel

-- Do not count a timed out project as open or covered. These are
-- regression sentinels. When the rule is added, replace its negative
-- example by a proof of the precise classification and behavior.
example : classify fraction 0 = none := by decide +kernel
example : classify repeatText = some .calls := by decide +kernel
example : classify concat = some .calls := by decide +kernel
example : classify interpolation = some .calls := by decide +kernel
example : classify fraction = some .remainder := by decide +kernel

def installed : Scope.Equipment := fun _ _ => True

theorem mains {a : ThorShipPlan.Action} (mode : a ∈ [.build,.run,.vet])
    {s : String} (member : s ∈ [numeric,repeatText,concat,interpolation,fraction]) :
    Scope.Entry installed host (ask s a) (prepared s a) := by
  refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,by
    simp [prepared,Reference.Tests.selected],trivial⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mode member
  rcases mode with rfl|rfl|rfl <;> rcases member with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem settings {a : ThorShipPlan.Action} (mode : a ∈ [.build,.run,.vet]) (s n) :
    probe (Physical.effective (ask s a)) host (canonical (prepared s a)) n = classify s n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mode
  rcases mode with rfl|rfl|rfl <;> rfl

theorem bound {a} (mode : a ∈ [.build,.run,.vet]) :
    Fixed installed host (ask numeric a) := by
  have hit : classify numeric 1 = some .calls := by decide +kernel
  rw [← settings mode] at hit
  exact (exactTest (mains mode (by simp)) hit).mpr (by decide)

theorem operators {a} (mode : a ∈ [.build,.run,.vet])
    {s : String} (selected : s ∈ [repeatText,concat]) :
    Fixed installed host (ask s a) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  have hit : classify s 1 = some .calls := by rcases selected with rfl|rfl <;> decide +kernel
  rw [← settings mode] at hit
  exact (exactTest (mains mode (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact .inr (selected.imp_right Or.inl))) hit).mpr (by decide)

theorem formatted {a} (mode : a ∈ [.build,.run,.vet]) :
    Fixed installed host (ask interpolation a) := by
  have hit : classify interpolation 1 = some .calls := by decide +kernel
  rw [← settings mode] at hit
  exact (exactTest (mains mode (by simp)) hit).mpr (by decide)

theorem openRule {a} (mode : a ∈ [.build,.run,.vet]) :
    ¬ Fixed installed host (ask fraction a) := by
  have hit : classify fraction 1 = some .remainder := by decide +kernel
  rw [← settings mode] at hit
  intro h
  exact (exactTest (mains mode (by simp)) hit).mp h rfl

end Production.Standard.Reviewed.Coverage.Tests
