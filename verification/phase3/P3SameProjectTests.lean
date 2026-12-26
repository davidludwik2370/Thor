import P3ReferenceTests
import P3BlockTests
import P3SameProject

namespace Production.Standard.Reviewed.Tests
open PartC Blocks Blocks.Tests
open Reference.Tests (selected request store byteValues)
open ThorFrontResolve (spelling)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

def installed : Scope.Equipment := fun _ _ => True

def prepared (text : String) := selected (spelling text)
def ask (text : String) (a : ThorShipPlan.Action) := request (spelling text) (ThorShipPlan.name a)

theorem recognized {text : String} {s : Script} (parsed : read file (spelling text) = some s)
    (member : text ∈ [source,stale,locked])
    {a : ThorShipPlan.Action} (mem : a ∈ [.build,.run,.vet]) :
    Parsed installed host (ask text a) (prepared text a) s := by
  refine ⟨⟨?_,store (byteValues _) _,by simp [prepared,selected],trivial⟩,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem member
    rcases mem with rfl|rfl|rfl <;> rcases member with rfl|rfl|rfl <;> decide +kernel
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem member
    rcases mem with rfl|rfl|rfl <;> rcases member with rfl|rfl|rfl <;> decide +kernel
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have plain : Reference.plain host (prepared text a).command = true := by
      rcases mem with rfl|rfl|rfl <;> rfl
    have name : Origins.key "/p" "main.thor" = file := by decide +kernel
    simp only [recognize,plain]
    simpa [guard,prepared,selected,name] using parsed

-- Even a fallback that refuses every file cannot change the verdict
-- obligations, the effect of the loop or the skipped assignment error.
theorem scopes (more : Flow.Source) {a} (action : a ∈ [.build,.run,.vet]) :
    standard installed more host (ask source a) =
    some ((prepared source a).settings host,.valid (Flow.runtime (Blocks.run safeScript) [])) :=
  accepted (recognized safeRead (by simp) action) valid.1 more

theorem retired (more : Flow.Source) {a} (action : a ∈ [.build,.run,.vet]) :
    standard installed more host (ask stale a) =
    some ((prepared stale a).settings host,.valid (Flow.runtime (Blocks.run unsafeScript) [])) :=
  accepted (recognized staleRead (by simp) action) valid.2 more

theorem refused (more : Flow.Source) {a} (action : a ∈ [.build,.run,.vet]) :
    standard installed more host (ask locked a) =
    some ((prepared locked a).settings host,.invalid mistake []) :=
  rejected (recognized immutableRead (by simp) action) invalid more

example : Same installed host (ask source .vet) (ask source .run)
    (prepared source .vet) (prepared source .run) :=
  ⟨(recognized safeRead (by simp) (by simp)).entry,
   (recognized safeRead (by simp) (by simp)).entry,rfl,rfl⟩

-- Neither a different file, a different testing mode nor a flag
-- suppressing a runtime check is identified by command normalization.
example : canonical (prepared locked .build) ≠ canonical (prepared stale .vet) := by decide +kernel
example : canonical (prepared source .test) ≠ canonical (prepared source .vet) := by decide +kernel
example : canonical {(prepared source .run) with command.flags := ["-no-bounds-check"]} ≠
    canonical (prepared source .vet) := by decide +kernel

end Production.Standard.Reviewed.Tests
