import P3GeneralSurfaceCases

namespace Production.Standard.General
open PartC
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 45000000

namespace Resolved.Core.Records
theorem withinParent {s f w v} (ok : location s f w = some v) :
    sameAllocation v.base w.base ∧ v.owner = none ∧ (v.mutable → w.mutable) ∧
    w.base.offset ≤ v.base.offset ∧ v.base.offset + v.size ≤ w.base.offset + w.size :=
  cannotAmplify (projected ok).2.2

theorem duplicate (s : Calls.Shape) (x : Calls.Field) (ts : List Abi) :
    fieldsFit s [x,x] ts = false := by simp [fieldsFit]

theorem offset (s : Calls.Shape) (f : Calls.Field)
    (bad : s.layout.width < f.offset + f.ty.width) :
    member s f = false := by simp [member,Nat.not_le.mpr bad]
end Resolved.Core.Records

namespace Reference.Surface.Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def records : Files := [("main.thor",include_str "fixtures/record-layout/main.thor"),
   ("types.thor",include_str "fixtures/record-layout/types.thor")]

def envelope := "Envelope{origin = Pair{x = 1, y = 2}, enabled = false, count = 9}"
def observed := printed ["9","2","1",envelope,envelope,
  "Envelope{origin = Pair{x = 9, y = 2}, enabled = true, count = 1}","14",
  "[Pair{x = 13, y = 14}, Pair{x = 4, y = 5}]",
  "Envelope{origin = Pair{x = 0, y = 0}, enabled = false, count = 0}"]

theorem layoutOrder :
    confirm api requested host (input records .build) 1200 = some observed ∧
    confirm api requested host (input records.reverse .build) 1200 = some observed := by
  decide +kernel

def structProgram (decls body : String) : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n" ++ decls ++ "\nmain :: proc() { " ++ body ++ " }\n")]
def pairProgram := structProgram "Pair :: struct { x, y: int }"

-- Surface formation is required even for unselected branches. A cycle
-- of value types has no finite layout. A true alias has no extra tag.
theorem recordLimits :
    (openMain (pairProgram "p := Pair{x=1,x=2}; fmt.println(p)")).isSome = false ∧
    (openMain (pairProgram "p := Pair{x=1,2}; fmt.println(p)")).isSome = false ∧
    (openMain (pairProgram "p := Pair{1}; fmt.println(p)")).isSome = false ∧
    (openMain (pairProgram "p := Pair{y=true}; fmt.println(p)")).isSome = false ∧
    (openMain (pairProgram "p := Pair{}; if false { fmt.println(p.z) }")).isSome = false ∧
    (openMain (pairProgram "p :> Pair{}; p.y = 2; fmt.println(p)")).isSome = false ∧
    (openMain (structProgram "X :: Y\nY :: X" "fmt.println(1)")).isSome = false ∧
    (openMain (structProgram "X :: struct { b: Y }\nY :: struct { a: X }"
      "fmt.println(1)")).isSome = false ∧
    (openMain (structProgram "X :: struct { a: int }\nY :: struct { a: int }"
      "x: X = Y{1}; fmt.println(x)")).isSome = false ∧
    execution (structProgram "X :: struct { a: int }\nY :: X"
      "x: X = Y{1}; fmt.println(x)") = some (printed ["X{a = 1}"]) := by
  decide +kernel

theorem recordCommands {a} (ok : a ∈ modes) (rest : Flow.Source) :
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask records a) = some ((input records a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite observed.output observed.result observed.shared) ∧
      Vetting.Safe b.memory := by
  have all : modes.all (loaded records) := by decide +kernel
  have entry : Production.Scope.Entry Reviewed.Tests.installed host
      (ask records a) (input records a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,by simp [input,records],trivial⟩
  have canon : Reviewed.canonical (input records a) = input records .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  have run : confirm api requested host (Reviewed.canonical (input records a)) 1200 =
      some observed := by rw [canon]; exact layoutOrder.1
  obtain ⟨m,_,same,witness,safe⟩ := duties entry run rest
  exact ⟨_,same,witness,safe⟩

end Reference.Surface.Tests
end Production.Standard.General
