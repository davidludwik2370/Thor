import P3GeneralSurfaceCases

namespace Production.Standard.General
open PartC
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 42000000

namespace Resolved.Core
open Control

-- Neither the size rule nor parameter forwarding grants the callee
-- a transfer, write or deallocation right on an addressable argument.
theorem aliases (p : Site) (w : Window) :
    operations.prim p .passArray [.backing w] = values [.backing (Fixed.protect w)] ∧
    operations.prim p .receiveArray [.backing (Fixed.protect w)] =
      Fixed.snapshot p (Fixed.protect w) (fun x => values [x]) ∧
    (Fixed.protect w).base = w.base ∧ (Fixed.protect w).owner = none ∧
    (Fixed.protect w).mutable = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem separated (n : Nat) (p : Site) (xs : List Item) :
    operations.prim p .passArray [.array xs] = values [.array xs] ∧
    operations.prim p .receiveArray [.array xs] = values [.array xs] ∧
    primShape .load [.value (.indirectInts n)] = none ∧
    primShape .release [.value (.indirectInts n)] = none ∧
    primShape .view [.value (.indirectInts n)] = none ∧
    primShape .receiveArray [.value (.indirectInts n)] =
      some [.value (.fixed n (.base .int))] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Resolved.Core

namespace Reference.Surface.Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

theorem passing (n : Nat) :
    transport ("linux","amd64") (.fixed n (.base .int)) =
      some (if n ≤ 2 then .fixed n (.base .int) else .indirectInts n) ∧
    transport ("macos","aarch64") (.fixed n (.base .int)) =
      some (if n ≤ 2 then .fixed n (.base .int) else .indirectInts n) := by
  by_cases h : n ≤ 2
  · have e : 8*n ≤ 16 := by omega
    simp [transport,e,h]
  · have e : ¬ 8*n ≤ 16 := by omega
    simp only [transport, e, h, ↓reduceIte]
    exact ⟨rfl,rfl⟩

def arrays : Files := [("main.thor",include_str "fixtures/fixed-values/main.thor")]
def slices : Files := [("main.thor",include_str "fixtures/fixed-views/main.thor")]
def writes : Files := [("main.thor",include_str "fixtures/fixed-order/main.thor")]
def relay : Files := [("main.thor",include_str "fixtures/fixed-transport/main.thor")]
def concat : Files := [("main.thor",include_str "fixtures/typed-concatenation/main.thor")]

def completed (fs : Files) := confirm api requested host (input fs .build) 1200

theorem constantArrays :
    completed arrays = some (printed ["[10, 20, 30]","[[1, 2], [3, 4]]","3",
      "[[5, 6], [7, 8]]","7","[1, 0.25]","[true, false]","[0, 0]","[]"]) ∧
    completed concat = some (printed ["[1, 0.25]","[1, 2, 3]"]) ∧
    completed (withBody "fmt.println([1, 2] ++ [3, 4])") =
      some (printed ["[1, 2, 3, 4]"]) := by decide +kernel

def afterWrites := printed ["[1, 2, 9]","[2, 9]","[1, 2, 9]","[1, 2, 3]",
                            "[5, 6]","[4, 8]","[6, 8, 4]","[6, 8, 4]"]

theorem backing : completed slices = some afterWrites ∧
    completed slices ≠ some (printed ["[1, 2, 3]","[2, 9]","[1, 2, 9]","[1, 2, 3]",
      "[5, 6]","[4, 8]","[6, 8, 4]","[6, 8, 4]"]) := by decide +kernel

theorem forwarded : completed relay = some (printed ["[1, 2]","[9, 2]","42",
    "[42, 2, 3]","[42, 2, 3]","4","[4, 5, 6]","[1, 2, 3]"]) := by decide +kernel

theorem onceInOrder : completed writes = some (printed ["2","99","5","6","-1","6","0",
    "1","7","8","[7, 8]","0","2","[7, 8]"]) := by decide +kernel

-- A failed elaboration means only that the rule cannot be used.
theorem constraints :
    (openMain (withBody "a := [1,2]; fmt.println(a[-3])")).isSome = false ∧
    (openMain (withBody "a := [1,2]; fmt.println(a[1:0])")).isSome = false ∧
    (openMain (withBody "a := [1,2]; b :> a[:]; b[1] = 3")).isSome = false ∧
    (openMain (withBody "a :> [1,2]; a[1] = 3")).isSome = false ∧
    (openMain (withBody "a := [1,2]; a = [3,4,5]")).isSome = false ∧
    (openMain (withBody "a := [1,2]; fmt.println(a ++ [3])")).isSome = false ∧
    (openMain (callWith "[3]int" "a := [1,2]; show(a)")).isSome = false ∧
    (openMain (callWith "[3]int" "show([1,true,3])")).isSome = false ∧
    completed (withBody "a := [1,2]; fmt.println(a[-2:])") =
      some (printed ["[1, 2]"]) := by decide +kernel

theorem sharedCommands {a} (ok : a ∈ modes) (rest : Flow.Source) :
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask slices a) = some ((input slices a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite afterWrites.output afterWrites.result afterWrites.shared) ∧
      Vetting.Safe b.memory := by
  have all : modes.all (loaded slices) := by decide +kernel
  have entry : Production.Scope.Entry Reviewed.Tests.installed host
      (ask slices a) (input slices a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,by simp [input,slices],trivial⟩
  have canon : Reviewed.canonical (input slices a) = input slices .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  have run : confirm api requested host (Reviewed.canonical (input slices a)) 1200 =
      some afterWrites := by rw [canon]; exact backing.1
  obtain ⟨m,_,same,witness,safe⟩ := duties entry run rest
  exact ⟨_,same,witness,safe⟩

end Reference.Surface.Tests
end Production.Standard.General
