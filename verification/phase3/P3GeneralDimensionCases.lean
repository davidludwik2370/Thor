import P3GeneralPackCases
import P3GeneralRetention

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

-- A symbolic size is a nonnegative constant in the signed native range.
-- Negative values cannot wrap into a natural extent.
theorem computedExtent {s dim n} (symbolic : extent dim = none)
    (derived : extentIn s dim = some n) :
    Choice.eval (staticCases s) s.here.weight dim.body = some (.integer n) ∧ n < 2^63 := by
  unfold extentIn at derived
  simp only [symbolic] at derived
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp derived
  obtain ⟨v,found,rest⟩ := Option.bind_eq_some_iff.mp more
  cases v with
  | integer i =>
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [guard,failure] at ok
    rw [found,Int.toNat_of_nonneg ok.1]
    exact ⟨rfl,by omega⟩
  | _ => contradiction

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def dims_shapes : Files := [("main.thor",include_str "fixtures/dims-shapes/main.thor")]
def dims_zeros : Files := [("main.thor",include_str "fixtures/dims-zeros/main.thor")]
def dims_extents : Files := [("main.thor",include_str "fixtures/dims-extents/main.thor")]
def dims_barrier : Files := [("main.thor",include_str "fixtures/dims-barrier/main.thor")]
def dims_constfn : Files := [("main.thor",include_str "fixtures/dims-constfn/main.thor")]
def dims_typed : Files := [("main.thor",include_str "fixtures/dims-typed/main.thor")]
def dims_advanced : Files := [("main.thor",include_str "fixtures/dims-advanced/main.thor")]

theorem zeroAndLength :
    Obligations dims_shapes (printed ["[0, 0, 0, 6]","[0, 6, 0, 0, 0]"]) ∧
    Obligations dims_zeros (printed ["0 false false 0 1 false","7 true false"]) ∧
    Obligations dims_constfn (printed ["[0, 3, 0]"]) := by
  refine ⟨fromFiles (n := 1000) ?_ ?_ ?_,fromFiles (n := 1000) ?_ ?_ ?_,
    fromFiles (n := 1000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem declarationPacks :
    Obligations dims_extents (printed ["[3, 0]","[0, 7]","[[false, false], [false, false]]"]) ∧
    Obligations dims_typed (printed ["9 4 4 5"]) ∧
    Obligations dims_advanced (printed ["[1, 2]","12"]) := by
  refine ⟨fromFiles (n := 1000) ?_ ?_ ?_,fromFiles (n := 1000) ?_ ?_ ?_,
    fromFiles (n := 1000) ?_ ?_ ?_⟩ <;> decide +kernel

def throughBarrier : Files := [("main.thor",
  "package main\nwork :: proc(x:int)->int {return #runtime (x+1)}\n" ++
  "wrapper :: proc(x:int)->int {return work(x)}\n" ++
  "ANSWER :: #run wrapper(7)\nmain :: proc() {}\n")]

theorem barrierCommands :
    Obligations dims_barrier (printed ["visit","9 5"]) ∧
    (openMain throughBarrier).isSome = false ∧
    execution dims_barrier ≠ some (printed ["visit","visit","9 5"]) ∧
    execution dims_barrier ≠ some (printed ["9 5"]) := by
  refine ⟨fromFiles (n := 900) ?_ ?_ ?_,?_,?_,?_⟩ <;> decide +kernel

theorem typeControls :
    (openMain (withBody "n := 3; a: [n]int; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "n :> 2; a: [n]int; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "N :: 1; a: [N-2]int; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "N :: true; a: [N]int; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "a,a: int; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "a,b: int = 3,true; fmt.println(a,b)")).isSome = false ∧
    (openMain (withBody "a,b: int = 4; fmt.println(a,b)")).isSome = false ∧
    (openMain (withBody "a: int =; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "a: [2]int = [3]int{}; fmt.println(a)")).isSome = false ∧
    (openMain (withBody "a: int = ---; fmt.println(a)")).isSome = false := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
