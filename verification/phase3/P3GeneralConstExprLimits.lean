import P3GeneralInitializerCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

-- A missing derivation leaves the reader open. In particular a
-- function with effects is not excused by an empty iteration domain.
theorem unprovedConstants :
    unfinished "A :: gap(3)+1\ngap :: proc(x:int)->int { return x+1 }" ∧
    unfinished "A :: #run p(2) + p(1)\np :: proc(x:int) -> int { return x }" ∧
    unfinished "A :: [p(x) for x in 0..<0]\np :: proc(x:int) -> int { fmt.println(x); return x }" ∧
    unfinished "A :: [x for x in 1..<5 if false && x]" ∧
    unfinished "A :: [x for x in 0..<3 if #runtime true]" ∧
    unfinished "A :: B+1\nB :: A+1" ∧
    unfinished "A :: B ++ [1]\nB :: A" ∧
    unfinished "A :: 2\n#assert(A==1)" ∧
    unfinished "A :: 1\n#assert(A)" ∧
    unfinished "A :: 1\n#assert(missing)" ∧
    unfinished "A :: [x for x in 1..<3]\nA :: 3" ∧
    unfinished "A :: [x % 0 for x in 1..=3]" ∧
    unfinished "A :: [x for x in 0..<1]\nB :: A[2]" ∧
    unfinished "A :: [x for x in 1..<3]\nB :: x+1" ∧
    unfinished "A :: [..x for x in 0..<4]" ∧
    unfinished "A :: [x for x in 2..<5 if absent]" ∧
    unfinished "A :: [x for x in 1..<4]\nB :: [A for y in A]" := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
