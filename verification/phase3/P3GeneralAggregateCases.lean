import P3GeneralArithmetic
import P3GeneralTable
import P3GeneralChoiceCases

namespace Production.Standard.General.AggregateCases
open PartC Control Control.Cases Collection Arithmetic
open Choice.Tests (signed)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def bytes : List UInt8 := [0,255,206,187]
def arr (k : Kind Nat) (vs : List Nat) : Option (Literal Nat Nat) := some ⟨k,vs⟩

theorem constants :
    repeatBytes (some bytes) (some 2) = some (bytes ++ bytes) ∧
    repeatBytes (some bytes) (some 0) = some [] ∧ repeatBytes (some []) (some (-1)) = none ∧
    repeatBytes (some bytes) none = none ∧
    concatenate (arr (.array 1) [1]) (arr (.array 1) [2]) = arr (.array 1) [1,2] ∧
    concatenate (arr (.array 1) []) (arr (.slice 1 1) []) = none ∧
    concatenate (arr (.slice 1 1) []) (arr (.slice 2 1) []) = none ∧
    constraint true (some 1) [some 3,none] = none ∧
    constraint true (some 1) [some 3,some 4] = some true ∧
    spreadShape [.scalar,.fixed 3] = some false ∧ spreadShape [.fixed 3,.slice] = some true ∧
    spreadShape [.fixed 0,.scalar] = none ∧ spreadShape [.scalar] = none := by decide +kernel

theorem records :
    common (some 4) (some 5) (some 4) = none ∧
    common none none (some 4) = some 4 ∧
    leaves (· != 0) (.record [.atom 1,.padding,.array 2 (.record [.atom 3,.atom 4])]) =
      some [1,3,4,3,4] ∧
    leaves (· != 0) (.array 0 (.atom 0)) = none ∧
    Calls.Arithmetic.digits (1 : BitVec 8) 8 255 = 1 ∧ ¬legalExponent (some (-1)) ∧ legalExponent none := by decide +kernel

def mutating : Code :=
  localCell 0 fun w =>
    sequence (set w 3) (sequence
      (update (mark 1) (sequence (set w 10) (mark 2))
        (fun _ => get w fun v => values [v])
        (fun x y => values [x+y]) (fun _ => set w)) (get w emit))

theorem ordered :
    ok mutating [1,2,12] ∧ ¬ok mutating [1,2,5] ∧
    ok (member (mark 1) (literal (fun vs => BitVec.ofNat 64 vs.length) [mark 1,mark 4])
      (fun x n => emit (x*10+n))) [1,1,4,12] ∧
    ok (Choice.Tests.use (scan signed false 3 [mark 5,mark 3,mark 8])) [5,3,1] ∧
    ok (reduce (· - ·) 0 signed true [mark 5,values [2,1],mark 1]) [5,1]
      (.returned [Pilot.encode 1,Pilot.encode 1]) ∧
    ok (reduce (· - ·) 0 signed true []) [] (.returned [Pilot.encode 0,Pilot.encode 0]) ∧
    ok (binary (mark 2) (mark (-1)) (Arithmetic.pow true (site 8))) [2,-1]
      (.trapped (site 8) "negative integer exponent") ∧
    ok (Arithmetic.combine (fun t a b => sequence (emit t) (values [a+b]))
      [1,2] [4,6] [8,10]) [1,2] (.returned [Pilot.encode 12,Pilot.encode 16]) := by
  decide +kernel

def i8 : Numeric := ⟨.native "i8",⟨true,7⟩⟩

def visits (jump : Bool) : Code :=
  Iteration.visit (site 1) (site 2) i8 (fun i _ =>
    .ensure (if jump then .finish (.leave (site 4) (site 1))
      else .finish (.again (site 5) (site 1))) (fun _ => emit (BitVec.ofInt 64 i.value)))
    127 [mark 7,mark 9]

theorem indices :
    ok (visits true) [7,127] ∧
    ok (visits false) [7,127] (.trapped (site 2) "iteration index out of range") ∧
    ¬ok (visits false) [7,127,9] (.trapped (site 2) "iteration index out of range") :=
  by decide +kernel

def builder (accept sealOK : W) : Iteration.Builder W where
  test := signed.read
  insert old row := sequence (emit old) (values [old + BitVec.ofNat 64 row.length,accept])
  complete buf := sequence (emit 22) (values [buf,sealOK])
  release buf := emit (100+buf)

def gathered (accept sealOK : W) : Code :=
  Iteration.build (builder accept sealOK) (site 20)
    [⟨mark 3,fun _ => some (mark 0),fun _ => trap (site 1) "not reached"⟩,
     ⟨mark 4,fun _ => some (mark 1),fun _ => Iteration.pair (mark 5) (mark 6)⟩] 9

theorem construction :
    ok (gathered 1 1) [3,0,4,1,5,6,9,22] (.returned [Pilot.encode 11]) ∧
    ok (gathered 0 1) [3,0,4,1,5,6,9,111] (.trapped (site 20) "Comprehension allocation failed") ∧
    ok (gathered 1 0) [3,0,4,1,5,6,9,22,111] (.trapped (site 20) "Comprehension allocation failed") ∧
    Table.fill Table.empty [(1,8),(1,7)] 1 = some 7 ∧
    Table.includeKey (Table.write Table.empty 1 (some 8)) 1 7 1 = some 8 := by decide +kernel

end Production.Standard.General.AggregateCases
