import P3GeneralService
import P3GeneralServiceCases

namespace Production.Standard.General.Services.Tests
open PartC Control Control.Cases
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

def showEach (mode : Select W) : Code :=
  scan mode (fun x => sequence (emit (10+x)) (values [x+2]))
    (fun x => emit (100+x)) [mark 1,mark 2,mark 3]

theorem calls :
    ok (showEach .map) [1,11,103,2,12,104,3,13,105] ∧
    ok (showEach (.filter fun x => x != 4)) [1,11,101,2,12,3,13,103] ∧
    ¬ok (showEach (.filter fun x => x != 4)) [1,11,101,3,13,103] ∧
    ok (.bind (reduce [mark 0,mark 1] 1 (fun x y => x &&& y)) (fun vs => one vs emit)) [0,1,0] ∧
    ok (scope 1 mark (fun _ => returning (site 7) [mark 2])
      (fun parent _ => emit (parent+2))) [1,2,3] (.returned [Pilot.encode 2]) := by decide +kernel

def backing (count stride : Nat) (writable : Bool) : Sequence :=
  ⟨⟨⟨0,4,0⟩,count*stride,writable,some 1⟩,count,stride⟩
def lengths (cols : List (String × Sequence)) :=
  (Services.zip cols).map fun items => items.map fun (_,col) =>
    (col.count,col.stride,col.backing.mutable,col.backing.owner)
theorem views :
    lengths [("a",backing 8 4 false),("b",backing 3 0 true)] =
      some [(3,4,false,none),(3,0,true,none)] ∧
    lengths [("a",backing 3 0 true),("b",backing 0 8 false)] =
      some [(0,0,true,none),(0,8,false,none)] ∧
    lengths [("a",backing 8 4 false),("a",backing 3 0 true)] = none ∧
    lengths [] = none ∧
    Services.range 4 (-5) (-3) = [4,1,-2] ∧
    Services.range (-4) 5 2 = [-4,-2,0,2,4] ∧
    Services.range 0 4 (-1) = [] ∧ Services.range 0 5 0 = [] ∧
    unpack 1 false (1 : Nat) (some [2,3]) = some [1] ∧
    unpack 1 true (1 : Nat) (some [2,3]) = some [2,3] := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem wrongSingle (x : Result Ground) (t : Ground) (diff : t ≠ x.type)
    (fieldsOf) : ¬shape fieldsOf [x] (some t) := diff

def a : Ref := ⟨10,0,0⟩
theorem shared :
    stream [] [.visit a,.bytes [5],.leave a,.visit a,.bytes [5],.leave a] = some [5,5] ∧
    stream [] [.visit a,.visit a,.leave a,.leave a] = none ∧
    stream [] [.visit a,.rejected,.leave a] = none ∧
    stream [] [.visit a,.leave {a with generation := 1}] = none := by decide +kernel

end Production.Standard.General.Services.Tests
