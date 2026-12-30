import MsCells
import CleanupCaseChecks

namespace Practical.Memory.CellChecks
open PartC Production Production.Standard.General Practical.Cleanup Program Cases
open Practical.Memory.Cells
set_option autoImplicit false

def left := claim empty 7 9 (payload 16)
def right := claim left.2 8 10 (payload 8)
def a := issued left.1 7
def b := issued right.1 8
def index (i : Nat) : Address := (left.1.base,[0,i,1])
def anyIndex : Mask := (left.1.base,[some 0,none,some 1])
def exactIndex : Mask := (left.1.base,[some 0,some 3,some 1])
def oneValue : Values := fun _ => some [a]
def weak := update oneValue anyIndex b

-- wildcard
#guard weak (index 0) == some [b,a] && weak (index 3) == some [b,a] &&
  weak (left.1.base,[0,3,2]) == some [a] &&
  weak (right.1.base,[0,3,1]) == some [a] &&
  update oneValue exactIndex b (index 3) == some [b] &&
  update oneValue exactIndex b (index 2) == some [a] &&
  (update (fun _ => none) anyIndex b (index 0)).isNone

def useA : Arm := ⟨retire right.2 b.window.base,index 0,oneValue⟩
def useB : Arm := ⟨retire right.2 a.window.base,index 0,fun _ => some [b]⟩
-- branchReads
#guard [useA,useB].all (fun arm => permits arm 4 4) &&
  !permits {useA with values := weak} 0 1 &&
  !permits {useB with values := weak} 0 1 &&
  !permits useB 8 1 && !permits {useA with values := fun _ => none} 0 0 &&
  !permits {useB with values := fun _ => some []} 0 0 &&
  !permits {useA with values := fun _ => some [{a with epoch := some 10}]} 0 1

theorem runtimeIndex (n : Nat) :
    placed (write (fun _ => none) (index n) a) (fun loc => loc.1 = left.1.base) a := by
  exact placement (p := anyIndex) (by simp [index,anyIndex,potential,matchesPath])
    (fun _ hit => (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1).symm)

theorem lost (n : Nat) :
    ¬placed (write (write (fun _ => none) (index n) a) (index n) b)
      (fun loc => loc.1 = left.1.base) a := by
  refine overwritten ?_ (by decide)
  intro loc _ stored
  by_cases diff : loc = index n
  · exact diff
  · simp [Cells.write,diff] at stored

end Practical.Memory.CellChecks
