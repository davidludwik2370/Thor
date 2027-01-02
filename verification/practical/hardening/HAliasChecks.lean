import HAlias
import HBranchChecks

namespace Practical.Hardening.AliasChecks
open Practical.Hardening Practical.Hardening.Projection Practical.Hardening.Growth
set_option autoImplicit false

def initial (i : Nat) : Heap :=
  ⟨⟨3,fun n => n%3,fun n => decide (n<3)⟩,fun g j =>
    if g = 0 ∧ j < 2 then some ⟨if j = i then 1 else 2,0,2⟩ else none⟩

def operation (n : Nat) (item : Option View) : Request :=
  match n with
  | 0 => .reserve 3
  | 1 => .resize 3
  | _ => .append item

def answer (n : Nat) (c : Choice) : Option (Nat × Nat) :=
  let i := n/24%2
  let outer := n/288 = 1
  let b : Buffer := ⟨initial i,if outer then 0 else 1,2,if n/48%2 = 1 then 4 else 2⟩
  let y : View := ⟨2,0,2⟩
  let r := operation (n/96%3) (if outer then some y else none)
  let prior : View := ⟨0,0,2⟩
  let saved := (b.heap.cell 0 i).getD ⟨0,0,0⟩
  let t := grow b r c
  let current : View := if outer then head t else prior
  let h := if n/2%2 = 1 then write t.heap current.gen i (some y)
    else if outer then t.heap else write t.heap current.gen i (some (head t))
  let fresh := (window current 0 current.size).getD ⟨0,0,0⟩
  let heap := if n%2 = 1 then { h with state := Storage.step h.state (.drop 1) } else h
  match n/4%6 with
  | 0 => probe heap 1 saved []
  | 1 => probe heap 1 prior [i]
  | 2 => probe heap 1 current [i]
  | 3 => probe heap 1 current [1-i]
  | 4 => probe heap 1 prior [1-i]
  | _ => probe heap 1 fresh [i]

def value (a : Option (Nat × Nat)) : Nat :=
  match a with
  | none => 0
  | some (g,j) => if j = 1 then g+1 else 9

def row (n : Nat) : String :=
  let values := [Choice.fail,.stay,.move].map fun c => value (answer n c)
  s!"{values} {(values.all (· != 0)).toNat}"

def scalar (n : Nat) (c : Choice) : List Nat :=
  let b : Buffer := ⟨⟨⟨1,fun _ => 0,fun g => decide (g = 0)⟩,fun _ _ => none⟩,
    0,2,if n/3%2 = 1 then 4 else 2⟩
  let old := window (head b) 1 b.len
  let t := grow b (operation (n/6) none) c
  let view := if n%3 = 0 then old else window (head t) 1 t.len
  let a := if n%3 = 1 then probe t.heap 1 (head t) []
    else view.bind fun v => probe t.heap 0 v []
  [(head t).gen,t.len,t.cap,value a]

def base : Buffer := ⟨initial 0,0,2,2⟩
def small := grow base (.resize 1) .stay
def child : View := ⟨1,0,2⟩
def tailView : View := ⟨0,1,1⟩
def moved := grow base (.reserve 3) .move
def follow : Alias.Query := fun _ _ slots =>
  ⟨base,[.reserve 2,.resize 3,.reserve 5,.append (some child)],
    fun t => if slots = [] then head t else head base,[0],1⟩
def either := Control.Code.choose .dynamic (.jump (.ret [])) (.jump (.ret [some 0]))

theorem offset : probe base.heap 1 tailView [0] = some (2,1) := by decide +kernel
theorem nestedOffset : ((window ⟨0,0,2⟩ 1 2).bind fun v => window v 0 1) = some tailView := by decide +kernel
theorem endEmpty : window tailView 1 1 = some ⟨0,2,0⟩ := by decide +kernel
theorem reversed : window tailView 1 0 = none := by decide +kernel
theorem clipped : window tailView 0 2 = none := by decide +kernel
theorem outerBound : probe base.heap 1 ⟨0,0,1⟩ [1] = none := by decide +kernel
theorem innerBound : probe base.heap 2 tailView [0] = none := by decide +kernel
theorem sharedChild : probe (write base.heap 0 1 (some child)) 1 tailView [0] =
    some (1,1) := by decide +kernel
theorem deadChild : probe {base.heap with state := Storage.step base.heap.state (.drop 1)}
    0 (head base) [0] = none := by decide +kernel
theorem noRevive : probe moved.heap 1 (head base) [0] = none := by decide +kernel
theorem detached : probe moved.heap 1 child [] = some (1,1) := by decide +kernel
theorem keptTail : probe small.heap 1 tailView [0] = some (2,1) := by decide +kernel
theorem newBound : probe small.heap 1 (head small) [1] = none := by decide +kernel
theorem regrown : probe (grow small (.resize 2) .move).heap 1 tailView [0] = none := by decide +kernel
theorem failedClear : probe (grow small (.resize 3) .fail).heap 1 tailView [0] = none := by decide +kernel
theorem failedReserve : probe (grow small (.reserve 3) .fail).heap 1 tailView [0] =
    some (2,1) := by decide +kernel
theorem replaced : probe (grow small (.append (some child)) .fail).heap 1 tailView [0] =
    some (1,1) := by decide +kernel
theorem noAppend : (grow base (.append (some child)) .fail).heap.cell 0 2 = none := by decide +kernel
theorem branchBad : Alias.checked 12 either follow = false := by decide +kernel
theorem branchGood : Alias.checked 12 (.jump (.ret [])) follow = true := by decide +kernel
theorem incomplete : Alias.checked 0 (.jump (.ret [])) follow = false := by decide +kernel

theorem reusedTail : Alias.every
    (fun t => (probe t.heap 1 tailView [0]).isSome) base [.reserve 2,.resize 1] =
    true := by decide +kernel
theorem clearedTail : Alias.every
    (fun t => (probe t.heap 1 tailView [0]).isSome) base [.reserve 2,.resize 1,.resize 2] =
    false := by decide +kernel
theorem failedThenMoved : Alias.every
    (fun t => (probe t.heap 1 (head base) [0]).isSome) base [.reserve 2,.reserve 3] =
    false := by decide +kernel
theorem alwaysDetached : Alias.every
    (fun t => (probe t.heap 1 child []).isSome) base [.resize 1,.reserve 3,.resize 5] =
    true := by decide +kernel

end Practical.Hardening.AliasChecks
