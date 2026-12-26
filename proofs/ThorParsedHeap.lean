import ThorParsedFrame
import ThorPermitOwners
import ThorPlaceMemory

/- An owner is identified by its allocation and generation. A view
   remembers the same pair, even when its extent or permissions differ.
   Erasure drops the generation check only on authorized paths. -/
namespace ThorParsedHeap
open ThorPermitOwners
open ThorRegions (Ref)
open ThorPlaceMemory (Cells copy splice copied savedSize atCell)
set_option maxHeartbeats 2100000

def view (v : Ref) (start count : Nat) (write : Bool) : Option Ref := do
  guard (start + count ≤ v.size ∧ (write → v.writable))
  return {v with base := v.base + start,size := count,writable := write}

theorem subview {v i n w a} (ok : view v i n w = some a) :
    ThorContracts.contained v a ∧ a.slot = v.slot ∧ a.epoch = v.epoch ∧
    a.base = v.base + i ∧ a.size = n ∧ a.writable = w := by
  simp [view,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨h,r⟩,rfl⟩ := ok
  simp [ThorContracts.contained,Nat.add_assoc,h]
  grind

def read (s : State) (v : Ref) : Option Cells := do
  guard (usable s v false)
  let b ← find s v.slot
  return (b.data.drop v.base).take v.size

-- Use the unique matching allocation. Point writes preserve the ticket,
-- unlike moving or resizing. Empty views have no effect.
def write (native : Bool) (v : Ref) (ys : Cells) (b : Block) : Block :=
  if v.slot = b.owner.slot ∧ v.base + ys.length ≤ b.data.length then
    {b with data := if native then copy b.data v.base ys else splice b.data v.base ys}
  else b

theorem writes (v ys b) : write true v ys b = write false v ys b := by
  unfold write
  split
  · rename_i hit
    simp [copied _ _ _ hit.2]
  · rfl

theorem cell (v ys b j) :
    (write true v ys b).data[j]? =
    if v.slot = b.owner.slot ∧ v.base + ys.length ≤ b.data.length ∧
        v.base ≤ j ∧ j < v.base + ys.length then ys[j-v.base]? else b.data[j]? := by
  rw [writes]
  unfold write
  split
  · rename_i hit
    simp [hit.1,hit.2,atCell _ _ _ j hit.2]
  · rename_i miss
    split <;> grind

def put (native : Bool) (s : State) (v : Ref) (ys : Cells) : State :=
  {s with live := s.live.map (write native v ys)}

theorem saved {s} (good : Good s) (v ys) : Good (put false s v ys) := by
  have same (b : Block) : (write false v ys b).owner = b.owner ∧
      (write false v ys b).data.length = b.data.length := by
    unfold write
    split
    · rename_i hit
      exact ⟨rfl,savedSize _ _ _ hit.2⟩
    · exact ⟨rfl,rfl⟩
  constructor
  · simpa only [State.ids,put,List.map_map,Function.comp_def,(same _).1] using good.1
  · intro b m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    simpa only [put,(same x).1,(same x).2] using good.2 x h

-- Lowering a single runtime instruction. An allocator failure is an
-- observable stop with no additional published slot.
inductive Instr where
  | act (a : Action)
  | store (v : Ref) (ys : Cells)
  | failure
  deriving DecidableEq

def run (native : Bool) (s : State) : Instr → Option State
  | .act a => if native then target s (lower a) else step s a
  | .store v ys =>
    if native || (usable s v true && ys.length == v.size) then some (put native s v ys)
    else none
  | .failure => none

theorem operation {s op t} (good : Good s) (ok : run false s op = some t) :
    run true s op = some t ∧ Good t := by
  cases op with
  | failure => contradiction
  | act a => exact ⟨erased good ok,preservation good ok⟩
  | store v ys =>
    simp [run] at ok
    rw [← ok.2]
    exact ⟨by simp [run,put,show write true v ys = write false v ys by funext b; exact writes ..],
      saved good v ys⟩

def series (native : Bool) (s : State) (ops : List Instr) :=
  ops.foldlM (run native) s

theorem sequence {s ops t} (good : Good s) (ok : series false s ops = some t) :
    series true s ops = some t ∧ Good t := by
  induction ops generalizing s with
  | nil => cases ok; exact ⟨rfl,good⟩
  | cons x xs ih =>
    obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨same,next⟩ := operation good h
    obtain ⟨r,done⟩ := ih next rest
    exact ⟨Option.bind_eq_some_iff.mpr ⟨mid,same,r⟩,done⟩

theorem failed (native s rest) :
    series native s (.failure::rest) = none := by simp [series,run]

theorem replaced {s owner t v ys w} (ok : step s (.resize (.ticket owner) ys) = some t)
    (slot : v.slot = owner.slot) (generation : v.epoch = owner.epoch) :
    usable t v w = false := by
  obtain ⟨b,m,rfl⟩ := Option.map_eq_some_iff.mp ok
  have eq := (exactOwner m).2
  cases eq
  exact relocation _ _ _ _ _ _ slot generation
end ThorParsedHeap
