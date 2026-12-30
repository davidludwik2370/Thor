import StorageOperations
import StorageGraphChecks

namespace Practical.Storage.TypeChecks
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open Practical.Storage.Checks GraphChecks Typed Operations
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def second : Site := ("store.thor",3,4)
def parent : Ground := .declared (second,[])
def tree : Table := (parent,⟨.record [ptrTy,recTy],⟨16,8⟩,[0,8]⟩)::schema
def labels : Labels := fun ty => if ty = parent then [site,second] else [site]
def inner := fieldAt tree labels parent buf 1 second recTy binder true

-- selection
#guard
    inner.isSome ∧ (inner.map fun y => y.path.allocation.base.offset) = some 8 ∧
    (inner.bind fun y => fieldAt tree labels recTy y 0 site ptrTy binder false).isSome ∧
    (inner.bind fun y => fieldAt tree labels ptrTy y 0 site ptrTy binder false).isNone ∧
    (fieldAt tree labels parent buf 1 site recTy binder true).isNone ∧
    (fieldAt tree labels parent buf 1 second ptrTy binder true).isNone ∧
    (fieldAt tree labels parent buf 2 site recTy binder true).isNone

-- fabricated_offset
#guard
    (fieldAt ((parent,⟨.record [ptrTy,recTy],⟨16,8⟩,[0,0]⟩)::schema)
      labels parent buf 1 second recTy binder true).isNone ∧
    (fieldAt tree labels parent {buf with used := 15} 1 second recTy binder true).isNone

-- representation
#guard
    (typedAt tree recTy ⟨recTy,"rec",8⟩ buf binder 0 false).isSome ∧
    (typedAt tree recTy ⟨ptrTy,"ptr",8⟩ buf binder 0 false).isNone ∧
    (typedAt tree recTy ⟨recTy,"rec",4⟩ buf binder 0 false).isNone ∧
    (typedAt tree recTy ⟨recTy,"rec",8⟩ buf binder 1 false).isNone

def col : Column := ⟨buf,ints,2,true,binder⟩
def other : Column := ⟨⟨row,8,8,127⟩,ints,1,false,binder⟩
def both (i : Nat) := [col,other].mapM fun c => fetch c i

theorem zipped :
    (both 0).isSome ∧ ((both 0).map fun xs => xs.map fun x => idOf x.path) =
      some [idOf current,idOf row] ∧
    ((both 0).map fun xs => xs.map fun x => x.path.allocation.mutable) = some [true,false] ∧
    (fetch col 1).isSome ∧ (both 1).isNone := by decide +kernel

def write (i : Nat) (n : Nat) : Operations.Write := ⟨buf,fun _ => none,i,8,⟨"byte",[n],[]⟩⟩
def peek (ws : List (Option Operations.Write)) (i : Nat) := do
  let h ← assign moved ws
  let v ← h.shared.objects.lookup replacement.base
  v.bits[i]?

theorem ordered :
    peek [some (write 1 4),none,some (write 1 5)] 1 = some 5 ∧
    peek [some (write 1 4),some (write 2 5),none] 1 = some 4 ∧
    (assign moved [some (write 16 7)]).isNone ∧
    (assign moved [some {(write 1 4) with permission := fun _ => some site}]).isNone ∧
    (assign outer.2 [some (write 1 4)]).isNone := by decide +kernel

theorem malformed :
    ready moved buf ∧ ¬ready moved {buf with used := 33} ∧
    ¬ready moved {buf with limit := 31} ∧ ¬ready moved {buf with baseAlignment := 0} ∧
    ¬ready outer.2 buf := by decide +kernel

def staticHeap : Heap := {moved with shared := {moved.shared with owners := []}}
def staticPath := stamp staticHeap binder [] {replacement with mutable := false,owner := none}

theorem constant :
    ready staticHeap {buf with path := staticPath} ∧
    (readable staticHeap staticPath.allocation 0 8).isSome ∧
    ¬Standard.Flow.endable staticHeap staticPath.allocation ∧
    (writeWindow 8 staticHeap staticPath.allocation 0 (Pilot.encode 1)).isNone ∧
    (staticPath.borrow binder [] 0 1 true).isNone ∧
    (staticPath.borrow binder [] 0 1 false).isSome := by decide +kernel

theorem bounds :
    ThorValues.allowed true 16 0 128 ∧ ¬ThorValues.allowed true 16 0 (-1) ∧
    ThorValues.allowed true 16 8 2 ∧ ¬ThorValues.allowed true 16 8 3 ∧
    scaled 8 3 16 = none ∧ scaled 0 128 16 = some 0 := by decide +kernel

end Practical.Storage.TypeChecks
