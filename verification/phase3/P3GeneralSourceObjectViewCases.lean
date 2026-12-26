import P3GeneralSourceObjectCases

namespace Production.Standard.General.Source.Raw.Tests.ObjectCases
open PartC (Ref Value)
open Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

def child : Ref := ⟨6,2,0⟩
def second : Ref := ⟨0,3,0⟩
def third : Ref := ⟨0,4,0⟩
def numbers (xs : List Nat) : Value :=
  ⟨"ints",xs.flatMap fun n => (Pilot.encode (BitVec.ofNat 64 n)).bits,[]⟩

def pair (x y : Value) := (claim (claim initial 5 0 x).2 6 0 y).2

def view (p : Ref) (n : Nat) : Value :=
  {numbers [0,n] with references := [(0,p)]}

def views := "Root::struct{left:[]int,right:[]int,picked:^int}"
def bundle (p : Ref) :=
  let b := overwrite 8 (Graph.node 40 0) 0 (view p 2)
  let c := overwrite 8 b 16 (view (Objects.plus p 8) 2)
  overwrite 8 c 32 (Graph.pointer (Objects.plus p 8))

def values := numbers [0,1,2,3,4]
def source := pair (bundle (Objects.plus child 8)) values

def exact (h : Heap) (r : Ref) (v : Value) :=
  (h.shared.objects.lookup r).any fun old =>
    old.bits == v.bits && old.references.length == v.references.length &&
    v.references.all fun (i,q) => old.references.lookup i == some q

def broad := original "b.deepclone(x)" "Root" views
def cleanup := original "b.deepfree(x)" "Root" views

-- Two overlapping subranges and an interior pointer share one new
-- allocation. Neither element outside their union is observable.
#guard ok (pass one source broad) fun d h =>
  d == some second && h.next == 5 && exact h second (bundle third) &&
  exact h third (numbers [1,2,3]) && exact h child values &&
  ok (pass (Sharing.pointer second) h cleanup) fun k after =>
    k.isNone && after.shared == source.shared && after.next == h.next
#guard fault (pass one source broad {failAfter := some 1}) .allocationFailed {source with next := 4}
#guard ok (pass one source broad) fun _ h =>
  fault (pass (Sharing.pointer second) h cleanup {refused := [third]}) .freeFailed (retire h second)
#guard ok (pass one source broad) fun _ h =>
  fault (pass (Sharing.pointer second) h cleanup {refused := [second]}) .freeFailed (retire h third)
#guard (pass one source cleanup).isNone

-- Field zero and its enclosing record deliberately have the same
-- address. Using only that address as a visited key drops a pointer.
def link := "R::struct{field:^int,also:^int}"
def twins (r : Ref) := {numbers [0,0] with references := [(0,r),(8,r)]}
#guard ok (pass one (pair (twins child) (numbers [9])) (original "b.deepclone(x)" "R" link))
  fun d h => d == some second && h.next == 5 && exact h second (twins third) &&
    exact h third (numbers [9])

def root (v : Value) := (claim initial 5 0 v).2
def slice := original "b.deepclone(x)" "[]int" ""
def dynamic := original "b.deepclone(x)" "[dynamic]int" ""
def text := original "b.deepclone(x)" "string" ""
def empty := root (numbers [0,0])
#guard ok (pass one empty slice) fun d h =>
  d == some copied && h.next == 3 && exact h copied (numbers [0,0])
#guard ok (pass one (pair (view child 0) values) slice) fun d h =>
  d == some second && h.next == 5 && exact h second (view third 0) &&
    (h.shared.objects.lookup third).any (·.bits == [0])
#guard ok (pass one (pair (view (Objects.plus child 8) 4) values) text) fun d h =>
  d == some second && exact h third ⟨"str",[1,0,0,0],[]⟩
def badNil := root (numbers [0,1])
#guard fault (pass one badNil slice) .invalidData badNil
#guard fault (pass one badNil text) .invalidData badNil
def huge := root (numbers [0,2^60])
#guard fault (pass one huge slice) .sizeOverflow huge
def badCap := root (numbers [0,4,2,0,0])
#guard fault (pass one badCap dynamic) .invalidData badCap
def storage (p : Ref) := {numbers [0,2,4,0,0] with references := [(0,p)]}
#guard ok (pass one (pair (storage child) values) dynamic) fun d h =>
  d == some second && exact h second (storage third) && exact h third (numbers [0,1,0,0])

-- A local slot measures bytes. A nested slice measures elements.
def localSlot : Option Bool := do
  let v ← Slot.headerImage ⟨child,16,true,some 0⟩
  let w ← Slot.headerImage ⟨third,16,true,none⟩
  return ok (pass one (pair v values) slice) fun d h =>
    d == some second && exact h second w && exact h third (numbers [0,1])
#guard localSlot == some true

def pieces (len : Nat) : List Objects.Region :=
  [⟨child,len,8,len⟩,⟨Objects.plus child 8,8,8,8⟩,⟨Objects.plus child 8,0,8,0⟩]
#guard match Objects.organize (pieces 8) with
  | .error .unsupportedReference => true
  | _ => false
#guard match Objects.organize (pieces 16) with
  | .ok gs => gs == [⟨child,16,8⟩]
  | _ => false
#guard match Objects.organize (pieces 8).dropLast with
  | .ok gs => gs.length == 2
  | _ => false

end Production.Standard.General.Source.Raw.Tests.ObjectCases
