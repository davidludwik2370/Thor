import StorageClone
import StorageResizeChecks

namespace Practical.Storage.GraphChecks
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open Practical.Storage.Checks Aliases
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

-- Two records with one embedded pointer each. Processing an allocation
-- once by address would skip the differently typed field at offset zero.
def recTy : Ground := .declared (site,[])
def ptrTy : Ground := .pointer false recTy
def schema : Table :=
  [(recTy,⟨.record [ptrTy],⟨8,8⟩,[0]⟩),(ptrTy,⟨.pointer recTy,⟨8,8⟩,[]⟩)]
def left : Ref := ⟨1,1,0⟩
def right : Ref := ⟨2,2,0⟩
def make (a b : Ref) : Heap :=
  (claim (claim start 1 1 (Standard.Graph.pointer a)).2 2 2 (Standard.Graph.pointer b)).2
def cycleHeap := make right left
def root : Aliases.Node := (left,recTy)
def visits : List Aliases.Node := [(right,ptrTy),(right,recTy),(left,ptrTy),root]

-- Ground.same uses propositional transport. Exercise this decoder as
-- executable regressions, separate from the kernel theorem inventory.
-- two_types
#guard
    audited cycleHeap schema 63 6 root = some visits ∧
    check cycleHeap schema 63 [root] visits ∧ recordedEdges cycleHeap schema 8 visits ∧
    ¬recordedEdges cycleHeap schema 4 visits

-- incomplete
#guard
    audited cycleHeap schema 63 5 root = none ∧
    audited cycleHeap schema 7 6 root = none ∧
    ¬check cycleHeap schema 63 [root] visits.tail ∧
    ¬check cycleHeap schema 63 [root] [root,(right,recTy)] ∧
    ¬check cycleHeap schema 63 [root] []

-- changed
#guard
    let gone := retire cycleHeap right
    let reused := (claim gone 2 2 (Standard.Graph.pointer left)).2
    ¬check gone schema 63 [root] visits ∧ ¬check reused schema 63 [root] visits ∧
    audited reused schema 63 10 root = none ∧
    (audited (make left left) schema 63 10 root).isSome ∧
    audited (make {right with offset := 1} left) schema 63 10 root = none

-- intervening_store
#guard
    let p := Standard.Graph.pointer left
    let self := (writeWindow 8 cycleHeap (Standard.Graph.view 8 left) 0 p).getD start
    audited self schema 63 6 root = some [(left,ptrTy),root] ∧
    ¬check cycleHeap schema 63 [root] [(left,ptrTy),root] ∧
    check self schema 63 [root] [(left,ptrTy),root]

-- present_vs_ticket
#guard
    let a : AccessPath := ⟨binder,[],Standard.Graph.view 8 right,some 2,[]⟩
    let reticket := Standard.Flow.reissue cycleHeap right 2
    check reticket schema 63 [root] visits ∧
    (selected reticket a).life (idOf a) = .dead ∧
    (selected cycleHeap a).life (idOf a) = .live

end Practical.Storage.GraphChecks
