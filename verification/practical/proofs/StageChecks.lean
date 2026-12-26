import StageOrder
import StageHost
import StageImage
import P3HostTests

namespace Practical.Stage.Checks
open PartC Production Production.Standard Production.Standard.General
open Source.Sequence.Fold.Prerequisites
open Production.Host.Tests
set_option autoImplicit false

def key (i : Nat) : Callee := (("tasks",i,i+1),[])
def graph : Rule Nat where
  inputs := fun k => if k = key 0 then [] else [key 0]
  compute := fun k vs => match vs with
    | [] => some (.value 41)
    | [.value x] => some (.value (x+k.1.2.1))
    | _ => none

def book (ids : List Nat) : Ledger Nat :=
  ⟨ids.map key,fun k => .value (41+k.1.2.1)⟩

theorem diamond :
    Legal graph (book [0,1,2]) ∧ Legal graph (book [0,2,1]) ∧
    ¬Legal graph (book [1,0,2]) ∧ ¬Legal graph (book [0,1,0,2]) := by
  have laws : ∀ a b, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) → Legal graph (book [0,a,b]) := by
    intro a b order
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;>
      simp only [book,List.map_cons,List.map_nil,List.forall_mem_cons,graph] <;> decide +kernel
  refine ⟨laws 1 2 (by simp),laws 2 1 (by simp),?_,?_⟩
  · intro ok
    have bad := ok.earlier (key 1) (by decide) (key 0) (by decide)
    exact (by decide : ¬(book [1,0,2]).rank (key 0) < (book [1,0,2]).rank (key 1)) bad
  · exact fun ok => (by decide : ¬(book [0,1,0,2]).order.Nodup) ok.once

def query := ThorShipReads.Query.file "seed" "bytes"
def read (n : Nat) := HostTrace.Event.read query (.data [n])
def world (n : Nat) : ThorShipReads.World := fun _ => some (.data [n])

theorem conflict :
    HostTrace.fits (world 1) [read 1,read 1] ∧
    ¬HostTrace.fits (world 2) [read 1] ∧
    ¬∃ w, HostTrace.fits w [read 1,read 2] := by
  refine ⟨by simp [HostTrace.fits,read,world],?_,?_⟩
  · exact fun ok => (by decide : (world 2 query) ≠ some (.data [1])) (ok _ _ (by exact List.mem_cons_self))
  · rintro ⟨w,ok⟩
    have bad := HostTrace.coherent (q := query) (v := .data [1]) (v' := .data [2]) ok
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    contradiction

theorem order :
    HostTrace.observe (world 1) (.ask query (fun _ => both)) =
      some [read 1,.ran place [emit x],.ran place [emit y]] ∧
    [emit x,emit y] ≠ [emit y,emit x] := by
  have doneX : Host.result (action x) = some (done x) := Host.finished.mpr ⟨2,rfl⟩
  have doneY : Host.result (action y) = some (done y) := Host.finished.mpr ⟨2,rfl⟩
  refine ⟨?_,by decide⟩
  simp [HostTrace.observe,world,both,doneX,doneY,checked,Host.answer,done,next,read]

def old : Ref := ⟨7,9,0⟩
def dest : Ref := ⟨7,1,0⟩
def img : Staging.Image := ⟨⟨"row",[1],[(0,old)]⟩,[(old,x)]⟩
def caller : Heap := ⟨{heap.shared with objects := [(dest,x)],owners := [(dest,0)]},2⟩

theorem rebuilt :
    Staging.Rebuild img heap caller [(old,dest)] ⟨"row",[1],[(0,dest)]⟩ ∧
    ¬Staging.Rebuild img caller caller [(old,dest)] ⟨"row",[1],[(0,dest)]⟩ ∧
    ¬Staging.Rebuild img heap caller [(old,dest)] img.value := by
  refine ⟨⟨?_,?_,by decide,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  · constructor <;> simp [img,Graph.keys,Graph.children,Production.Authority.handles,x,old,Production.origin]
  · constructor <;> simp [dest,caller,heap]
  · simp [img,Graph.keys,old,Production.origin]
  · simp only [img,Graph.rewriteCells,List.map_cons,List.map_nil,List.forall_mem_singleton]
    rfl
  · exact fun _ mem => by cases List.mem_singleton.mp mem; exact ⟨0,rfl⟩
  · intro r small
    have ne : r ≠ dest := by intro eq; subst r; contradiction
    simp [caller,heap,ne]
  · intro bad
    exact (by decide : ¬caller.next ≤ dest.generation) (bad.fresh.range _ List.mem_cons_self).1
  · intro bad
    have eq := bad.root
    contradiction

end Practical.Stage.Checks
