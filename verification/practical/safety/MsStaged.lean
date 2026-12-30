import P3GeneralRestore
import MsStack

namespace Practical.Memory.Staged
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Standard.Graph Staging.Publication Serial
open Practical.Cleanup.Publication

-- The serialized image is reusable. The relocation table belongs to
-- each individual evaluation, including a replay from the cache.
def layout (base : Nat) (slot : Nat → Nat) : List Ref → Moved
  | [] => []
  | r::rs => (r,⟨slot rs.length,base+rs.length,0⟩)::layout base slot rs

theorem domainEq (n slot keys) : (layout n slot keys).map Prod.fst = keys := by
  induction keys with
  | nil => rfl
  | cons r rs ih => simp [layout,ih]

theorem separate (n slot keys) : Separate (layout n slot keys) n (n + keys.length) := by
  induction keys with
  | nil => exact ⟨by simp [layout],by simp [layout]⟩
  | cons r rs ih => exact ih.more r _ (Nat.le_add_right _ _)

def fill (h : Heap) (m : Moved) (cs : Graph.Cells) : Heap :=
  let shared := {h.shared with objects := cs ++ h.shared.objects, owners := m.map (fun e => (e.2,0)) ++ h.shared.owners}
  ⟨shared,h.next + m.length⟩

def restore (h : Heap) (slot : Nat → Nat) (v : Staging.Image) := do
  let m := layout h.next slot (keys v.cells)
  let cs ← rebuild m v.cells
  let root ← patch m v.value
  return (fill h m cs,root)

theorem keysFresh {h : Heap} {m cs} (initial : Fresh h)
    (closed : Closed cs m) (sep : Separate m h.next (h.next + m.length)) :
    Fresh (fill h m (rewriteCells m cs)) := by
  intro e inside
  rcases List.mem_append.mp inside with front|rest
  · obtain ⟨⟨r,v⟩,mem,rfl⟩ := List.mem_map.mp front
    obtain ⟨_,hit,eq,_⟩ := address (closed.member (List.mem_map_of_mem (f := Prod.fst) mem))
    exact eq ▸ (sep.range _ hit).2.1
  · exact Nat.lt_of_lt_of_le (initial e rest) (Nat.le_add_right _ _)

theorem point {m cs} (closed : Closed cs m) (v : Value)
    (known : ∀ e ∈ v.references, origin e.2 ∈ keys cs) :
    patch m v = some (rewriteValue m v) := by
  have aux : ∀ xs : List (Nat × Ref), (∀ e ∈ xs, origin e.2 ∈ keys cs) →
      xs.mapM (fun (i,r) => do return (i,← relocate m r)) =
        some (xs.map fun e => (e.1,moved m e.2)) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons e rest ih =>
      obtain ⟨i,r⟩ := e
      intro all
      rw [List.mapM_cons,ih (fun a p => all a (List.mem_cons_of_mem _ p))]
      simp [closed.move (r := r) (all (i,r) List.mem_cons_self)]
  unfold patch
  rw [aux _ known]
  rfl

theorem build {last src vs root ds} (out : Serial.Output last src vs root ds) (slot)
    {h : Heap} (fresh : Fresh h) :
    ∃ cs k m v, cells src ds = some cs ∧ restore h slot ⟨root,cs⟩ = some (k,v) ∧
      Materialized src h k ⟨root,cs⟩ m v := by
  obtain ⟨cs,got,_,nd,_⟩ := serialized out
  obtain ⟨known,covered⟩ := edges out got
  let m := layout h.next slot (keys cs)
  have dom : m.map Prod.fst = keys cs := domainEq ..
  have equal : ∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs := by simp [dom]
  have closed := covered _ equal
  have lens : m.length = (keys cs).length := by rw [← dom,List.length_map]
  have sep : Separate m h.next (h.next+m.length) := by rw [lens]; exact separate ..
  refine ⟨cs,fill h m (rewriteCells m cs),m,rewriteValue m root,got,?_,?_⟩
  · simp only [restore,show layout h.next slot (keys cs) = m from rfl,closed.materialized,point closed root known]
    rfl
  · exact restored out got equal (dom.symm ▸ nd) sep
      ⟨fresh,keysFresh fresh closed sep,rfl,fun _ => 0,rfl⟩

theorem packed {entry c root} (ok : Stack.Paid entry c) (single : c.results = [root]) :
    ∃ last vs, Serial.Output last c.caller vs root (deliver c).owners := by
  obtain ⟨last,vs,_,accepted⟩ := ok
  have pass := ready accepted
  refine ⟨last,vs,?_,fun d mem => (pass.paid.outside d mem).2,pass.paid.separate⟩
  rw [← single]
  exact inventory pass

end Practical.Memory.Staged
