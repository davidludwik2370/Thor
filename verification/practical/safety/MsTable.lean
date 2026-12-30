import MsInspect
import StorageSets

namespace Practical.Memory.Table
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Storage
set_option autoImplicit false
open Inspect

-- Keys are resolved equality classes. A matched string keeps the first
-- backing and ticket. Removing/replacing a slot never releases its value.
structure Slot where
  key : List Slice
  payload : List Slice
  deriving DecidableEq

abbrev Rows := Nat → Option Slot
abbrev DB := Ref → Rows

def write (db : DB) (header : Handle) (id : Nat) (x : Option Slot) : DB :=
  fun r j => if r = header.window.base ∧ j = id then x else db r j

def putAt (db : DB) (header : Handle) (id : Nat) (x : Slot) : DB :=
  let was := db header.window.base id
  write db header id (some ⟨(was.map Slot.key).getD x.key,x.payload⟩)

def lookupOK (h : Heap) (header : Handle) (query : List Slice) (rows : List Slot) :=
  Loans.available h (path (.local 0) header) && query.all (ok h) &&
    rows.all (fun r => r.key.all (ok h))

variable {h : Heap} {a b : Handle} {db : DB} {j i : Nat} {x y : Slot}

theorem shared (alias : a.window.base = b.window.base) (old : db a.window.base j = some x) :
    putAt db a j y b.window.base j = some ⟨x.key,y.payload⟩ ∧
    write db a j none b.window.base j = none := by
  simp [putAt,write,← alias,old]

theorem distinct (away : b.window.base ≠ a.window.base ∨ i ≠ j) {v} :
    write db a j v b.window.base i = db b.window.base i := by
  rcases away with h|h <;> simp [write,h]

def covered (db : DB) (header : Handle) (rows : List Slot) :=
  ∀ j x, db header.window.base j = some x → x ∈ rows

theorem insertCoverage {rows} (prev : covered db a rows) :
    covered (putAt db a j y) a
      (⟨((db a.window.base j).map Slot.key).getD y.key,y.payload⟩ :: rows) := by
  intro k z hit
  by_cases eq : k = j
  · subst k
    simp [putAt,write] at hit
    subst z
    cases db a.window.base j <;> exact .head _
  · exact List.mem_cons_of_mem _ (prev k z (by simpa [putAt,write,eq] using hit))

theorem inspected {keys rows}
    (cover : covered db b rows) (pass : lookupOK h b keys rows) :
    active h (path (.local 0) b) ∧ (∀ s ∈ keys, current h s) ∧
    ∀ i x, db b.window.base i = some x → ∀ s ∈ x.key, current h s := by
  obtain ⟨⟨header,query⟩,all⟩ := Bool.and_eq_true_iff.mp pass |>.imp_left Bool.and_eq_true_iff.mp
  exact ⟨Loans.live.mp header,fun _ k => read (List.all_eq_true.mp query _ k),
    fun i r m _ k => read (List.all_eq_true.mp (List.all_eq_true.mp all _ (cover i r m)) _ k)⟩

-- Replacing an equal key through a shallow alias cannot mask an expired
-- stored key. The query can still be valid in the very same state.
theorem original {ws : List Window} {s : Slice} {w : Window} {rows keys}
    (alias : a.window.base = b.window.base) (old : db a.window.base j = some x)
    (key : s ∈ x.key) (member : w ∈ ws) (ended : sameAllocation w.base s.ptr.window.base)
    (cover : covered (putAt db a j y) b rows) :
    ¬lookupOK (Arena.after h ws) b keys rows := by
  intro yes
  have all := (Bool.and_eq_true_iff.mp yes).2
  have actual := cover j _ (shared (y := y) alias old).1
  exact (arena.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ actual) s key)).2 w member ended

theorem detached {s : Slice} (old : db a.window.base i = some x)
    (seen : s ∈ x.payload) (pass : x.payload.all (ok h)) :
    write db a i none a.window.base i = none ∧ current h s ∧
      ¬ok (retire h s.ptr.window.base) s ∧ db a.window.base i = some x :=
  ⟨by simp [write],read (List.all_eq_true.mp pass _ seen),
    revoked (w := s.ptr.window) ⟨rfl,rfl⟩,old⟩

end Practical.Memory.Table
