import FnCycles
import CleanupEmit
import P3GeneralLoanEvents

namespace Practical.CheckedFn.Reader
open PartC Production Production.Standard Production.Standard.General
open Flow History Safety History.SourcePlace.Calls.Replay
open Practical.Cleanup Publication Program
set_option autoImplicit false

-- A body over an infinite input domain. The caller may supply any
-- subview (including an empty one) and any initial counter. The loop
-- can read the borrowed bytes arbitrarily often or return at any visit.
def loop : Machine where
  Control := Handle × Nat
  pointerBytes := 8
  positive := by decide
  start := fun _ => none
  next arg i :=
    if i == 0 then .load (source (.local 0)) arg.1.window 0 arg.1.window.size "bytes"
      (fun _ => (arg.1,arg.2+1))
    else .stop (.returned [])

def planFor : Review.Plan loop where
  labels := ⟨fun q _ => [path (.local 0) (show Handle × Nat from q.2).1],fun _ _ => []⟩
  fork := fun _ => true
  covers := by
    intro _ i
    cases i with
    | zero => exact .inl rfl
    | succ => exact .inr ⟨rfl,rfl⟩
  output q _ := some ⟨[],q.1,[]⟩

def admissible (h : Heap) (v : Handle) :=
  v.epoch.isSome ∧ (path (.local 0) v).current h ∧ v.window.present h.shared

def reader (h : Heap) : Coverage.Source loop (Handle × Nat) where
  rules := {p := planFor}
  valid x := admissible h x.1
  beginAt x := (h,x)

def region (h : Heap) (v : Handle) : Kernel.Region loop := fun q ds =>
  decide (q.1 = h ∧ (show Handle × Nat from q.2).1 = v) && ds.isEmpty

def prior {A : Type} (h : Heap) (table : List (Ref × A)) :=
  ∀ x ∈ table, x.1.generation < h.next

variable {h : Heap} {v : Handle}

theorem earlier {A : Type} {table : List (Ref × A)} (good : prior h table) :
    old h.next table = table ∧ Functions.added h.next table = [] := by
  induction table with
  | nil => exact ⟨rfl,rfl⟩
  | cons a more ih =>
    have now := good a List.mem_cons_self
    obtain ⟨keep,none⟩ := ih (fun _ inside => good _ (.tail _ inside))
    unfold old at keep
    unfold Functions.added at none
    simp [old,Functions.added,now,Nat.not_le.mpr now,keep,none]

theorem restored (objects : Fresh h) (tickets : prior h h.shared.owners) :
    Review.stable h h ∧ Publication.accepts h h [] [] ⟨[],h,[]⟩ := by
  obtain ⟨a,b⟩ := earlier (h := h) (table := h.shared.objects) objects
  obtain ⟨c,d⟩ := earlier tickets
  constructor
  · simp [Review.stable,a,c]
  · have ok : frame h (deliver ⟨[],h,[]⟩) := by
      simp only [frame,Publication.deliver,a,b,c,d]
      simp
      exact fun x y hit => decide_eq_true (objects (x,y) hit)
    unfold Publication.accepts
    rw [ok]
    rfl

theorem repeated (admitInput : admissible h v) (i : Nat) :
    Review.test planFor h (h,show Handle × Nat from (v,i)) [] (region h v) 0 := by
  obtain ⟨epoch,current,block,cell,fits⟩ := admitInput
  change h.shared.owners.lookup (Production.origin v.window.base) = v.epoch at current
  have pass : (readable h v.window 0 v.window.size).isSome := by
    simp [readable,cell,fits,guard]
  change (true && (readable h v.window 0 v.window.size).isSome &&
    (v.window == v.window && v.epoch.isSome &&
      h.shared.owners.lookup (Production.origin v.window.base) == v.epoch) &&
    (some ([] : Pure.Ledger)).any (region h v (h,show Handle × Nat from (v,i+1)))) = true
  simp [region,pass,epoch,current]

theorem universal (objects : Fresh h) (tickets : prior h h.shared.owners)
    (inhabited : admissible h v) : Coverage.accept (reader h) := by
  refine ⟨⟨(v,0),inhabited⟩,?_⟩
  rintro ⟨w,n⟩ good
  refine ⟨region h w,⟨0,?_⟩,?_⟩
  · change (decide (h = h ∧ w = w) && true) = true
    simp
  · rintro ⟨k,c⟩ ds here
    change (decide (k = h ∧ (show Handle × Nat from c).1 = w) && ds.isEmpty) = true at here
    obtain ⟨⟨rfl,same⟩,rfl⟩ := (by simpa using here :
      (k = h ∧ (show Handle × Nat from c).1 = w) ∧ ds = [])
    have pair : ∃ i, c = (show Handle × Nat from (w,i)) := ⟨_,Prod.ext same rfl⟩
    obtain ⟨i,rfl⟩ := pair
    have facts := restored objects tickets
    exact ⟨0,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,facts.1⟩,repeated (v := w) good i⟩,facts.2⟩⟩

end Practical.CheckedFn.Reader
