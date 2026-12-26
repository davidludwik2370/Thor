import ThorPermitStorage

/- Each physical generation has one logical slot and epoch. Rows are in
   newest-first order. Do not search past a tombstone to revive an alias.
   Construct the whole 8.8 representation, including names for missing or
   obsolete references. No caller-supplied proof of heap correspondence. -/
namespace ThorCompositeStorage
open ThorRegions (Heap Block Kind)
open ThorPermitStorage (Image Roots Store Allowed replay)
open ThorCompositionPilot (World)
open ThorPlaceMemory (cells)
set_option maxHeartbeats 1400000

structure Ticket where
  slot : Nat
  epoch : Nat
  kind : Kind
  mutable : Bool := true

def lookup : List Ticket → Nat → Option (Nat × Ticket)
  | [],_ => none
  | x::xs,i => if i = x.slot then some (xs.length,x) else lookup xs i

theorem indexed {ts i n x} (hit : lookup ts i = some (n,x)) :
    n < ts.length ∧ x.slot = i ∧ ts.reverse[n]? = some x := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    simp only [lookup] at hit
    split at hit
    · cases hit
      simp_all
    · obtain ⟨lt,eq,atx⟩ := ih hit
      refine ⟨by simp; omega,eq,?_⟩
      rw [List.reverse_cons,List.getElem?_append_left (by simpa using lt),atx]

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n+1

theorem grows {i j} (lt : i < j) : triangle i + i < triangle j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [triangle]
    by_cases eq : i = j
    · subst j; omega
    · have := ih (by omega); omega

def root (ts : List Ticket) : Roots := fun i e =>
  match lookup ts i with
  | some (n,x) => if x.epoch = e then n else ts.length + triangle (i+e) + e
  | none => ts.length + triangle (i+e) + e

theorem classify (ts i e) :
    (root ts i e < ts.length ∧ ∃ x, ts.reverse[root ts i e]? = some x ∧
      x.slot = i ∧ x.epoch = e) ∨ root ts i e = ts.length + triangle (i+e) + e := by
  unfold root
  split
  · rename_i n x hit
    split
    · exact .inl ⟨(indexed hit).1,x,(indexed hit).2.2,(indexed hit).2.1,by assumption⟩
    · exact .inr rfl
  · exact .inr rfl

theorem unique (ts i e j f) (eq : root ts i e = root ts j f) : i = j ∧ e = f := by
  rcases classify ts i e with ⟨lt,x,h,rfl,rfl⟩ | outside
  · rcases classify ts j f with ⟨_,y,g,rfl,rfl⟩ | outside
    · rw [eq,g] at h
      cases h
      exact ⟨rfl,rfl⟩
    · omega
  · rcases classify ts j f with ⟨lt,_⟩ | other
    · omega
    · rcases Nat.lt_trichotomy (i+e) (j+f) with l | m | r
      · have := grows l; omega
      · have : triangle (i+e) = triangle (j+f) := congrArg triangle m
        omega
      · have := grows r; omega

def heap (ts : List Ticket) (w : World) : Heap := fun i =>
  match lookup ts i with
  | none => ⟨0,.bytes,0,0,false,false⟩
  | some (g,t) =>
    let size := (cells w g).length
    ⟨t.epoch,t.kind,size,size,w.state.memory.heap.alive g,t.mutable⟩

theorem image (ts w) : Image (root ts) (heap ts w) w := by
  refine ⟨unique ts,?_⟩
  intro i
  unfold heap root
  cases hit : lookup ts i with
  | none => simp
  | some p => rcases p with ⟨g,t⟩; simp

-- A complete timeline records every generation, including retired
-- activations. A newly allocated slot must advance its logical epoch.
def ordered : List Ticket → Bool
  | [] => true
  | x::xs => xs.all (fun y => y.slot != x.slot || y.epoch < x.epoch) && ordered xs

theorem newer {ts t g} (ok : ordered (t::ts)) {prev}
    (was : lookup ts t.slot = some (g,prev)) : prev.epoch < t.epoch := by
  have mem := List.mem_reverse.mp (List.mem_of_getElem? (indexed was).2.2)
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 prev mem
  simpa [(indexed was).2.1] using h

structure Batch where
  pureFn : Bool
  layout : ThorLocalAccess.LayoutOf
  tickets : List Ticket
  stores : List Store

def Valid (b : Batch) (w : World) :=
  b.tickets.length = w.state.memory.heap.live.length ∧ ordered b.tickets ∧
  ∀ s ∈ b.stores, Allowed b.pureFn b.layout (heap b.tickets w) s

def check (b : Batch) (w : World) :=
  b.tickets.length == w.state.memory.heap.live.length && ordered b.tickets &&
    b.stores.all fun s =>
      (ThorPermitAccess.inspect b.pureFn b.layout (heap b.tickets w) s.use).isNone &&
      s.use.kind == .write && s.data.length == s.use.ref.size

theorem checked (b w) : check b w ↔ Valid b w := by
  simp [check,Valid,Allowed,List.all_eq_true,Option.isNone_iff_eq_none,
    ThorPermitAccess.exact,and_assoc]

def perform (native : Bool) (b : Batch) (w : World) :=
  if check b w then replay native (root b.tickets) w b.stores else none

theorem stores (b w) :
    perform true b w = perform false b w ∧
    (Valid b w ↔ ∃ u, perform true b w = some u ∧ Image (root b.tickets) (heap b.tickets w) u) := by
  by_cases yes : Valid b w
  · obtain ⟨u,a,d,r⟩ := ThorPermitStorage.sequence (image b.tickets w) _ yes.2.2
    simp [perform,(checked ..).mpr yes,a,d,r,yes]
  · simp [perform,checked,yes]

end ThorCompositeStorage
