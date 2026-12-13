import VetStorage

/- A specialization's normalized memory effects. Alias bindings name the
   same place, a projection is any contained subview. Scalar computations
   can choose either arm. Allocation failure and bounds traps are terminal.
   All claims below quantify over the caller's memory and actual lengths. -/
namespace VetFn
open VetAccess VetStorage

inductive Place where
  | input (slot : Nat)
  | owned (generation : Nat)
  | part (base : Place)
  deriving DecidableEq, Repr

inductive Body where
  | scalar
  | give (p : Place)
  | use (p : Place) (write : Bool) (rest : Body)
  | alloc (rest : Body)
  | free (p : Place) (rest : Body)
  | branch (left right : Body)
  deriving Repr

-- The caller may pass overlapping subviews, the same argument twice or an
-- empty slice. No assumption of pairwise distinct inputs is made.
structure Caller where
  high : Nat
  initial : Extent
  arg : Nat → View
  fresh : ∀ i, high ≤ i → initial i = 0
  valid : ∀ i, (arg i).id < high ∧ Fits initial (arg i)

def full (h : Extent) (i : Nat) : View := ⟨i,0,h i⟩

-- The result of projecting includes all in-bounds slices. This also covers
-- zero-length views and re-slicing. A failed checked access stops instead.
def Select (c : Caller) (h : Extent) : Place → View → Prop
  | .input x, v => v = c.arg x
  | .owned i, v => v = full h (c.high+i)
  | .part p, v => ∃ w, Select c h p w ∧ v.id = w.id ∧ w.start ≤ v.start ∧
      v.start + v.len ≤ w.start + w.len

def CanAccess (c : Caller) (h : Extent) (p : Place) (write : Bool) :=
  ∀ v, Select c h p v →
    Fits h v ∧ (c.high ≤ v.id → 0 < h v.id) ∧
    (write = true → c.high ≤ v.id) ∧
    ∀ i, i < v.len → 0 < h v.id ∧ v.start + i < h v.id

def install (h : Extent) (id n : Nat) : Extent := fun i => if i = id then n else h i

-- Independent concrete obligations, with no reference to the abstract live
-- set. On normal exit all extents must be restored except a returned owner.
def Pre (c : Caller) (h : Extent) (next : Nat) : Body → Prop
  | .scalar => h = c.initial
  | .give p => ∀ v, Select c h p v → c.high ≤ v.id ∧ Whole h v ∧ drop h v.id = c.initial
  | .use p w b => CanAccess c h p w ∧ Pre c h next b
  | .alloc b => h (c.high+next) = 0 ∧
      ∀ n, 0 < n → Pre c (install h (c.high+next) n) (next+1) b
  | .free p b => ∀ v, Select c h p v → c.high ≤ v.id ∧ Whole h v ∧
      Pre c (drop h v.id) next b
  | .branch a b => Pre c h next a ∧ Pre c h next b

abbrev Owners := List Nat

def available (live : Owners) (write : Bool) : Place → Bool
  | .input _ => !write
  | .owned i => live.contains i
  | .part p => available live write p

def check (live : Owners) (next : Nat) : Body → Bool
  | .scalar => live.isEmpty
  | .give (.owned i) => live == [i]
  | .give _ => false
  | .use p w b => available live w p && check live next b
  | .alloc b => check (next :: live) (next+1) b
  | .free (.owned i) b => live.contains i && check (live.filter (· != i)) next b
  | .free _ _ => false
  | .branch a b => check live next a && check live next b

structure Tracks (c : Caller) (h : Extent) (live : Owners) (next : Nat) : Prop where
  frame : ∀ i, i < c.high → h i = c.initial i
  exactLive : ∀ i, 0 < h (c.high+i) ↔ i ∈ live
  bounded : ∀ i, i ∈ live → i < next

variable {c : Caller} {h : Extent} {live : Owners} {next : Nat}

theorem initial (c : Caller) : Tracks c c.initial [] 0 := by
  constructor
  · intros; rfl
  · intro i; simp [c.fresh _ (Nat.le_add_right c.high i)]
  · simp

theorem restored (t : Tracks c h [] next) : h = c.initial := by
  funext i
  by_cases old : i < c.high
  · exact t.frame _ old
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt old)
    rw [c.fresh _ (by omega)]
    have := t.exactLive j
    simp at this
    omega

theorem spare (t : Tracks c h live next) : h (c.high+next) = 0 := by
  have a := t.exactLive next
  have b := t.bounded next
  exact Nat.eq_zero_of_not_pos (fun h => (Nat.lt_irrefl next) (b (a.mp h)))

theorem allocated (t : Tracks c h live next) {n : Nat} (pos : 0 < n) :
    Tracks c (install h (c.high+next) n) (next::live) (next+1) := by
  constructor
  · intro i small
    simp [install, show i ≠ c.high+next by omega, t.frame i small]
  · intro i
    by_cases eq : i = next
    · simp [install, eq, pos]
    · simp [install, eq, t.exactLive i]
  · intro i mem
    rcases List.mem_cons.mp mem with eq|old
    · omega
    · exact Nat.lt_succ_of_lt (t.bounded _ old)

theorem released (t : Tracks c h live next) (j : Nat) :
    Tracks c (drop h (c.high+j)) (live.filter (· != j)) next := by
  constructor
  · intro i small
    simp [drop, show i ≠ c.high+j by omega, t.frame i small]
  · intro i
    by_cases eq : i = j
    · simp [drop, eq]
    · simp [drop, eq, t.exactLive i]
  · intro i mem
    exact t.bounded i (List.mem_filter.mp mem).1

theorem location (t : Tracks c h live next) (w : Bool) (p : Place)
    (ok : available live w p = true) (v : View) (select : Select c h p v) :
    Fits h v ∧ (c.high ≤ v.id → 0 < h v.id) ∧ (w = true → c.high ≤ v.id) := by
  induction p generalizing v with
  | input x =>
    change v = _ at select
    subst v
    obtain ⟨lt,fit⟩ := c.valid x
    simp [available] at ok
    exact ⟨by simpa [Fits,t.frame _ lt] using fit, by omega, by simp [ok]⟩
  | owned i =>
    change v = _ at select
    subst v
    have mem : i ∈ live := by simpa [available] using ok
    exact ⟨by simp [Fits, full], fun _ => (t.exactLive i).mpr mem, fun _ => Nat.le_add_right ..⟩
  | part p ih =>
    obtain ⟨u,fromU,id,_,hi⟩ := select
    obtain ⟨fit,pos,owned⟩ := ih ok u fromU
    unfold Fits at *
    rw [id]
    exact ⟨Nat.le_trans hi fit,pos,owned⟩

theorem access (t : Tracks c h live next) (w : Bool) (p : Place)
    (ok : available live w p = true) : CanAccess c h p w := by
  intro v sel
  obtain ⟨fit,pos,owned⟩ := location t w p ok v sel
  refine ⟨fit,pos,owned,?_⟩
  unfold Fits at fit
  intros
  omega

theorem owner (t : Tracks c h live next) (i : Nat) (mem : i ∈ live) :
    Whole h (full h (c.high+i)) := by
  simp [Whole,full,Live,Fits,(t.exactLive i).mpr mem]

theorem sound (b : Body) (t : Tracks c h live next) (ok : check live next b = true) :
    Pre c h next b := by
  induction b generalizing h live next with
  | scalar =>
    have empty : live = [] := by simpa [check] using ok
    subst live
    exact restored t
  | give p =>
    cases p with
    | owned i =>
      have one : live = [i] := by simpa [check] using ok
      subst live
      have after := released t i
      simp at after
      rintro v (rfl : v = full h (c.high+i))
      exact ⟨Nat.le_add_right .., owner t i (by simp), restored after⟩
    | _ => simp [check] at ok
  | use p w b ih =>
    obtain ⟨a,bok⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨access t w p a, ih t bok⟩
  | alloc b ih =>
    exact ⟨spare t, fun _ pos => ih (allocated t pos) ok⟩
  | free p b ih =>
    cases p with
    | owned i =>
      simp only [check, Bool.and_eq_true, List.contains_iff_mem] at ok
      rintro v (rfl : v = full h (c.high+i))
      exact ⟨Nat.le_add_right ..,owner t i ok.1,ih (released t i) ok.2⟩
    | _ => simp [check] at ok
  | branch l r il ir =>
    obtain ⟨a,bok⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨il t a,ir t bok⟩

theorem safe_for_all_callers (b : Body) (ok : check [] 0 b = true) :
    ∀ c : Caller, Pre c c.initial 0 b := fun c => sound b (initial c) ok

end VetFn
