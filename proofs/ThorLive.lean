import ThorFrames

/- A ticket identifies one lifetime, not an address. The target uses a
   possibly sparse ticket space. Any number of those tickets can have
   the same machine address over time. A dead ticket is never reissued.
   A scalar cell below is one resolved element, not a byte pointer. -/
namespace ThorLive

structure Naming where
  atTarget : Nat → Nat
  inverse : Nat → Option Nat
  left : ∀ i, inverse (atTarget i) = some i
  right : ∀ j i, inverse j = some i → atTarget i = j

theorem Naming.injective (r : Naming) {x y} (h : r.atTarget x = r.atTarget y) : x = y := by
  have e := r.left x
  rw [h,r.left] at e
  exact (Option.some.inj e).symm

structure Block where
  data : List Int
  allocator : Nat
  mutable : Bool
  deriving DecidableEq, Repr

abbrev Heap := Nat → Option Block

structure View where
  ticket : Nat
  base : Nat
  size : Nat
  writable : Bool
  whole : Bool
  deriving DecidableEq, Repr

def ref (r : Naming) (v : View) : View := {v with ticket := r.atTarget v.ticket}

def image (r : Naming) (h : Heap) : Heap := fun j => (r.inverse j).bind h
def observe (r : Naming) (h : Heap) : Heap := fun i => h (r.atTarget i)

theorem recover (r h) : observe r (image r h) = h := by
  funext i
  simp [observe,image,r.left]

theorem live_iff (r : Naming) (h : Heap) (j : Nat) (b : Block) :
    image r h j = some b ↔ ∃ i, r.atTarget i = j ∧ h i = some b := by
  constructor
  · intro ok
    obtain ⟨i,hi,hb⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨i,r.right j i hi,hb⟩
  · rintro ⟨i,rfl,hb⟩
    simp [image,r.left,hb]

theorem aliases (r : Naming) (a b : View) :
    (ref r a).ticket = (ref r b).ticket ↔ a.ticket = b.ticket :=
  ⟨r.injective,fun h => congrArg r.atTarget h⟩

def valid (v : View) (b : Block) :=
  v.base ≤ b.data.length && v.size ≤ b.data.length - v.base &&
  (!v.writable || b.mutable)

def payload (h : Heap) (v : View) : Option (List Int) := do
  let b ← h v.ticket
  guard (valid v b)
  return (b.data.drop v.base).take v.size

def locate (h : Heap) (v : View) (i : Nat) (write : Bool) : Option (Block × Nat) := do
  let b ← h v.ticket
  guard (valid v b && i < v.size && (!write || v.writable))
  return (b,v.base+i)

theorem permitted {h v i w b j} (ok : locate h v i w = some (b,j)) :
    h v.ticket = some b ∧ j = v.base+i ∧ j < b.data.length ∧
    (w → v.writable ∧ b.mutable) := by
  simp [locate,valid,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,live,⟨a,z,m,ix,perm⟩,rfl,rfl⟩ := ok
  exact ⟨live,rfl,by omega,by intro hw; specialize perm hw; simp_all⟩

theorem lookup (r : Naming) (h v i w) :
    locate (image r h) (ref r v) i w = locate h v i w := by
  simp only [locate,ref,image,r.left,valid]; rfl

theorem copy_region (r : Naming) (h v) :
    payload (image r h) (ref r v) = payload h v := by
  simp only [payload,ref,image,r.left,valid]; rfl

def project (v : View) (lo hi : Nat) (w : Bool) : Option View :=
  if lo ≤ hi ∧ hi ≤ v.size then
    some ⟨v.ticket,v.base+lo,hi-lo,v.writable && w,false⟩
  else none

theorem projected {v u : View} {lo hi w} (ok : project v lo hi w = some u) :
    u.ticket = v.ticket ∧ u.whole = false ∧ (u.writable → v.writable) ∧
    v.base ≤ u.base ∧ u.base + u.size ≤ v.base + v.size := by
  unfold project at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl,fun hw => (Bool.and_eq_true_iff.mp hw).1,by simp,by dsimp; omega⟩
  · contradiction

-- The view can cover every element without acquiring release authority.
def owner (h : Heap) (v : View) : Option Block := do
  guard v.whole
  let b ← h v.ticket
  guard (v.base == 0 && v.size == b.data.length)
  return b

theorem cannot_take {v u : View} {lo hi w} (ok : project v lo hi w = some u) (h) :
    owner h u = none := by
  simp [owner,(projected ok).2.1,guard]

def borrow (v : View) : View := {v with writable := false, whole := false}

theorem borrowed (h : Heap) (v : View) (i : Nat) :
    owner h (borrow v) = none ∧ locate h (borrow v) i true = none := by
  simp [borrow,owner,guard,locate]

abbrev Patch := Nat × Option Block

def put (h : Heap) (p : Patch) : Heap := fun i => if i = p.1 then p.2 else h i

def install (h : Heap) (ps : List Patch) := ps.foldl put h

def translate (r : Naming) (p : Patch) : Patch := (r.atTarget p.1,p.2)

theorem put_image (r : Naming) (h : Heap) (p : Patch) :
    put (image r h) (translate r p) = image r (put h p) := by
  funext j
  by_cases eq : j = r.atTarget p.1
  · simp [image,put,translate,eq,r.left]
  · simp [image,put,translate,eq]
    cases inv : r.inverse j with
    | none => rfl
    | some i =>
      have ne : i ≠ p.1 := fun e => eq ((r.right j i inv).symm.trans (congrArg _ e))
      simp [put,ne]

theorem installs (r : Naming) (h : Heap) (ps : List Patch) :
    install (image r h) (ps.map (translate r)) = image r (install h ps) := by
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    simp only [install,List.map_cons,List.foldl_cons,put_image]
    exact ih _

theorem released (h : Heap) (v : View) (i : Nat) (w) :
    locate (put h (v.ticket,none)) v i w = none := by
  simp [locate,put]

-- Both relocation and a whole-owner handoff retire the old ticket.
-- In-place extension without relocation is a different operation.
theorem replaced (h : Heap) (v : View) (fresh : Nat) (b : Block)
    (ne : fresh ≠ v.ticket) :
    let t := install h [(v.ticket,none),(fresh,some b)]
    t v.ticket = none ∧ t fresh = some b ∧
    (∀ i w, locate t v i w = none) ∧
    (∀ j, j ≠ fresh → j ≠ v.ticket → t j = h j) := by
  simp [install,put,Ne.symm ne,locate]
  intros
  simp_all

-- Ordered destinations are kept even if the two views overlap.
theorem written {h v i b j} (_access : locate h v i true = some (b,j))
    (x : Int) (u : View) (n : Nat) (aliasAt : locate h u n false = some (b,j))
    (same : u.ticket = v.ticket) :
    let t := put h (v.ticket,some {b with data := b.data.set j x})
    (locate t u n false).bind (fun (c,k) => c.data[k]?) = some x := by
  have info := permitted aliasAt
  simp [locate,guard,info.1] at aliasAt
  split at aliasAt
  · rename_i ok
    simp [locate,guard,put,same,valid,info.2.1] at *
    simp_all
  · contradiction

end ThorLive
