import P3GeneralRowAppend

/- Reserve before transferring ownership. A successful append returns
   one, a refused append zero. The caller holds a writable descriptor
   and supplies the allocator response only when the backing must grow.
   Project the descriptor onto storage, block image and logical rows. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists
open PartC Control
set_option autoImplicit false

def demand (v : Value) (xs : List Window) :=
  Grow.target (v.bits.length/16) xs.length 1 true

structure State where
  heap : Heap
  outer : Option Window
  block : Value
  rows : List Window

def State.valid (s : State) := Loaded s.heap s.outer s.block s.rows
def State.need (s : State) := demand s.block s.rows * 16

def attempt (s : State) (w : Window) (response : Option Nat) : Option (Bool × State) := do
  let (ok,h,storage,v) := Space.reserve s.heap s.outer s.block s.need response
  if !ok then return (false,s)
  let block ← storage
  let t ← w.owner
  let raw ← physical w
  let k ← writeWindow 8 (Flow.reissue h w.base t) block (s.rows.length*16) raw
  return (true,⟨k,storage,Production.overwrite 8 v (s.rows.length*16) raw,
    s.rows ++ [Flow.successor w t]⟩)

-- These are input requirements. No premise assumes that a store succeeds
-- or that the result owns the row.
def Allowed (s : State) (response : Option Nat) :=
  s.need < 2^63 ∧
  (s.block.bits.length < s.need → ∀ key, response = some key →
    Space.Accessible s.heap s.outer ∧ Space.Grantable s.heap key)

variable {s : State} {w : Window} {response : Option Nat}

theorem required (loaded : s.valid) :
    s.rows.length*16 + 16 ≤ s.need ∧
      (s.block.bits.length < s.need ↔ s.rows.length*16 = s.block.bits.length) := by
  obtain ⟨le,width,_⟩ := loaded.shape
  unfold State.need demand Grow.target
  split
  · omega
  · simp only [↓reduceIte]
    omega

theorem noRefusal (loaded : s.valid) (room : s.rows.length*16 < s.block.bits.length) :
    s.need ≤ s.block.bits.length :=
  Nat.le_of_not_lt (fun lt => Nat.ne_of_lt room ((required loaded).2.mp lt))

def Accepted (s : State) (w : Window) (after : State) :=
  after.valid ∧ after.outer.isSome ∧
  after.block.bits.length = max s.block.bits.length s.need ∧
  (∃ t, w.owner = some t ∧ after.rows = s.rows ++ [Flow.successor w t]) ∧
  ¬Authority.CanEnd after.heap w ∧
  after.heap.shared.objects.lookup w.base = s.heap.shared.objects.lookup w.base ∧
  (∀ u ∈ s.rows, after.heap.shared.objects.lookup u.base = s.heap.shared.objects.lookup u.base) ∧
  (Fresh s.heap → Fresh after.heap) ∧
  (Space.Accessible s.heap s.outer → Space.Accessible after.heap after.outer)

theorem proceed (loaded : s.valid) (incoming : Incoming s.heap s.outer s.rows w)
    (allow : Allowed s response) (yes : s.need ≤ s.block.bits.length ∨ response.isSome) :
    ∃ after, attempt s w response = some (true,after) ∧ Accepted s w after := by
  have step := Space.realizes allow.2
  generalize r : Space.reserve s.heap s.outer s.block s.need response = z at step
  obtain ⟨ok,h,storage,v⟩ := z
  change Space.Reserve _ _ _ _ ok h storage v at step
  cases ok with
  | false =>
    have short := (Space.refusal step).1
    rcases yes with le|sent
    · omega
    · cases response <;> simp [Space.reserve,Nat.not_le_of_lt short] at sent r
  | true =>
    have kept := reserved loaded step allow.1
    have extent := Space.available step
    have fits : s.rows.length*16 + 16 ≤ v.bits.length :=
      by rw [extent]; exact Nat.le_trans (required loaded).1 (Nat.le_max_right _ _)
    cases storage with
    | none =>
      have empty : v = Space.vacant := kept.backing
      simp [empty,Space.vacant] at fits
    | some block =>
      obtain ⟨arg,entry⟩ := retained incoming step
      obtain ⟨t,owner,_⟩ := incoming.full.1.2.2.1
      obtain ⟨raw,image⟩ := encodable incoming
      obtain ⟨write,next,payload,gone⟩ := insert kept arg owner image fits
      let b := Production.overwrite 8 v (s.rows.length*16) raw
      refine ⟨⟨written h block w t b,some block,b,_⟩,?_,next,rfl,?_,⟨t,owner,rfl⟩,gone,
        payload.trans entry,?_,fun fresh => freshWrite (Space.freshAfter step fresh) _ _ _ _,?_⟩
      · simp [attempt,r,owner,image,write,b]
      · have width := (layout (q := capture w.base w 0) image).2.1
        exact (overwriteSize 8 _ _ _ (by rwa [width])).trans extent
      · intro u mem
        obtain ⟨held,other⟩ := kept.owned u mem
        have before := loaded.owned u mem
        exact (prior held (other block rfl) (incoming.separate u mem) t b).2.trans
          (Space.frame before.1 before.2 step).2.2.1
      · exact (Space.preserved loaded.backing step).2

theorem refused (loaded : s.valid) (full : s.rows.length*16 = s.block.bits.length) (w) :
    attempt s w none = some (false,s) := by
  have lt := (required loaded).2.mpr full
  simp [attempt,Space.reserve,Nat.not_le_of_lt lt]

end Production.Standard.General.Resolved.Core.Transfer.Lists
