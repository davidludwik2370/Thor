import ThorElabTypes

/- Field projection uses logical cells. Size, alignment and reflection
   use native byte offsets. Explicit blank fields advance both cursors.
   The word size and maximum natural alignment come from the target ABI. -/
namespace ThorElabLayout
open ThorTyped (Config)
open ThorFrontInfer (Ty)
set_option maxHeartbeats 1500000

structure Size where
  bytes : Nat
  alignment : Nat
  cells : Nat
  deriving DecidableEq, Repr

structure ABI where
  cfg : Config
  maxAlign : Nat
  deriving DecidableEq, Repr

def word (abi : ABI) := abi.cfg.bytes

def scalar (abi : ABI) (bytes : Nat) (cells := 1) : Size :=
  ⟨bytes,max 1 (min bytes abi.maxAlign),cells⟩

-- Pointers, view descriptors and procedure handles use the cell encodings
-- of 8.4 and 8.6. Recursion through a pointer ends at the pointer.
def primitive (abi : ABI) (t : Ty) : Option Size :=
  match ThorFrontInfer.underlying t with
  | .atom n false =>
    let b := ThorScalarOps.storageName n
    if let some m := ThorScalarOps.plainWidth abi.cfg.word b then
      some (scalar abi (m.bits / 8))
    else match b with
      | "bool" | "b8" => some (scalar abi 1)
      | "b16" | "f16" => some (scalar abi 2)
      | "b32" | "f32" => some (scalar abi 4)
      | "b64" | "f64" => some (scalar abi 8)
      | "typeid" | "rawptr" => some (scalar abi (word abi))
      | _ => none
  | .wrap "^" _ | .wrap "[^]" _ => some (scalar abi (word abi) 5)
  | .wrap "[]" _ => some ⟨2 * word abi,word abi,5⟩
  | .arg "proc" _ _ | .arg "fn" _ _ => some (scalar abi (word abi) 3)
  | _ => none

def array (count : Nat) (elem : Size) : Size :=
  ⟨count*elem.bytes,elem.alignment,count*elem.cells⟩

structure Field where
  name : String
  ty : Ty
  size : Size
  deriving DecidableEq, Repr

structure Position where
  field : Field
  byte : Nat
  cell : Nat
  deriving DecidableEq, Repr

structure Cursor where
  bytes : Nat := 0
  alignment : Nat := 1
  cells : Nat := 0
  deriving DecidableEq, Repr

structure Format where
  packed : Bool := false
  overlap : Bool := false
  minimum : Nat := 1
  deriving DecidableEq, Repr

def pad (n a : Nat) := if n % a == 0 then n else n + (a - n % a)
def align (n a : Nat) := n - n%a + (if n%a == 0 then 0 else a)

theorem roundTrip (n a : Nat) (ha : 0 < a) : align n a = pad n a := by
  have small := Nat.mod_lt n ha
  have le := Nat.mod_le n a
  simp only [align,pad,beq_iff_eq]
  split <;> omega

theorem fits (n a : Nat) : n ≤ pad n a := by unfold pad; split <;> omega

theorem aligned (n a : Nat) (ha : 0 < a) : pad n a % a = 0 := by
  rw [← roundTrip _ _ ha]
  have eq : n - n%a = a * (n / a) := by have := Nat.mod_add_div n a; omega
  unfold align
  rw [eq]
  split <;> simp

def boundary (m : Format) (f : Field) :=
  if m.packed then 1 else max 1 f.size.alignment

def offset (m : Format) (s : Cursor) (f : Field) : Position :=
  ⟨f,if m.overlap then 0 else pad s.bytes (boundary m f),if m.overlap then 0 else s.cells⟩

def next (m : Format) (s : Cursor) (f : Field) : Cursor :=
  let p := offset m s f
  ⟨max s.bytes (p.byte+f.size.bytes), max s.alignment (boundary m f),
    max s.cells (p.cell+f.size.cells)⟩

def finish (m : Format) (s : Cursor) : Size :=
  let a := max 1 (max m.minimum s.alignment)
  ⟨pad s.bytes a,a,s.cells⟩

-- Source layout follows declaration order from the current prefix.
def positions (m : Format) (s : Cursor) : List Field → List Position
  | [] => []
  | f::fs => offset m s f :: positions m (next m s f) fs

def size (m : Format) (fs : List Field) := finish m (fs.foldl (next m) {})

-- The emitter places fields into a reversed table and rounds off the
-- last field before calculating the element stride.
def push (m : Format) (s : Cursor) (acc : List Position) :
    List Field → Size × List Position
  | [] =>
    let a := max 1 (max m.minimum s.alignment)
    (⟨align s.bytes a,a,s.cells⟩,acc.reverse)
  | f::fs =>
    let a := boundary m f
    let byte := if m.overlap then 0 else align s.bytes a
    let cell := if m.overlap then 0 else s.cells
    let u := Cursor.mk (max s.bytes (byte+f.size.bytes)) (max s.alignment a)
      (max s.cells (cell+f.size.cells))
    push m u (⟨f,byte,cell⟩::acc) fs

theorem placement (m s acc fs) :
    push m s acc fs = (finish m (fs.foldl (next m) s),acc.reverse ++ positions m s fs) := by
  induction fs generalizing s acc with
  | nil => simp [push,finish,positions,roundTrip _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Nat.le_max_left 1 _))]
  | cons f fs ih =>
    have h : 0 < boundary m f := by unfold boundary; split <;> omega
    simp [push,roundTrip _ _ h,ih,positions,next,offset]

theorem layout (m fs) : push m {} [] fs = (size m fs,positions m {} fs) := by
  rw [placement]; rfl

theorem declared (m s fs) : (positions m s fs).map Position.field = fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => simp [positions,offset,ih]

theorem extent (m : Format) (s : Cursor) (fs : List Field) :
    let u := fs.foldl (next m) s
    s.bytes ≤ u.bytes ∧ s.cells ≤ u.cells := by
  induction fs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons f fs ih =>
    have h := ih (next m s f)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) h.1,Nat.le_trans (Nat.le_max_left ..) h.2⟩

theorem bounded (m s fs p) (mem : p ∈ positions m s fs) :
    let u := fs.foldl (next m) s
    p.byte + p.field.size.bytes ≤ u.bytes ∧ p.cell + p.field.size.cells ≤ u.cells := by
  induction fs generalizing s with
  | nil => contradiction
  | cons f fs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · have le := extent m (next m s f) fs
      exact ⟨Nat.le_trans (Nat.le_max_right ..) le.1,Nat.le_trans (Nat.le_max_right ..) le.2⟩
    · exact ih _ h

theorem after (m s fs p) (plain : m.overlap = false) (mem : p ∈ positions m s fs) :
    s.bytes ≤ p.byte ∧ s.cells ≤ p.cell := by
  induction fs generalizing s with
  | nil => contradiction
  | cons f fs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simpa [offset,plain] using fits s.bytes (boundary m f)
    · have later := ih _ h
      exact ⟨Nat.le_trans (Nat.le_max_left ..) later.1,Nat.le_trans (Nat.le_max_left ..) later.2⟩

theorem separate (m s f fs p) (plain : m.overlap = false)
    (mem : p ∈ positions m (next m s f) fs) :
    let q := offset m s f
    q.byte + f.size.bytes ≤ p.byte ∧ q.cell + f.size.cells ≤ p.cell := by
  have h := after _ _ _ _ plain mem
  exact ⟨Nat.le_trans (Nat.le_max_right ..) h.1,Nat.le_trans (Nat.le_max_right ..) h.2⟩

end ThorElabLayout
