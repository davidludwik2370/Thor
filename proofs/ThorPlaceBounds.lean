import ThorExpressionSlots
import ThorIndexStorage

/- Core 8.4. Offsets below count logical storage cells. The stride in
   the captured descriptor maps a logical element to its complete range.
   Endpoints admit the length, element addresses do not. -/
namespace ThorPlaceBounds
open ThorExpressions (Value)
open ThorFrontInfer (Ty)
open ThorTyped (Config)
open ThorIndexStorage (Width)
open ThorSemantics (offset)

structure Area where
  root : Nat
  first : Nat
  count : Nat
  writable : Bool
  deriving DecidableEq, Repr

structure Frame where
  root : Nat
  first : Nat
  length : Nat
  stride : Nat
  writable : Bool
  deriving DecidableEq, Repr

def Area.endPos (a : Area) := a.first + a.count
def Frame.endPos (v : Frame) := v.first + v.length*v.stride
def frame (a : Area) : Frame := ⟨a.root,a.first,1,a.count,a.writable⟩

-- A descriptor is a snapshot, not a reference to a variable containing
-- one. Use the backing generation and physical offset for alias identity.
def encode (t : Ty) (v : Frame) : Value :=
  ⟨t,[v.root,v.first,v.length,v.stride,if v.writable then 1 else 0]⟩

def decode (v : Value) : Option Frame := do
  let [r,b,n,d,w] := v.cells | none
  guard (0 ≤ r && 0 ≤ b && 0 ≤ n && 0 ≤ d && (w == 0 || w == 1))
  return ⟨r.toNat,b.toNat,n.toNat,d.toNat,w == 1⟩

theorem snapshot (t v) : decode (encode t v) = some v := by
  rcases v with ⟨_,_,_,_,b⟩
  cases b <;> simp [encode,decode,guard]

def pointer (t : Ty) (a : Area) := encode t (frame a)
def location (v : Value) : Option Area := do
  let f ← decode v
  guard (f.length == 1)
  return ⟨f.root,f.first,f.stride,f.writable⟩

theorem captured (t a) : location (pointer t a) = some a := by
  simp [location,pointer,snapshot,frame,guard]

-- Native layout resolution has already chosen the integer type.
-- Reject a malformed payload before selecting a signed or unsigned path.
def key (c : Config) (v : Value) : Option Width := do
  let [n] := v.cells | none
  let m ← ThorScalarOps.width c.word v.ty
  if ¬ThorScalarOps.inside m.machine n then none else
  if m.signed then
    if h : -(2^127) ≤ n ∧ n < 2^127 then some (.signed n h.1 h.2) else none
  else
    if h : n.toNat < 2^128 then some (.unsigned n.toNat h) else none

theorem keyValue {c v k} (ok : key c v = some k) :
    v.cells = [ThorIndexStorage.integer k] := by
  unfold key at ok
  cases h : v.cells with
  | nil => simp [h] at ok
  | cons n ns =>
    cases ns with
    | cons => simp [h] at ok
    | nil =>
      cases mode : ThorScalarOps.width c.word v.ty with
      | none => simp [h,mode] at ok
      | some m =>
        by_cases fits : ThorScalarOps.inside m.machine n
        · simp [h,mode,fits] at ok
          split at ok
          · split at ok <;> cases ok
            rfl
          · rename_i neg
            split at ok <;> cases ok
            have pos : 0 ≤ n := by
              simp [ThorScalarOps.inside,ThorScalarOps.Mode.machine,neg] at fits
              exact fits.1
            simp [ThorIndexStorage.integer,Int.toNat_of_nonneg pos]
        · simp [h,mode,fits] at ok

def fits (c : Config) (n : Nat) := n < 2^c.high ∧ n < 2^127
instance (c n) : Decidable (fits c n) := by unfold fits; infer_instance

def logical (norm : Bool) (n : Nat) (z : Int) :=
  let j := if norm then offset n z else z
  if 0 ≤ j ∧ j ≤ n then some j.toNat else none

def bound (native : Bool) (c : Config) (n : Nat) (k : Width) :=
  let z := ThorIndexStorage.integer k
  if fits c n then
    if native then
      if !c.fromEnd && z < 0 then none else ThorIndexStorage.checked c.high n k
    else logical c.fromEnd n z
  else none

theorem boundSame (c n k) : bound true c n k = bound false c n k := by
  by_cases h : fits c n
  · simp only [bound,h,ite_true,Bool.false_eq_true,ite_false,
      (ThorIndexStorage.machine c.high n h.1 h.2 k).1]
    cases c.fromEnd
    · by_cases neg : ThorIndexStorage.integer k < 0
      · simp [neg,logical,Int.not_le_of_gt neg]
      · simp [logical,offset,neg]
    · simp [logical]
  · simp [bound,h]

def index (b : Bool) (c : Config) (v : Frame) (k : Width) : Option Area := do
  let i ← bound b c v.length k
  if i < v.length then some ⟨v.root,v.first+i*v.stride,v.stride,v.writable⟩ else none

def endpoint (b : Bool) (c : Config) (n missing : Nat) : Option Width → Option Nat
  | none => some missing
  | some k => bound b c n k

def slice (b : Bool) (c : Config) (v : Frame) (l h : Option Width) : Option Frame := do
  if ¬fits c v.length then none else
  let lo ← endpoint b c v.length 0 l
  let hi ← endpoint b c v.length v.length h
  if lo ≤ hi then some ⟨v.root,v.first+lo*v.stride,hi-lo,v.stride,v.writable⟩ else none

theorem indexSame (c v k) : index true c v k = index false c v k := by
  simp only [index,boundSame]

theorem sliceSame (c v l h) : slice true c v l h = slice false c v l h := by
  have eq (n d) : endpoint true c n d = endpoint false c n d := by
    funext arg; cases arg <;> simp [endpoint,boundSame]
  simp only [slice,eq]

-- A projected field cannot silently consume cells of the next element.
def field (a : Area) (off size : Nat) : Option Area :=
  if off+size ≤ a.count then some {a with first := a.first+off,count := size} else none

theorem fieldInside {a off size out} (ok : field a off size = some out) :
    out.root = a.root ∧ out.writable = a.writable ∧ a.first ≤ out.first ∧ out.endPos ≤ a.endPos := by
  unfold field at ok
  split at ok <;> cases ok
  simp_all [Area.endPos,Nat.add_assoc]

theorem indexInside {b c v k a} (ok : index b c v k = some a) :
    a.root = v.root ∧ a.writable = v.writable ∧ v.first ≤ a.first ∧
      a.count = v.stride ∧ a.endPos ≤ v.endPos := by
  cases hb : bound b c v.length k with
  | none => simp [index,hb] at ok
  | some j =>
    by_cases hj : j < v.length
    · simp [index,hb,hj] at ok
      subst a
      have p := Nat.mul_le_mul_right v.stride (show j+1 ≤ v.length from hj)
      simp only [Nat.add_mul,Nat.one_mul] at p
      simp [Frame.endPos,Area.endPos,Nat.add_assoc,p]
    · simp [index,hb,hj] at ok

theorem endpointLe {b c n d k y} (hd : d ≤ n) (ok : endpoint b c n d k = some y) : y ≤ n := by
  cases k with
  | none => simp [endpoint] at ok; omega
  | some k =>
    simp only [endpoint] at ok
    cases b <;> try rw [boundSame] at ok
    all_goals
      simp only [bound,Bool.false_eq_true,ite_false,logical] at ok
      split at ok <;> try contradiction
      cases norm : c.fromEnd <;> simp [norm] at ok <;> omega

theorem sliceInside {b c v l h u} (ok : slice b c v l h = some u) :
    u.root = v.root ∧ u.writable = v.writable ∧ u.stride = v.stride ∧
    v.first ≤ u.first ∧ u.endPos ≤ v.endPos := by
  by_cases size : fits c v.length
  · simp [slice,size,Option.bind_eq_some_iff] at ok
    obtain ⟨lo,_,hi,eh,le,rfl⟩ := ok
    have lim := endpointLe (Nat.le_refl _) eh
    have p := Nat.mul_le_mul_right v.stride lim
    have eq : lo*v.stride+(hi-lo)*v.stride = hi*v.stride := by
      rw [← Nat.add_mul, Nat.add_sub_of_le le]
    simp [Frame.endPos,Nat.add_assoc,eq,p]
  · simp [slice,size] at ok

end ThorPlaceBounds
