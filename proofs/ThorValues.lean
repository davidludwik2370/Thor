import ThorEvaluation

/- Stage 4. Resolved shapes carry their distinct type identity. Values use
   declaration order, omitting padding and representing a shallow reference
   by its identity. Resolution, allocation and library calls are separate. -/
namespace ThorValues
open ThorCore ThorExpr ThorSemantics

inductive Format where
  | half | single | double

def precision : Format → Nat
  | .half => 11 | .single => 24 | .double => 53

def bias : Format → Nat
  | .half => 15 | .single => 127 | .double => 1023

-- q full units followed by r/d. Compare distances to the two neighbours.
def nearest (q r d : Nat) :=
  if r < d-r then q else if d-r < r then q+1 else q + q%2

-- The target only needs a guard bit, a sticky bit and the retained low bit.
def discard (q r half : Nat) :=
  if r ≥ half && (r > half || q%2 == 1) then q+1 else q

theorem rounding (q r h : Nat) (hr : r < h+h) :
    discard q r h = nearest q r (h+h) := by
  unfold discard nearest
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  split <;> split <;> first | omega | split <;> omega

theorem even_tie (q h : Nat) (pos : 0 < h) :
    discard q h h % 2 = 0 := by
  rw [rounding _ _ _ (by omega)]
  simp [nearest]
  omega

inductive Rounded where
  | finite (negative : Bool) (significand : Nat) (scale : Int)
  | infinity (negative : Bool)
  deriving DecidableEq, Repr

-- Magnitude n times 2^e, including signed zero. At the low end clamp
-- the spacing, not the input magnitude. Test overflow *after* rounding.
def convert (target : Bool) (fmt : Format) (neg : Bool) (n : Nat) (e : Int) :=
  let p := precision fmt
  let emin := 1 - (bias fmt : Int)
  let unit := max emin (e + (n.log2 : Int)) - (p-1 : Nat)
  let shift := (unit-e).toNat
  let a := n * 2^(e-unit).toNat
  let v := match shift with
    | 0 => a
    | k+1 =>
        let h := 2^k
        let q := a / (h+h)
        let r := a % (h+h)
        if target then discard q r h else nearest q r (h+h)
  let carry := v ≥ 2^p
  let scale := if carry then unit+1 else unit
  if v == 0 then Rounded.finite neg 0 (emin - (p-1 : Nat))
  else if scale + (p-1 : Nat) > (bias fmt : Int) then .infinity neg
  else .finite neg (if carry then v/2 else v) scale

theorem conversion (fmt : Format) (neg : Bool) (n : Nat) (e : Int) :
    convert true fmt neg n e = convert false fmt neg n e := by
  have same (a k : Nat) :
      discard (a/(2^k+2^k)) (a%(2^k+2^k)) (2^k) =
      nearest (a/(2^k+2^k)) (a%(2^k+2^k)) (2^k+2^k) :=
    rounding _ _ _ (Nat.mod_lt _ (Nat.add_pos_left (Nat.pow_pos (by decide)) _))
  unfold convert
  simp only [↓reduceIte, Bool.false_eq_true,same]

def signed (m : Machine) (residue : Int) :=
  if m.signed && residue ≥ 2^m.high then residue - 2^(m.high+1) else residue

def ipow (native : Bool) (m : Machine) (x : Int) (n : Nat) :=
  let w := m.high+1
  if native then signed m (binary (times w) (bits w 1) (bits w x) n)
  else reprInt m (x^n)

theorem powered (m : Machine) (x : Int) (n : Nat) :
    ipow true m x n = ipow false m x n := by
  simp [ipow, power, reprInt, signed]

-- Preserve operand bits, including NaNs and signed zeros. Odin math.pow
-- itself is an inherited primitive. Distinguish its three entry points.
abbrev MathPow := Nat → Int → Int → Int

def floatPower (native : Bool) (lib : MathPow) (fmt : Format) (x n : Int) :=
  let bytes := match fmt with | .half => 2 | .single => 4 | .double => 8
  if native then
    if bytes = 2 then lib 16 x n else if bytes = 4 then lib 32 x n else lib 64 x n
  else lib (bytes*8) x n

theorem dispatch (lib : MathPow) (fmt : Format) (x y : Int) :
    floatPower true lib fmt x y = floatPower false lib fmt x y := by cases fmt <;> rfl

structure Shape where
  nominal : Nat
  slice : Bool
  stride : Nat
  deriving DecidableEq

def join (a b : Shape) (xs ys : Value) : Option (Shape × Value) :=
  if a = b && a.stride > 0 && xs.length%a.stride == 0 && ys.length%a.stride == 0
  then some (a,xs++ys) else none

theorem extent (a b c : Shape) (xs ys zs : Value) (h : join a b xs ys = some (c,zs)) :
    a = b ∧ c = a ∧ zs = xs ++ ys ∧ zs.length = xs.length + ys.length := by
  unfold join at h
  split at h
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    cases h
    exact ⟨valid.1.1.1,rfl,rfl,List.length_append⟩
  · contradiction

theorem length_copies (xs : Value) (n : Nat) :
    (binary (· ++ ·) [] xs n).length = xs.length*n := by
  rw [repetition]
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.mul_succ,Nat.add_comm]

-- Avoid multiplication until count and size have passed the target guard.
def allowed (native : Bool) (limit len : Nat) (n : Int) : Bool :=
  if native then decide (0 ≤ n ∧ (len = 0 ∨ n.toNat ≤ limit/len))
  else decide (0 ≤ n ∧ len*n.toNat ≤ limit)

theorem size_guard (limit len : Nat) (n : Int) :
    allowed true limit len n = allowed false limit len n := by
  by_cases zero : len = 0
  · simp [allowed,zero]
  simp [allowed,zero,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero),Nat.mul_comm]

-- Each declared field supplies the already resolved operator at its own
-- width. None denotes explicit padding. Reject a truncated or extra field.
abbrev Layout := List (Option (Int → Int → Int))

def record : Layout → Value → Value → Option Value
  | [], [], [] => some []
  | none::fs, xs, ys => record fs xs ys
  | some f::fs, x::xs, y::ys => (record fs xs ys).map (f x y :: ·)
  | _, _, _ => none

def packed (fs : Layout) := fs.filterMap id

theorem padding (fs : Layout) (xs ys : Value) :
    record ((packed fs).map some) xs ys = record fs xs ys := by
  induction fs generalizing xs ys with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | none => exact ih _ _
    | some f =>
      cases xs <;> cases ys <;> simp [packed,record] at ih ⊢ <;> rw [ih]

inductive Compare where
  | lt | le | gt | ge | eq | ne

def compareWith : Compare → Int → Int → Prop
  | .lt => (· < ·) | .le => (· ≤ ·) | .gt => (· > ·)
  | .ge => (· ≥ ·) | .eq => (· = ·) | .ne => (· ≠ ·)

def predicate : Compare → Int → Int → Bool
  | .lt,x,y => decide (x<y) | .le,x,y => decide (x≤y) | .gt,x,y => decide (y<x)
  | .ge,x,y => decide (y≤x) | .eq,x,y => x == y | .ne,x,y => x != y

theorem matching (op : Compare) (a b : Int) :
    predicate op a b = true ↔ compareWith op a b := by
  cases op <;> simp [predicate, compareWith, gt_iff_lt, ge_iff_le]

def flag (b : Bool) : Int := if b then 1 else 0

inductive Op where
  | pack (count stride : Nat)
  | cat (a b : Shape)
  | has (neg : Bool)
  | interval (closed neg : Bool)
  | relation (op : Compare)
  | bytes (limit : Nat)
  | power (m : Machine) (constant : Bool)
  | floating (fmt : Format)
  | fields (fs : Layout)
  | extreme (high slice : Bool)
  | cast (m : Machine)
  | add (m : Machine) (sub : Bool)

-- xs and ys are complete snapshots. The empty second list is used for
-- unary operations. Shapes and constant requirements are resolved inputs.
def operate (native : Bool) (lib : MathPow) : Op → Value → Value → Action Value
  | .pack n stride,xs,[] =>
      if xs.length = n*stride then done xs else stop .rejected
  | .cat a b,xs,ys =>
      match join a b xs ys with | some (_,v) => done v | none => stop .rejected
  | .has neg,[x],xs => applyOp native 1 (.member neg) [[x],xs]
  | .interval closed neg,[v],[lo,hi] =>
      let yes := if native then decide (lo ≤ v) && (if closed then decide (v ≤ hi) else decide (v < hi))
                 else decide (lo ≤ v ∧ (if closed then v ≤ hi else v < hi))
      done [flag (yes != neg)]
  | .relation op,[x],[y] => done [flag (predicate op x y)]
  | .bytes limit,xs,[n] =>
      if allowed native limit xs.length n then applyOp native 8 (.repeatBytes n.toNat) [xs]
      else stop .rejected
  | .power m constant,[x],[n] =>
      if n < 0 then stop (if constant then .rejected else .trap) else done [ipow native m x n.toNat]
  | .floating fmt,[x],[n] => done [floatPower native lib fmt x n]
  | .fields fs,xs,ys =>
      match record (if native then (packed fs).map some else fs) xs ys with
      | some v => done v | none => stop .rejected
  | .extreme hi sl,xs,[] => applyOp native 1 (.extreme hi sl) [xs]
  | .cast m,[x],[] => done [reprInt m x]
  | .add m sub,[x],[y] => done [reprInt m (if sub then x-y else x+y)]
  | _,_,_ => stop .rejected

theorem operators (lib : MathPow) (op : Op) (xs ys : Value) :
    operate true lib op xs ys = operate false lib op xs ys := by
  unfold operate
  split <;> simp [sameOp,size_guard,powered,dispatch,padding]

end ThorValues
