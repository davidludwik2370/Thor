import P3GeneralCollection

namespace Production.Standard.General.Arithmetic
open PartC Control
set_option autoImplicit false
variable {α β : Type} {p : Project α}

-- An alias has already resolved to its target. Identical layouts are
-- insufficient to combine separately declared types. A typed source
-- cannot be changed just because an expected type is also available.
def common [DecidableEq β] (left right context : Option β) : Option β := do
  let t ← left <|> right <|> context
  guard (left.all (· = t) && right.all (· = t))
  return t

theorem compatible [DecidableEq β] (a b : β) (c) :
    common (some a) (some b) c = some a ↔ a = b := by
  unfold common
  change ((guard (decide (a = a) && decide (b = a)) : Option Unit) >>= fun _ => some a) = some a ↔ a = b
  by_cases h : b = a
  · subst b
    simp [guard]
  · simp [guard,h,Ne.symm h,show (failure : Option Unit) = none from rfl]

-- A native leaf is a whole native operation, including vector or matrix
-- operations when the operator is defined there. A record expansion
-- or array of such records recurses in layout order. Explicit padding
-- contributes neither a read nor an arithmetic result.
inductive Layout (β : Type) where
  | atom (t : β)
  | padding
  | array (n : Nat) (item : Layout β)
  | record (fields : List (Layout β))

mutual
def leaves (supported : β → Bool) : Layout β → Option (List β)
  | .padding => some []
  | .atom t => if supported t then some [t] else none
  | .array n item => do
    let one ← leaves supported item
    return (List.replicate n one).flatten
  | .record fields => fieldsOf supported fields
def fieldsOf (supported : β → Bool) : List (Layout β) → Option (List β)
  | [] => some []
  | x::xs => do
    let a ← leaves supported x
    let b ← fieldsOf supported xs
    return a ++ b
end

theorem padding (s : β → Bool) (xs) :
    leaves s (.record (.padding::xs)) = leaves s (.record xs) := by
  simp [leaves,fieldsOf]

-- The two input lists are projections of complete operands. The
-- conversion back to a record initializes padding by the native rule.
-- A stopped component prevents executing every later component.
def combine (op : β → α → α → Term α) :
    List β → List α → List α → Term α
  | [],[],[] => skip
  | t::ts,a::xs,b::ys => .bind (op t a b) fun
    | [v] => .bind (combine op ts xs ys) fun tail => values (v::tail)
    | _ => Choice.bad
  | _,_,_ => Choice.bad

def binary (left right : Term α) (op : α → α → Term α) : Term α :=
  collect [left,right] fun
    | [[x],[y]] => op x y
    | _ => Choice.bad

def update (place rhs : Term α) (load : α → Term α)
    (op store : α → α → Term α) : Term α :=
  binary place rhs fun whereTo right =>
    .bind (load whereTo) fun
    | [left] => .bind (op left right) fun
      | [result] => store whereTo result
      | _ => Choice.bad
    | _ => Choice.bad

theorem snapshot {place rhs h n xs dest right k j l ys left a
    zs result b c ws exit e f} {load : α → Term α} {op store : α → α → Term α}
    (captured : Arguments p [place,rhs] h n xs [[dest],[right]] k j)
    (read : Runs p (load dest) k j ys (.normal [left]) l a)
    (computed : Runs p (op left right) l a zs (.normal [result]) b c)
    (stored : Runs p (store dest result) b c ws exit e f) :
    Runs p (update place rhs load op store) h n (xs ++ (ys ++ (zs ++ ws))) exit e f := by
  unfold update binary
  apply captured.thenRun
  apply bind read
  apply bind computed
  exact stored

-- Rejection of a known negative exponent precedes execution. For a
-- signed runtime exponent this trap does not depend on either the
-- assertion switch or the bounds policy. Unsigned high bits are data.
def legalExponent (constant : Option Int) := constant.all (· ≥ 0)
def pow {w : Nat} (signed : Bool) (site : Site) (x y : BitVec w) : Term (BitVec w) :=
  if signed && y.msb then trap site "negative integer exponent"
  else values [x ^ y.toNat]

theorem unsigned {w : Nat} (site : Site) (x y : BitVec w) :
    pow false site x y = values [Calls.Arithmetic.digits x w y.toNat] := by
  rw [Calls.Arithmetic.digits_correct _ _ _ y.isLt]
  rfl

theorem signed {w : Nat} (site : Site) (x y : BitVec w) :
    pow true site x y =
    match Calls.Arithmetic.signedPower x y with
    | some v => values [v]
    | none => trap site "negative integer exponent" := by
  rw [Calls.Arithmetic.power_correct]
  unfold pow
  cases y.msb <;> rfl

end Production.Standard.General.Arithmetic
