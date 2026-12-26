import ThorExpressions

/- The operators here have already been resolved. In particular a call,
   a field layout, a user overload and the inherited floating library
   have identities before the expression is lowered. -/
namespace ThorExpressionOps
open ThorFrontInfer (Ty)
open ThorExpressions
open ThorScalarOps (Binary Unary width)
open ThorLocalTyping (atom intLiteral boolean)
open ThorValues (MathPow Format Compare)
abbrev Word := ThorTyped.WordSize
abbrev Cells := List Int
abbrev Payload := List Cells

-- Stage 4's aggregate semantics is in declaration order, with a shallow
-- reference represented by a single identity. Preserve the boundaries of
-- results even when one of them is itself empty or has several cells.
def attach : Shape → Payload → Option Pack
  | [],[] => some []
  | t::ts,x::xs => (attach ts xs).map (⟨t,x⟩ :: ·)
  | _,_ => none

theorem exactPack {ts xs vs} (h : attach ts xs = some vs) :
    vs.map Value.ty = ts ∧ vs.map Value.cells = xs := by
  induction ts generalizing xs vs with
  | nil => cases xs <;> simp [attach] at h; simp [← h]
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rest,ok,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [(ih ok).1,(ih ok).2]

def select {α : Type} : List Bool → List α → List α
  | true::ms,x::xs => x :: select ms xs
  | false::ms,_::xs => select ms xs
  | _,_ => []

theorem project {α β : Type} (f : α → β) (ms xs) :
    (select ms xs).map f = select ms (xs.map f) := by
  induction ms generalizing xs with
  | nil => cases xs <;> rfl
  | cons b ms ih => cases b <;> cases xs <;> simp [select,ih]

-- Fixed-width and exact operations have different overflow behavior.
-- A count is independently typed for shifts. Contextual constants have
-- a representation check before admission, including folded expressions.
inductive Op where
  | constant (toTy : Ty) (val : Int)
  | implicitInt (src dst : Ty)
  | cast (src dst : Ty)
  | rounded (dst : Ty) (negative : Bool) (mantissa : Nat) (scale : Int)
  | toFloat (src dst : Ty)
  | negateBool
  | unary (t : Ty) (kind : Unary)
  | binary (t count : Ty) (kind : Binary)
  | relation (t : Ty) (kind : Compare)
  | fpow (t : Ty)
  | repeatString (t count : Ty) (limit : Nat) (countFirst : Bool)
  | stringPlus (t : Ty)
  | concat (left right result : Ty) (stride : Nat)
  | pack (t elem : Ty) (count stride : Nat)
  | fields (t : Ty) (layout : ThorValues.Layout)
  | has (t bag : Ty) (neg : Bool)
  | interval (t : Ty) (closed neg : Bool)
  | extreme (bag t : Ty) (high optional : Bool)
  | selectResults (ts : Shape) (mask : List Bool)
  | unpack (t : Ty) (fields : Shape) (sizes : List Nat)

def signatureOf : Op → Sig
  | .constant t _ | .rounded t .. => ⟨[],[t]⟩
  | .cast x t | .implicitInt x t | .toFloat x t => ⟨[x],[t]⟩
  | .negateBool => ⟨[boolean],[boolean]⟩
  | .unary t _ => ⟨[t],[t]⟩
  | .binary t u _ => ⟨[t,u],[t]⟩
  | .relation t _ => ⟨[t,t],[boolean]⟩
  | .fpow t | .fields t _ | .stringPlus t => ⟨[t,t],[t]⟩
  | .repeatString t c _ first => ⟨if first then [c,t] else [t,c],[t]⟩
  | .concat x y t _ => ⟨[x,y],[t]⟩
  | .pack t e n _ => ⟨List.replicate n e,[t]⟩
  | .has t b _ => ⟨[t,b],[boolean]⟩
  | .interval t .. => ⟨[t,t,t],[boolean]⟩
  | .extreme b t _ opt => ⟨[b],if opt then [t,boolean] else [t]⟩
  | .selectResults ts ms => ⟨ts,select ms ts⟩
  | .unpack t ts _ => ⟨[t],ts⟩

def pieces : List Nat → Cells → Option Payload
  | [],[] => some []
  | [],_ => none
  | n::ns,xs => if n ≤ xs.length then
    (pieces ns (xs.drop n)).map (xs.take n :: ·) else none

theorem allCells {ns xs ys} (ok : pieces ns xs = some ys) :
    ys.flatten = xs ∧ ys.map List.length = ns := by
  induction ns generalizing xs ys with
  | nil => cases xs <;> simp [pieces] at ok; simp [ok]
  | cons n ns ih =>
    by_cases h : n ≤ xs.length
    · simp [pieces,h] at ok
      obtain ⟨tail,ht,rfl⟩ := ok
      simp [(ih ht).1,(ih ht).2,Nat.min_eq_left h]
    · simp [pieces,h] at ok

def legacy (b : Bool) (lib : MathPow) (op : ThorValues.Op) (x y : Cells) :
    Except ThorSemantics.Stop Cells := (ThorValues.operate b lib op x y {}).1

theorem prior (lib op x y) : legacy true lib op x y = legacy false lib op x y := by
  simp only [legacy,ThorValues.operators]

abbrev Answer := Except ThorSemantics.Stop Payload
def scalar (v : Option Int) : Answer :=
  match v with | some n => .ok [[n]] | none => .error .rejected
def single (v : Except ThorSemantics.Stop Cells) : Answer := v.map (fun xs => [xs])

-- Preserve an IEEE payload across conversions and math.pow calls. A
-- multi-cell dyadic triple cannot be consumed as one raw operand.
def bits (fmt : Format) (v : ThorValues.Rounded) : Int :=
  let unit := 2^(ThorValues.precision fmt - 1)
  let bias := ThorValues.bias fmt
  let sign := fun (neg : Bool) => if neg then (2*bias+2)*unit else 0
  match v with
  | .infinity neg => sign neg + (2*bias+1)*unit
  | .finite neg m e =>
      if m < unit then sign neg + m
      else sign neg + (e + (ThorValues.precision fmt - 1 : Nat) + bias).toNat*unit + (m-unit)

def rounded (b : Bool) (t : Ty) (neg : Bool) (n : Nat) (e : Int) : Answer :=
  match ThorScalarOps.format t with
  | none => .error .rejected
  | some fmt => .ok [[bits fmt (ThorValues.convert b fmt neg n e)]]

def hasExtent (t : Ty) (stride : Nat) (xs : Cells) : Bool :=
  match ThorFrontInfer.underlying t with
  | .wrap "[]" _ => stride > 0 && xs.length % stride == 0
  | .wrap k _ => (ThorLocalTyping.arrayLength k).any (fun n => xs.length == n * stride)
  | _ => false

def perform (b : Bool) (w : Word) (lib : MathPow) : Op → Payload → Answer
  | .constant t n,[] => scalar (ThorScalarOps.coerce b w intLiteral t n)
  | .implicitInt x t,[[n]] => scalar (ThorScalarOps.coerce b w x t n)
  | .cast src t,[[n]] =>
    if src == intLiteral then scalar (ThorScalarOps.coerce b w src t n)
    else scalar ((width w t).map fun m => ThorScalarOps.repr b m.machine n)
  | .rounded t neg n e,[] => rounded b t neg n e
  | .toFloat _ t,[[n]] => rounded b t (decide (n < 0)) n.natAbs 0
  | .negateBool,[[x]] => .ok [[if x == 0 then 1 else 0]]
  | .unary t op,[[x]] => scalar ((width w t).map fun m => ThorScalarOps.unary b m.machine op x)
  | .binary t _ op,[[x],[y]] =>
    match width w t with
    | none => .error .rejected
    | some m =>
      match ThorScalarOps.binary b m.machine op x y with
      | some v => .ok [[v]]
      | none => .error .trap
  | .relation _ op,[x,y] => single (legacy b lib (.relation op) x y)
  | .fpow t,[x,y] =>
    match ThorScalarOps.format t with
    | some fmt => single (legacy b lib (.floating fmt) x y)
    | none => .error .rejected
  | .repeatString _ _ limit first,[x,y] =>
    single (legacy b lib (.bytes limit) (if first then y else x) (if first then x else y))
  | .stringPlus _,[x,y] => .ok [x ++ y]
  | .concat left right t k,[x,y] =>
    if ThorLocalTyping.concatenate left right == some t && hasExtent left k x && hasExtent right k y then
      single (legacy b lib (.cat ⟨0,false,k⟩ ⟨0,false,k⟩) x y)
    else .error .rejected
  | .pack _ _ n stride,xs =>
    if xs.all (fun x => x.length == stride) then single (legacy b lib (.pack n stride) xs.flatten [])
    else .error .rejected
  | .fields _ layout,[x,y] => single (legacy b lib (.fields layout) x y)
  | .has _ _ neg,[x,y] => single (legacy b lib (.has neg) x y)
  | .interval _ closed neg,[x,[lo],[hi]] => single (legacy b lib (.interval closed neg) x [lo,hi])
  | .extreme _ _ hi sl,[xs] =>
    (legacy b lib (.extreme hi sl) xs []).map (fun ys => ys.map (fun y => [y]))
  | .selectResults ts ms,xs =>
    if ms.length == ts.length then .ok (select ms xs) else .error .rejected
  | .unpack _ _ ns,[xs] =>
    match pieces ns xs with | some ys => .ok ys | none => .error .rejected
  | _,_ => .error .rejected

theorem same (w lib op xs) : perform true w lib op xs = perform false w lib op xs := by
  have repr : ThorScalarOps.repr true = ThorScalarOps.repr false :=
    funext fun m => funext (ThorScalarOps.storage m)
  unfold perform
  split <;> simp only [prior,ThorScalarOps.coercion,ThorScalarOps.two,ThorScalarOps.one,
    repr,rounded,ThorValues.conversion]


def fault : ThorSemantics.Stop → Nat
  | .trap => 1
  | .rejected => 0
  | _ => 3

def finish {W : Type} (w : W) (ts : Shape) (r : Answer) : Out W :=
  match r with
  | .error k => .leave (fault k) w
  | .ok ys => match attach ts ys with
    | some vs => .ok w vs
    | none => .leave 0 w

theorem typed {W : Type} (w : W) (ts r) : Has ts (finish w ts r) := by
  intro u vs h
  unfold finish at h
  split at h
  · contradiction
  split at h
  · rename_i eq
    cases h
    exact (exactPack eq).1
  · contradiction

def engine (W : Type) (b : Bool) (w : Word) (lib : MathPow) : Engine W Op where
  signatureOf := signatureOf
  run op vs state := finish state (signatureOf op).results (perform b w lib op (vs.map Value.cells))

theorem linked (W : Type) (w lib) : Link (engine W false w lib) (engine W true w lib) id :=
  ⟨fun _ => rfl,fun _ _ _ _ => typed _ _ _,fun _ _ _ => by simp [engine,same]⟩

-- Use arbitrary precision *before* choosing the contextual width. No
-- intermediate overflow from an unrelated default word size.
def exactBinary (op : Binary) (x y : Int) : Option Int :=
  match op with
  | .add => some (x+y)
  | .sub => some (x-y)
  | .mul => some (x*y)
  | .div => if y == 0 then none else some (x.tdiv y)
  | .rem => if y == 0 then none else some (x - x.tdiv y*y)
  | .mod => if y == 0 then none else some (if y < 0 then -((-x) % (-y)) else x % y)
  | .pow => if y < 0 then none else some (x^y.toNat)
  | .left => if y < 0 then none else some (x * 2^y.toNat)
  | .right => if y < 0 then none else some (x / 2^y.toNat)
  | _ => none

def constant (w : Word) (t : Ty) (n : Int) : Option Op :=
  if (ThorScalarOps.coerce false w intLiteral t n).isSome then some (.constant t n) else none

theorem allowed {w t n m} (known : width w t = some m) (concrete : t ≠ intLiteral) :
    (constant w t n).isSome = true ↔ ThorScalarOps.inside m.machine n := by
  have ne : intLiteral ≠ t := Ne.symm concrete
  simp [constant,ThorScalarOps.coerce,ne,guard,known,ThorScalarOps.contextual]

theorem literalResult {w t n op} (h : constant w t n = some op) (lib) :
    perform true w lib op [] = .ok [[n]] := by
  unfold constant at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨y,eq⟩ := Option.isSome_iff_exists.mp ok
    rw [same]
    by_cases eqt : intLiteral = t
    · simp [perform,scalar,ThorScalarOps.coerce,eqt]
    have info := ThorScalarOps.noRetag eqt eq
    obtain ⟨_,_,_,_,rfl⟩ := info
    simp [perform,scalar,eq]
  · contradiction

end ThorExpressionOps
