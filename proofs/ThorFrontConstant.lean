import ThorFrontRead

namespace ThorFrontConstant
open ThorFrontRead ThorFrontInfer
open ThorInput (Tokens digit)

-- Odin binding powers, low to high. Never fuse separated punctuation.
def operator : Tokens → Option (String × Nat × Tokens)
  | [] => none
  | t::ts => do
    if let r::tail := ts then
      if nextTo t r then
        let k := str t ++ str r
        if ["<<",">>","&~","%%"].contains k then return (k,5,tail)
        if k == "||" then return (k,1,tail)
        if k == "&&" then return (k,2,tail)
        if ["==","!=","<=",">="].contains k then return (k,3,tail)
    let k := str t
    if k == "<" || k == ">" then return (k,3,ts)
    if ["+","-","|","~"].contains k then return (k,4,ts)
    if ["*","/","%","&"].contains k then return (k,5,ts)
    none

-- Keep value bindings separate from type names. Only the canonical
-- projection below crosses the shared native substitution interface.
inductive Scalar where
  | number (n : Int)
  | truth (b : Bool)
  deriving Repr, DecidableEq

def display : Scalar → String
  | .number i => "Integer(" ++ toString i ++ ")"
  | .truth b => "Boolean(" ++ toString b ++ ")"

def encode (v : Scalar) : Ty := .atom ("Constant(" ++ display v ++ ")") false

-- Byte folding keeps source replay reducible in the Lean kernel.
def decimal (xs : List Nat) : Option Int := do
  guard (!xs.isEmpty && xs.all digit)
  return Int.ofNat (xs.foldl (fun n d => 10*n + (d-48)) 0)

def decode (t : Ty) : Option Scalar := do
  let .atom s false := t | none
  let v ← (do
    if t == encode (.truth true) then return Scalar.truth true
    if t == encode (.truth false) then return Scalar.truth false
    let digits := ((ThorInput.word s).drop (ThorInput.word "Constant(Integer(").length).dropLast.dropLast
    let n ← if digits.head? == some 45 then (fun i => -i) <$> decimal digits.tail else decimal digits
    pure (.number n))
  guard (encode v == t)
  return v

theorem canonicalBinding {t v} (ok : decode t = some v) : encode v = t := by
  unfold decode at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,g,eq⟩ := ok
    cases eq
    simp [guard] at g
    exact g
  · contradiction

inductive Term where
  | literal (v : Scalar)
  | var (n : String)
  | unary (op : String) (x : Term)
  | binary (op : String) (x y : Term)
  deriving Repr, DecidableEq

def parse (names : List String) : Nat → Nat → Tokens → Option (Term × Tokens)
  | 0,_,_ | _,_,[] => none
  | n+1,prec,t::ts => do
    let (x,r) ← (do
      if tok t "(" then
        let (v,c::tail) ← parse names n 0 ts | none
        guard (tok c ")")
        return (v,tail)
      if ["+","-","!"].contains (str t) then
        let (v,tail) ← parse names n 5 ts
        return (.unary (str t) v,tail)
      if let some b := boolean t then return (.literal (.truth b),ts)
      if names.contains (str t) then return (.var (str t),ts)
      guard (t.text.all digit && (t.text.length == 1 || t.text.head? != some 48))
      let i ← decimal t.text
      pure (.literal (.number i),ts))
    let mut left := x
    let mut rest := r
    for _ in [:r.length] do
      let some (op,level,tail) := operator rest | break
      if level ≤ prec then break
      let (y,more) ← parse names n level tail
      left := .binary op left y
      rest := more
    return (left,rest)

def checked (i : Int) : Option Scalar :=
  if -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 then some (.number i) else none

def binary (op : String) : Scalar → Scalar → Option Scalar
  | .number x,.number y =>
    match op with
    | "+" => checked (x+y)
    | "-" => checked (x-y)
    | "*" => checked (x*y)
    | "/" => if y == 0 then none else checked (x.tdiv y)
    | "%" => if y == 0 then none else checked (x.tmod y)
    | "==" => some (.truth (x == y))
    | "!=" => some (.truth (x != y))
    | "<" => some (.truth (decide (x < y)))
    | "<=" => some (.truth (decide (x ≤ y)))
    | ">" => some (.truth (decide (x > y)))
    | ">=" => some (.truth (decide (x ≥ y)))
    | _ => none
  | .truth x,.truth y =>
    match op with
    | "&&" => some (.truth (x && y))
    | "||" => some (.truth (x || y))
    | "==" => some (.truth (x == y))
    | "!=" => some (.truth (x != y))
    | _ => none
  | _,_ => none

def eval (env : Bindings) : Term → Option Scalar
  | .literal (.number n) => checked n
  | .literal (.truth b) => some (.truth b)
  | .var k => (env.lookup k).bind decode
  | .unary op t => do
    match op,← eval env t with
    | "-",.number n => checked (-n)
    | "+",.number n => checked n
    | "!",.truth b => pure (.truth (!b))
    | _,_ => none
  | .binary op x y => do binary op (← eval env x) (← eval env y)

theorem readBinding {env k v} (ok : eval env (.var k) = some v) :
    env.lookup k = some (encode v) := by
  simp only [eval,Option.bind_eq_some_iff] at ok
  obtain ⟨t,h,d⟩ := ok
  rwa [canonicalBinding d]

theorem children {env op x y v} (ok : eval env (.binary op x y) = some v) :
    ∃ a b, eval env x = some a ∧ eval env y = some b ∧ binary op a b = some v := by
  simp only [eval,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,h,b,k,r⟩ := ok
  exact ⟨a,b,h,k,r⟩

theorem positive {env k} (ok :
    eval env (.binary ">" (.var k) (.literal (.number 0))) = some (.truth true)) :
    ∃ n : Int, env.lookup k = some (encode (.number n)) ∧ 0 < n := by
  obtain ⟨a,b,x,y,r⟩ := children ok
  have z : b = .number 0 := by simpa [eval, checked] using y.symm
  subst b
  cases a with
  | truth => contradiction
  | number n => exact ⟨n,readBinding x, by simpa [binary] using r⟩

-- Only integer and Boolean value parameters. No implicit conversions
-- between them or truncating conversions to a smaller destination.
def fits (t : Ty) (v : Scalar) : Bool :=
  match t,v with
  | .atom "bool" _,.truth _ => true
  | .atom "int" _,.number _ => true
  | .atom "i32" _,.number i => decide (-2147483648 ≤ i ∧ i ≤ 2147483647)
  | .atom "u8" _,.number i | .atom "byte" _,.number i => decide (0 ≤ i ∧ i ≤ 255)
  | _,_ => false

end ThorFrontConstant
