import ThorEval

/- Closed, unary #run definitions. The checker reads the two token streams
   independently. Indices name definitions in declaration order. No type,
   arithmetic result, tag or control trace is taken from the compiler. -/
namespace ThorCompute
open ThorCore ThorEval
open ThorProgram (number)

inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq

def Width.size : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

structure Ty where
  width : Width
  signed : Bool
  deriving DecidableEq

def Ty.name (t : Ty) := (if t.signed then "i" else "u") ++ toString t.width.size
def Ty.machine (t : Ty) : Machine := ⟨t.width.size-1,t.signed⟩

-- Each operator has a typed left operand. An untyped constant is allowed
-- only on the right and must fit that operand before evaluation.
inductive Term where
  | arg
  | cast (t : Ty) (x : Term)
  | add (x : Term) (k : Int)
  | sub (x : Term) (k : Int)
  | mul (x : Term) (k : Int)
  | square (x : Term)
  deriving DecidableEq

def Term.ty (input : Ty) : Term → Ty
  | .arg => input
  | .cast t _ => t
  | .add x _ | .sub x _ | .mul x _ | .square x => x.ty input

def Term.tokens : Term → Words
  | .arg => ["x"]
  | .cast t x => [t.name,"("] ++ x.tokens ++ [")"]
  | .add x k => ["("] ++ x.tokens ++ ["+"] ++ number k ++ [")"]
  | .sub x k => ["("] ++ x.tokens ++ ["-"] ++ number k ++ [")"]
  | .mul x k => ["("] ++ x.tokens ++ ["*"] ++ number k ++ [")"]
  | .square x => ["("] ++ x.tokens ++ ["*"] ++ x.tokens ++ [")"]

def Term.valid (input : Ty) : Term → Bool
  | .arg => true
  | .cast _ x | .square x => x.valid input
  | .add x k | .sub x k | .mul x k =>
    x.valid input && reprInt (x.ty input).machine k == k

def Term.eval (t : Ty) (n : Int) : Term → Int
  | .arg => reprInt t.machine n
  | .cast u x => reprInt u.machine (x.eval t n)
  | .add x k => reprInt (x.ty t).machine (x.eval t n + k)
  | .sub x k => reprInt (x.ty t).machine (x.eval t n - k)
  | .mul x k => reprInt (x.ty t).machine (x.eval t n * k)
  | .square x => reprInt (x.ty t).machine (x.eval t n * x.eval t n)

-- Independently decode the low bits, including the sign on widening.
def decode (m : Machine) (x : Int) : Int :=
  let b := (2:Int)^m.high
  let u := x % (b*2)
  if m.signed then if u < b then u else u-b*2 else u

theorem decoded (m : Machine) (x : Int) : decode m x = reprInt m x := by
  simp only [decode,reprInt,ThorExpr.bits,Int.pow_succ]
  cases m with
  | mk high signed => cases signed <;> simp <;> split <;> split <;> omega

def Term.read (t : Ty) (n : Int) : Term → Int
  | .arg => decode t.machine n
  | .cast u x => decode u.machine (x.read t n)
  | .add x k => decode (x.ty t).machine (k + x.read t n)
  | .sub x k => decode (x.ty t).machine (x.read t n + (-k))
  | .mul x k => decode (x.ty t).machine (k * x.read t n)
  | .square x => decode (x.ty t).machine (x.read t n ^ 2)

theorem intermediates (e : Term) (t : Ty) (n : Int) : e.read t n = e.eval t n := by
  induction e <;> simp_all [Term.read,Term.eval,decoded,Int.add_comm,Int.mul_comm,
    Int.sub_eq_add_neg,Int.pow_succ]

-- Loop iterations execute from 0 through n-1. Recursive calls return
-- from 0 through n and multiply while unwinding. Replay uses a left fold.
def step (recursing : Bool) (m : Machine) (v : Int) (i : Nat) :=
  reprInt m (if recursing then (i+1:Int)*v else v+i)
def base (recursing : Bool) : Int := if recursing then 1 else 0
def unwind (r : Bool) (m : Machine) : Nat → Int
  | 0 => base r
  | n+1 => step r m (unwind r m n) n

theorem fold (r : Bool) (m : Machine) (n : Nat) :
    (List.range n).foldl (step r m) (base r) = unwind r m n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih,unwind]

inductive Color where | red | green | blue deriving DecidableEq
def choose (k : Nat) (x : Int) : Color :=
  if x = 0 then .red else if x = k then .green else .blue

def ordinal : Color → Int
  | .red => 0 | .green => 1 | .blue => 2

def selectTag (k : Nat) (x : Int) : Int :=
  if x != 0 then (if x != k then 2 else 1) else 0

theorem tag (k : Nat) (x : Int) : selectTag k x = ordinal (choose k x) := by
  unfold choose selectTag
  split <;> split <;> simp_all [ordinal] <;> split <;> simp_all [ordinal]

-- Signed zero is a different *input*, even though it denotes the same Int.
structure Arg where
  neg : Bool
  mag : Nat
  deriving DecidableEq
def Arg.val (n : Arg) : Int := if n.neg then -(n.mag:Int) else n.mag

-- Exact binary scaling of integer-valued f32/f64 by 1/2. The range
-- condition rules out rounding, subnormal outputs (except zero) and infinity.
def frac (wide : Bool) : Nat := if wide then 52 else 23
def bias (wide : Bool) : Nat := if wide then 1023 else 127
def sign (wide : Bool) : Nat := if wide then 2^63 else 2^31
def half (wide : Bool) (n : Arg) :=
  let a := if n.neg then sign wide else 0
  if n.mag == 0 then a else
  let k := n.mag.log2
  let unit := 2 ^ frac wide
  a + (bias wide + k - 1)*unit + (n.mag*unit/2^k - unit)

def exactHalf (wide : Bool) (n : Arg) (bits : Nat) : Bool :=
  let a := if n.neg then sign wide else 0
  let unit := 2 ^ frac wide
  let e := (bits-a)/unit
  let mant := unit + (bits-a)%unit
  if n.mag == 0 then bits == a else
  bits ≥ a && bits < a + sign wide && e > 0 && e ≤ 2*bias wide &&
    mant*2^(e+1) == n.mag*unit*2^bias wide

theorem scaled (wide : Bool) (n : Arg) (bits : Nat)
    (h : exactHalf wide n bits) :
    let a := if n.neg then sign wide else 0
    let u := 2 ^ frac wide
    if n.mag = 0 then bits = a else
    let e := (bits-a)/u
    a ≤ bits ∧ bits < a + sign wide ∧ 0 < e ∧ e ≤ 2*bias wide ∧
      (u+(bits-a)%u)*2^(e+1) = n.mag*u*2^bias wide := by
  simp only [exactHalf,beq_iff_eq] at h
  dsimp
  split <;> simp_all [and_assoc]

def floatWord (wide : Bool) (bits : Nat) :=
  let digits := Nat.toDigits 16 bits
  "0h" ++ String.ofList (List.replicate ((if wide then 16 else 8)-digits.length) '0' ++ digits)

inductive Code where
  | scalar (input : Ty) (expr : Term)
  | count (recursive : Bool)
  | color
  | array (scale offset : Nat)
  | pair
  | scale (wide : Bool)
  deriving DecidableEq

inductive Value where
  | integer (n : Int)
  | array (items : List Int)
  | record (n color : Int)
  | float (wide : Bool) (bits : Nat)
  deriving DecidableEq

def platform (width : Nat) : Machine := ⟨width-1,true⟩
def small : Machine := ⟨15,true⟩

def Code.valid (width : Nat) (n : Arg) : Code → Bool
  | .scalar t e => reprInt t.machine n.val == n.val && e.valid t
  | .count _ => !n.neg && reprInt (platform width) n.val == n.val
  | .array k j => [n.val,(k:Int),j].all (fun i => reprInt (platform width) i == i)
  | .color | .pair => reprInt (platform width) n.val == n.val
  | .scale w => n.mag ≤ 2^frac w && exactHalf w n (half w n)

-- Independent paths for typed operations, control and tag selection.
-- Arrays/fields are reconstructed in declaration order. The float bits
-- must also satisfy the exact value equation above.
def Code.eval (width k : Nat) (n : Arg) : Code → Value
  | .scalar t e => .integer (e.eval t n.val)
  | .count r => .integer (unwind r (platform width) n.mag)
  | .color => .integer (ordinal (choose k n.val))
  | .array a b => .array [n.val, reprInt (platform width) (a*n.val),reprInt (platform width) (n.val+b)]
  | .pair => .record (reprInt small n.val) (ordinal (choose k n.val))
  | .scale w => .float w (half w n)

def Code.compute (width k : Nat) (n : Arg) : Code → Value
  | .scalar t e => .integer (e.read t n.val)
  | .count r => .integer ((List.range n.mag).foldl (step r (platform width)) (base r))
  | .color => .integer (selectTag k n.val)
  | .array a b => .array [n.val,decode (platform width) (n.val*a),decode (platform width) (b+n.val)]
  | .pair => .record (decode small n.val) (selectTag k n.val)
  | .scale w => .float w (half w n)

theorem replay (width k : Nat) (n : Arg) (c : Code) :
    c.compute width k n = c.eval width k n := by
  cases c <;> simp [Code.compute,Code.eval,decoded,intermediates,fold,tag,Int.mul_comm,Int.add_comm]

def Code.signature : Code → String × Words
  | .scalar t e => (t.name,[(e.ty t).name])
  | .count _ => ("int",["int"])
  | .color => ("int",["Paint"])
  | .array _ _ => ("int",["[","3","]","int"])
  | .pair => ("int",["Pair"])
  | .scale w => let t := if w then "f64" else "f32"; (t,[t])

def Code.body (name : String) : Code → Words
  | .scalar _ e => ["return"] ++ e.tokens
  | .count false => ["total",":=","0",";","for","i","in","0","..<","x","{","total","+=","i",
      ";","}",";","return","total"]
  | .count true => ["if","x","==","0","{","return","1",";","}",";","return","x","*",name,
      "(","x","-","1",")"]
  | .color => ["return","choose","(","x",")"]
  | .array a b => ["return","{","x",",",toString a,"*","x",",","x","+",toString b,";","}"]
  | .pair => ["return","{","i16","(","x",")",",","choose","(","x",")",";","}"]
  | .scale _ => ["return","x","*","0.5"]

def Code.decl (i : Nat) (c : Code) : Words :=
  let name := "f" ++ toString i
  [name,"::","proc","(","x",":",c.signature.1,")","->"] ++ c.signature.2 ++ ["{"] ++
    c.body name ++ [";","}",";"]

def Code.call (i : Nat) (n : Arg) (c : Code) : Words :=
  let suffix := match c with | .scale _ => ".0" | _ => ""
  ["f" ++ toString i,"("] ++ (if n.neg then ["-"] else []) ++ [toString n.mag ++ suffix,")"]

def field (ty : Words) (key : String) (x : Int) : Words :=
  [key,"=","__builtin",".","type_of","(","("] ++ ty ++
    ["{","}",")",".",key,")","("] ++ number x ++ [")"]

def Value.literal (ty : Words) : Value → Words
  | .integer v => ty ++ ["("] ++ number v ++ [")"]
  | .array xs =>
    let elem := ["__meta",".","type_elem_type","("] ++ ty ++ [")","("]
    ty ++ ["{"] ++ List.intercalate [","] (xs.map fun x => elem ++ number x ++ [")"]) ++ [";","}"]
  | .record n c => ty ++ ["{"] ++ field ty "n" n ++ [","] ++ field ty "color" c ++ [";","}"]
  | .float w v => ty ++ ["(",floatWord w v,")"]

structure Plan where
  width : Nat
  pattern : Nat
  sites : List (Code × Arg)
  deriving DecidableEq

def Plan.valid (p : Plan) : Bool :=
  (p.width == 32 || p.width == 64) && p.pattern > 0 && p.pattern < 2^31 &&
    p.sites.any (fun s => s.1 == .pair) && p.sites.all (fun s => s.1.valid p.width s.2)

def prelude (k : Nat) : Words :=
  ["package","main",";","import","\"core:fmt\"",";",
   "Paint","::","enum","{","Red",",","Green",",","Blue",";","}",";",
   "Pair","::","struct","{","n",":","i16",",","color",":","Paint",";","}",";",
   "choose","::","proc","(","x",":","int",")","->","Paint","{","switch","x","{",
   "case","0",":","return",".","Red",";","case",toString k,":","return",".","Green",";",
   "case",":","return",".","Blue",";","}",";","}",";"]

def Plan.render (p : Plan) (values : Option (List Value)) : Words :=
  let entries := p.sites.zipIdx
  let label := fun i : Nat => "v" ++ toString i
  let main := entries.flatMap fun ((c,n),i) =>
    let call := c.call i n
    let rhs := match values with
      | none => ["#","run"] ++ call
      | some xs => ((xs[i]?).map (·.literal (witness call))).getD []
    [label i,":="] ++ rhs ++ [";"]
  prelude p.pattern ++ entries.flatMap (fun ((c,_),i) => c.decl i) ++
    ["main","::","proc","(",")","{"] ++ main ++ ["fmt",".","println","("] ++
    List.intercalate [","] (entries.map fun (_,i) => [label i]) ++ [")",";","}",";"] ++
    (if values.isSome then ["import","__meta","\"base:intrinsics\"",";",
      "import","__builtin","\"base:builtin\"",";"] else [])

def Plan.expected (p : Plan) := p.sites.map (fun (c,n) => c.eval p.width p.pattern n)
def Plan.derived (p : Plan) := p.sites.map (fun (c,n) => c.compute p.width p.pattern n)

theorem recompute (p : Plan) : p.derived = p.expected := by
  simp [Plan.derived,Plan.expected,replay]

-- The target width comes from the active target, never the returned literal.
def accepts (width : Nat) (p : Plan) (src dst : Words) :=
  width == p.width && p.valid && src == p.render none && dst == p.render (some p.derived)

theorem accepted (w : Nat) (p : Plan) (s d : Words) (h : accepts w p s d) :
    w = p.width ∧ p.valid ∧ s = p.render none ∧ d = p.render (some p.expected) := by
  simpa [accepts,recompute,and_assoc] using h

end ThorCompute
