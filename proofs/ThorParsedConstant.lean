import ThorParsedMandatory
import ThorStageSchedule

/- Closed host terms. Bindings use declaration slots. A binding evaluates
   its actual once before extending the environment. Choice includes
   short circuiting, so even a failing skipped arm cannot affect a value. -/
namespace ThorParsedConstant
open ThorStageSnapshot (Frozen Shape)
open ThorFrontInfer (Ty)
open ThorFrontConstant (Scalar)
open ThorTyped (Config)
open ThorFrontFiles (Location)
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

def int := Ty.atom "int" false
def bool := Ty.atom "bool" false

def value : Scalar → Frozen
  | .number n => ⟨int,.raw 1,[n]⟩
  | .truth b => ⟨bool,.raw 1,[if b then 1 else 0]⟩

def unpack (r : Frozen) : Option Scalar := do
  guard (r.shape == .raw 1)
  let [v] := r.data | none
  if r.ty == int then return .number v
  guard (r.ty == bool && (v == 0 || v == 1))
  return .truth (v == 1)

theorem scalar (x) : unpack (value x) = some x := by
  cases x with
  | number => simp [unpack,value,int,guard]
  | truth b => cases b <;> decide +kernel

def fits (c : Config) (v : Frozen) :=
  v.valid && (v.ty != int || v.data.all c.fits)

def test (v : Frozen) : Option Bool := do
  let .truth b ← unpack v | none
  return b

def unary (c : Config) (op : String) (x : Frozen) : Option Frozen := do
  let v ← ThorFrontConstant.eval [] (.unary op (.literal (← unpack x)))
  guard (fits c (value v))
  return value v

def binary (c : Config) (op : String) (x y : Frozen) : Option Frozen := do
  let v ← ThorFrontConstant.binary op (← unpack x) (← unpack y)
  guard (fits c (value v))
  return value v

inductive Term where
  | lit (v : Frozen)
  | variableAt (slot : Location) (ty : Ty)
  | prefixOp (op : String) (x : Term)
  | infixOp (op : String) (x y : Term)
  | select (g x y : Term)
  | localAt (slot : Location) (actual body : Term)
  deriving DecidableEq, Repr

def result : Term → Ty
  | .lit v => v.ty
  | .variableAt _ t => t
  | .prefixOp op x => if op == "!" then bool else result x
  | .infixOp op x _ => if ["==","!=","<","<=",">",">=","&&","||"].contains op then bool else result x
  | .select _ x _ => result x
  | .localAt _ _ b => result b

abbrev Env := List (Location × Frozen)
def eval (c : Config) (e : Env) : Term → Option Frozen
  | .lit v => if fits c v then some v else none
  | .variableAt i ty => do
    let v ← e.lookup i
    guard (v.ty == ty)
    return v
  | .prefixOp op x => do unary c op (← eval c e x)
  | .infixOp op x y => do binary c op (← eval c e x) (← eval c e y)
  | .select g x y => do if ← test (← eval c e g) then eval c e x else eval c e y
  | .localAt i a b => do eval c ((i,← eval c e a)::e) b

-- A postfix evaluator with independent input and operand stacks.
inductive Code where
  | push (v : Frozen)
  | load (i : Location) (t : Ty)
  | apply1 (op : String)
  | apply2 (op : String)
  | thenDo (a b : Code)
  | branch (yes no : Code)
  | enter (i : Location) (body : Code)
  deriving DecidableEq, Repr

def lower : Term → Code
  | .lit v => .push v
  | .variableAt i t => .load i t
  | .prefixOp op x => .thenDo (lower x) (.apply1 op)
  | .infixOp op x y => .thenDo (lower x) (.thenDo (lower y) (.apply2 op))
  | .select g x y => .thenDo (lower g) (.branch (lower x) (lower y))
  | .localAt i a b => .thenDo (lower a) (.enter i (lower b))

abbrev Stack := List Frozen
def execute (c : Config) (e : Env) : Code → Stack → Option Stack
  | .push v,s => if fits c v then some (v::s) else none
  | .load i t,s => do
    let v ← e.lookup i
    guard (v.ty == t)
    return v::s
  | .apply1 op,x::s => (unary c op x).map (·::s)
  | .apply2 op,y::x::s => (binary c op x y).map (·::s)
  | .thenDo a b,s => do execute c e b (← execute c e a s)
  | .branch a b,x::s => do if ← test x then execute c e a s else execute c e b s
  | .enter i b,x::s => execute c ((i,x)::e) b s
  | _,_ => none

theorem translated (c e t s) :
    execute c e (lower t) s = (eval c e t).map (·::s) := by
  induction t generalizing e s with
  | lit v => cases h : fits c v <;> simp [lower,execute,eval,h]
  | variableAt i ty =>
    cases h : e.lookup i <;> simp [lower,execute,eval,h,guard]
    split <;> rfl
  | prefixOp op x ih =>
    cases h : eval c e x <;> simp [lower,execute,eval,ih,h]
  | infixOp op x y ih jh =>
    cases h : eval c e x <;> cases k : eval c e y <;>
      simp [lower,execute,eval,ih,jh,h,k]
  | select g x y ih jh kh =>
    cases h : eval c e g with
    | none => simp [lower,execute,eval,ih,h]
    | some v => cases t : test v <;> simp [lower,execute,eval,ih,h,t,jh,kh]
                split <;> rfl
  | localAt i a b ih jh =>
    cases h : eval c e a <;> simp [lower,execute,eval,ih,h,jh]

def run (c : Config) (t : Term) := (execute c [] (lower t) []).bind List.head?

theorem closed (c t) : run c t = eval c [] t := by
  simp [run,translated]
  cases eval c [] t <;> rfl

theorem branch {c e g b} (ok : eval c e g = some (value (.truth b))) (x y) :
    execute c e (lower (.select g x y)) [] =
      execute c e (lower (if b then x else y)) [] := by
  cases b <;> simp [translated,eval,ok,test,scalar]
end ThorParsedConstant
