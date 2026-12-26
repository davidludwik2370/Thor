import ThorNumeric

/- A flat resolved integer record is observed by its non-padding fields in
   declaration order. Representation, including signedness, belongs to each
   field. This deliberately excludes references and representation casts. -/
namespace ThorFields
open ThorSemantics ThorCore ThorAccounting
abbrev Words := List String
abbrev Layout := List (String × Machine)

def symbol : Bin → String
  | .plus => "+"
  | .minus => "-"
  | .times => "*"

def cell (op : Bin) (m : Machine) (x y : Int) :=
  reprInt m (match op with | .plus => x+y | .minus => x-y | .times => x*y)

-- Unlike a truncating zip, both arguments must have exactly this layout.
def pointwise (op : Bin) : Layout → List Int → List Int → Action (List Int)
  | [], [], [] => done []
  | (_,m)::fs, x::xs, y::ys => ThorSemantics.bind (pointwise op fs xs ys)
      (fun rest => done (cell op m x y :: rest))
  | _, _, _ => stop .rejected

def construct (op : Bin) : Layout → List Int → List Int → Action (List Int)
  | [], [], [] => done []
  | (_,m)::fs, x::xs, y::ys =>
      ThorSemantics.bind (binary m op (done x) (done y)) fun v =>
      ThorSemantics.bind (construct op fs xs ys) fun rest => done (v :: rest)
  | _, _, _ => stop .rejected

theorem fields (op : Bin) (fs : Layout) (xs ys : List Int) :
    construct op fs xs ys = pointwise op fs xs ys := by
  induction fs generalizing xs ys with
  | nil => cases xs <;> cases ys <;> rfl
  | cons f fs ih =>
    cases xs <;> cases ys <;> try rfl
    rw [construct,ih,pointwise]
    rfl

structure Site where
  layout : Layout
  op : Bin
  head : Words
  x : String
  y : String
  update : Bool
  first : Nat
  last : Nat
  diagnostic : String

def Site.name (p : Site) := "__struct_math_" ++ toString p.first ++ "_" ++ toString p.last

def Site.helper (p : Site) : Part :=
  let read := fun a k => ["(","(",a,")",".",k,")"]
  let rows := p.layout.map fun (k,_) =>
    [k,"=","("] ++ read "a" k ++ [symbol p.op] ++ read "b" k ++ [")"]
  ⟨.generated,"fields-helper",[p.name,"::","#","force_inline","proc","\"contextless\"","(",
   "a",":","$","T",",","b",":","$","U",")","->","T","{","when","T","!=","U","{","#",
   "panic","(",p.diagnostic,")",";","}","else","{","return","type_of","(","a",")","{"] ++
   (rows.intersperse [","]).flatten ++ [";","}",";","}",";","}",";"]⟩

def Site.tokens (dst : Bool) (p : Site) : Words :=
  if !dst then p.head ++ [p.x,symbol p.op ++ (if p.update then "=" else ""),p.y,";"]
  else if !p.update then p.head ++ [p.name,"(",p.x,",",p.y,")",";"]
  else
    let slot := "__big_target_" ++ toString p.first ++ "_0"
    let rhs := "__struct_rhs_" ++ toString p.first
    ["{",slot,":=","&","(",p.x,")",";",rhs,":=",p.y,";",slot,"^","=",p.name,"(",
     slot,"^",",",rhs,")",";","}",";"]

-- The local place has a stable address. Compound assignment evaluates
-- the RHS before loading the old contents. Ordinary operands go left first.
def operands (update : Bool) (l r : Action (List Int))
    (k : List Int → List Int → Cmd) : Cmd :=
  if update then ThorSemantics.bind r (fun y => ThorSemantics.bind l (fun x => k x y))
  else ThorSemantics.bind l (fun x => ThorSemantics.bind r (k x))

def Site.run (read : String → Action (List Int)) (store : Words → List Int → Cmd)
    (dst : Bool) (p : Site) : Cmd :=
  operands p.update (read p.x) (read p.y) fun x y =>
    ThorSemantics.bind ((if dst then construct else pointwise) p.op p.layout x y) fun vs =>
    if p.head == ["return"] then stop (.returned (vs.map Scalar.num))
    else store (if p.update then [p.x] else p.head) vs

theorem preserve (read : String → Action (List Int)) (store : Words → List Int → Cmd)
    (p : Site) : p.run read store true = p.run read store false := by
  simp only [Site.run,ite_true, Bool.false_eq_true,ite_false,fields]

end ThorFields
