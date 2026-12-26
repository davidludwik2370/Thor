import P3GeneralTyped

/- A sufficient effect judgment for calls to ordinary procedures from
   checked functions. Keep each specialized key. Examine all retained
   references, independently of which branches a sample happens to take.
   This adds to the formation, access, transfer and trace judgments. -/
namespace Production.Standard.General.Resolved.Core.Helpers
open PartC Control
set_option autoImplicit false

def scalar : Abi → Bool
  | .named .. | .base .int | .base .bool | .nativeWord _ | .floating _ => true
  | _ => false

def accepts : Abi → Bool
  | .pointer .int | .pointer .bool | .protectedSlice | .base .slice => true
  | t => scalar t

def permitted : Operation → Bool
  | .scalarCell _ | .scalar _ | .initialize (.named ..) | .floatInteger | .floatCast _ | .floatRoot | .floatDivide | .floatNeg | .initialize (.floating _)
  | .address | .dereference | .ascribe _ | .binary _ | .arithmetic .. | .negate
  | .remainder _ | .localCell .int | .localCell .bool | .load
  | .initialize (.base .int) | .initialize (.base .bool)
  | .literalSpan _ | .extreme .. | .construct .. | .element _ | .view | .observe _ | .subscript ..
  | .length | .protect | .copyView | .sumView | .reverseView => true
  | _ => false

-- The automatic release of a local scalar cell is internal. A user
-- release of a slice or of an unrelated binding cannot match it.
def ownCell : Expr → Bool
  | .primitive _ (.scalarCell _) _ | .primitive _ (.localCell .int) _ | .primitive _ (.localCell .bool) _ => true
  | _ => false

mutual
def quiet : Expr → Bool
  | .literal (.data (.number _)) | .literal (.data (.flag _))
  | .literal (.nativeWord ..) | .literal (.floating _) | .literal .discard
  | .name _ | .leave .. | .again .. | .fall .. => true
  | .primitive _ op xs => permitted op && allQuiet xs
  | .list xs | .direct _ _ xs | .ret _ xs => allQuiet xs
  | .assign _ lhs rhs | .namedReturn _ lhs rhs => allQuiet lhs && allQuiet rhs
  | .local [k] init (.ensure body (.primitive _ .retire [.name q])) =>
      k == q && ownCell init && quiet init && quiet body
  | .thenDo a b | .local _ a b | .ensure a b => quiet a && quiet b
  | .conditional a b c | .loop _ a b c => quiet a && quiet b && quiet c
  | .label _ a => quiet a
  | .select _ arms miss => quietArms arms && quiet miss
  | .statementSwitch _ arms => quietArms arms
  | _ => false
def allQuiet : List Expr → Bool
  | [] => true
  | x::xs => quiet x && allQuiet xs
def quietArms : List (Option Expr × Expr) → Bool
  | [] => true
  | (none,x)::xs => quiet x && quietArms xs
  | (some test,x)::xs => quiet test && quiet x && quietArms xs
end

def qualifies (d : Decl) :=
  d.head.inputs.all (fun f => accepts f.param.type) &&
  d.head.signature.results.all scalar && quiet d.body

-- A helper cannot acquire an owning result indirectly by calling a
-- function outside its scalar return profile. A fn-to-fn edge still
-- uses the independent owner check, with no such scalar restriction.
def edge (ds : List Decl) (parent : Decl) (key : Callee) :=
  ds.any fun d => d.head.key == key &&
    (parent.head.pureFn || d.head.signature.results.all scalar)

def keep (ds : List Decl) := ds.filter fun d =>
  (d.head.pureFn || qualifies d) && (refs d.body).all (edge ds d)

def closed : Nat → List Decl → List Decl
  | 0,_ => []
  | n+1,ds =>
    let next := keep ds
    if ds.length == next.length then ds else closed n next

def check (files : Files) :=
  let ds := files.flatten
  let roots := ds.filter (·.head.pureFn)
  -- No ordinary edge from any pure entry leaves no proc obligations.
  if roots.all (fun d => (refs d.body).all (edge roots d)) then true
  else
    let kept := closed (ds.length + 1) ds
    roots.all (fun d => kept.any fun other => other.head.key == d.head.key)

end Production.Standard.General.Resolved.Core.Helpers
