import P3GeneralSearch

namespace Production.Standard.General.Collection
set_option autoImplicit false

-- Each fixed spread produces a snapshot. A slice spread contributes
-- the elements of a captured view and adds the presence result, even
-- when a separate scalar guarantees a nonempty sequence. No integral
-- ordering shortcut is valid for a native floating-point reduction.
inductive Spread where
  | scalar
  | fixed (count : Nat)
  | slice
  deriving DecidableEq

def spreadShape (xs : List Spread) : Option Bool :=
  if xs.contains (.fixed 0) || xs.all (· == .scalar) then none
  else some (xs.contains .slice)

-- Only the last argument may be a slice spread. The scalar-only
-- builtin has its own arity and never supplies a presence flag.
def reductionShape (parts : List Spread) : Option Bool := do
  guard (!parts.dropLast.contains .slice)
  if parts.all (· == .scalar) then
    guard (parts.length ≥ 2)
    return false
  spreadShape parts

end Production.Standard.General.Collection

namespace Production.Standard.General.Resolved.Core.Extrema
open PartC Control Collection
set_option autoImplicit false

def orderedType : Abi → Bool
  | .base .int | .nativeWord _ | .floating _ | .base (.info .text) => true
  | _ => false

def spreadElement : Abi → Option Abi
  | .base .slice | .protectedSlice => some (.base .int)
  | .literalSpan elem => some elem
  | _ => none

def matchesPart (elem : Abi) : Spread → Abi → Bool
  | .scalar,t => t == elem
  | .fixed n,t => t == .fixed n elem
  | .slice,t => spreadElement t == some elem

def resultTypes (pair : Bool) (elem : Abi) (parts : List Spread) (args : List Abi) :
    Option (List Abi) := do
  let optional ← reductionShape parts
  guard ((!pair || optional) && orderedType elem && parts.length == args.length &&
    (parts.zip args).all (fun (k,t) => matchesPart elem k t))
  return if pair then [elem,.base .bool] else [elem]

def compareWords (op : Calls.Op) (a b : Int) : Option Bool :=
  match op with
  | .lt => some (decide (a < b))
  | .gt => some (decide (a > b))
  | .le => some (decide (a ≤ b))
  | .ge => some (decide (a ≥ b))
  | .eq => some (a == b)
  | .ne => some (a != b)
  | _ => none

-- The two finite zeros compare equal. Native min preserves a negative
-- sign if either zero is negative. Native max preserves positive zero.
def leftFloat (high : Bool) (a b : Floating.Value) : Bool :=
  if a.signed == b.signed then a.negative != high
  else if high then decide (a.signed > b.signed) else decide (a.signed < b.signed)

-- Select the original item, even if comparison first had to read the
-- bytes behind a header. Equal strings select the right operand.
def select (p : Site) (high : Bool) (x y : Item) (k : Item → Code) : Code :=
  let op := if high then Calls.Op.gt else Calls.Op.lt
  match x,y with
  | .data a,.data b =>
    Text.inspect p a fun u => Text.inspect p b fun v =>
      match Search.compare op u v with
      | some (.flag left) => k (if left then x else y)
      | _ => malformed "unordered reduction"
  | .floating a,.floating b => k (if leftFloat high a b then x else y)
  | .nativeWord _ a,.nativeWord _ b =>
    k (if (if high then a > b else a < b) then x else y)
  | _,_ => malformed "reduction type"

def chunk (p : Site) (high : Bool) (k : Option Item → Code) :
    Option Item → List Item → Code
  | acc,[] => k acc
  | none,x::xs => chunk p high k (some x) xs
  | some a,x::xs => select p high a x fun v => chunk p high k (some v) xs

def emit (pair : Bool) (item : Item) (present : Bool) :=
  values (item :: if pair then [.data (.flag present)] else [])

def finish (pair : Bool) (elem : Abi) : Option Item → Code
  | some x => emit pair x true
  | none => match Fixed.zero elem with
    | some z => emit pair z false
    | none => malformed "reduction zero"

-- Argument evaluation is completed by the common primitive rule.
-- Consume each saved array by value. Only at the slice position read
-- its captured window, using the existing storage and lifetime check.
def fold (p : Site) (high pair : Bool) (elem : Abi) :
    List Spread → List Item → Option Item → Code
  | [],[],acc => finish pair elem acc
  | part::parts,x::xs,acc =>
    let step := chunk p high (fold p high pair elem parts xs) acc
    match part,x with
    | .scalar,v => step [v]
    | .fixed n,.array items =>
      if n == items.length && n != 0 then step items else malformed "fixed spread length"
    | .slice,.array items => step items
    | .slice,.data (.view w) =>
      Fixed.snapshot p w fun
        | .array items => step items
        | _ => malformed "slice contents"
    | _,_ => malformed "spread representation"
  | _,_,_ => malformed "spread arity"

end Production.Standard.General.Resolved.Core.Extrema
