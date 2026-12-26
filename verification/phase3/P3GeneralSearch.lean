import P3GeneralRendered
import P3GeneralFloatOps

/- Ordered equality reads for sequence membership. The operand pair
   already holds the needle and the complete container. Only a scan of
   the captured backing may stop at the first matching element. -/
namespace Production.Standard.General.Resolved.Core.Search
open PartC Control
set_option autoImplicit false

def bytes (op : Calls.Op) (left right : ThorInput.Bytes) : Option Bool :=
  match op with
  | .eq => some (left == right)
  | .ne => some (left != right)
  | .le => some (!(decide (right < left)))
  | .ge => some (!(decide (left < right)))
  | .lt => some (decide (left < right))
  | .gt => some (decide (right < left))
  | _ => none

def compare (op : Calls.Op) (x y : Calls.Datum) : Option Calls.Datum := do
  if let some a := Calls.chunk x then
    let b ← Calls.chunk y
    return .flag (← bytes op a b)
  Calls.applyOp op x y

def bit (b : Bool) : Code := values [.data (.flag b)]

def next (p : Site) (needle candidate : Calls.Datum) (miss : Unit → Code) : Code :=
  Text.inspect p needle fun a => Text.inspect p candidate fun b =>
    match compare .eq a b with
    | some (.flag true) => bit true
    | some (.flag false) => miss ()
    | _ => malformed "membership equality"

def fixed (p : Site) (needle : Calls.Datum) : List Item → Code
  | [] => bit false
  | .data x :: xs => next p needle x (fun _ => fixed p needle xs)
  | _ => malformed "membership element"

def window (p : Site) (needle : Calls.Datum) (w : Window) : Nat → Nat → Code
  | _,0 => bit false
  | i,n+1 =>
    match Calls.checkedWindow true w .item [i] with
    | none => malformed "membership index"
    | some v => .action (.load p v 0 v.size Calls.Ty.int.native fun raw =>
      match Calls.decode .int raw with
      | none => malformed "membership storage"
      | some x => next p needle x (fun _ => window p needle w (i+1) n))

def lookup (p : Site) (needle : Calls.Datum) : Item → Code
  | .array xs => fixed p needle xs
  | .data (.view w) => window p needle w 0 (w.size / 8)
  | _ => malformed "membership container"

def comparable : Abi → Bool
  | .base .int | .base .bool | .base (.info .text) => true
  | _ => false

-- Array comparison inspects elements after evaluating both operands.
-- Compare all corresponding elements, even after a mismatch. An owned
-- text element can require a storage read. In the reference ABI, a
-- stored array remains a place until the comparison itself.
def structural : Abi → Bool
  | .floating _ => true
  | .fixed _ ty => structural ty
  | t => comparable t

mutual
def equalItem (p : Site) (finish : Bool → Code) : Item → Item → Code
  | .array xs,.array ys => equalItems p finish xs ys
  | .floating x,.floating y => finish (x.signed == y.signed)
  | .data x,.data y =>
    Text.inspect p x fun a => Text.inspect p y fun b =>
      match compare .eq a b with
      | some (.flag b) => finish b
      | _ => malformed "incomparable elements"
  | _,_ => malformed "incomparable elements"
def equalItems (p : Site) (finish : Bool → Code) : List Item → List Item → Code
  | [],[] => finish true
  | x::xs,y::ys => equalItem p (fun same =>
      equalItems p (fun rest => finish (same && rest)) xs ys) x y
  | _,_ => malformed "unequal array extents"
end

def compareStored (p : Site) (answer : Bool → Code) (w : Window) (ys : List Item) :=
  Fixed.snapshot p w fun
    | .array xs => equalItems p answer xs ys
    | _ => malformed "array comparison storage"

theorem firstNumber (p : Site) (n : BitVec 64) (xs : List Item) :
    fixed p (.number n) (.data (.number n)::xs) = bit true := by
  simp [fixed,next,Text.inspect,compare,Calls.chunk,Calls.applyOp]
  rfl

theorem empty (p : Site) (x : Calls.Datum) (w : Window) (size : w.size = 0) :
    lookup p x (.data (.view w)) = bit false := by
  simp [lookup,size,window]

end Production.Standard.General.Resolved.Core.Search
