import ThorParsedLibrary
namespace ThorParsedCompute
open ThorParsedLibrary (Job Piece)
open ThorParsedConstant (int bool value Term eval result unpack)
open ThorSemanticSites
open ThorFrontResolve (edge ids)
open ThorFrontConstant (Scalar decimal)
open ThorFrontLex (decode)
open ThorInput (Bytes word)
open ThorParsedTerms (literal op2)
set_option maxRecDepth 13000
set_option maxHeartbeats 3000000

-- One admissible local by slot. Reject accidental captures even when
-- the names or samples coincide. Expressions must be effect free.
def read (u : File) (slot : Option Nat) : Nat → Nat → Option Term
  | 0,_ => none
  | n+1,i => do
    let follow := fun k => edge u.l i k >>= read u slot n
    match kind u i with
    | "Literal" => literal u i
    | "Ident" =>
      if builtin u i "true" || builtin u i "false" then return .lit (value (.truth (name u i == "true")))
      let x ← slot
      let (_,j) ← target u i
      guard (x == j)
      return .variableAt (0,x) int
    | "Paren" => follow "expr"
    | "Unary" => return .prefixOp (op u i) (← follow "expr")
    | "Binary" => return op2 (op u i) (← follow "left") (← follow "right")
    | _ => none

def number (u : File) (i : Nat) : Option Int := do
  let v ← eval {} [] (← read u none u.w.length i)
  let .number n ← unpack v | none
  return n

def atomic (u : File) (i : Nat) : Option Int := do
  if kind u i == "Literal" then
    let .lit x ← literal u i | none
    let .number n ← unpack x | none
    return n
  number u i

def construct (u : File) (i : Nat) (nm : String) : Option (List Int) := do
  guard (kind u i == "Call" && builtin u (← edge u.l i "callee") nm)
  (← group u i "args").mapM (atomic u)

def rational (u : File) (i : Nat) : Option Rat := do
  let [a,b] ← construct u i "Rational" | none
  guard (b != 0)
  return Rat.divInt a b

def integers : String → Option ThorHelperInteger.Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "%" => some .rem | "%%" => some .mod | "**" => some .pow
  | "<<" => some .shl | ">>" => some .shr | _ => none

def ratios : String → Option ThorHelperRatio.Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "%" => some .rem | "%%" => some .mod | "**" => some .pow | _ => none

def arithmetic (u : File) (i : Nat) : Option Job := do
  let x ← edge u.l i "left"
  let y ← edge u.l i "right"
  if let some [a] := construct u x "Integer" then
    let b ← if ["**","<<",">>"].contains (op u i) && kind u y == "Literal" then atomic u y
      else do
        let [b] ← construct u y "Integer" | none
        pure b
    return .integer (← integers (op u i)) a b
  let a ← rational u x
  let b ← if op u i == "**" then (atomic u y).map (fun k => (k : Rat)) else rational u y
  return .rational (← ratios (op u i)) a b

def chars (xs : Bytes) : Option (List Char) := do
  guard (!xs.any fun c => [92,123,125].contains c)
  return (← decode xs).toList

def format (x : Int) (bs : Bytes) : Option Piece := do
  if bs.isEmpty then return .decimal x 0 {}
  let 58::spec := bs | none
  let ds := spec.takeWhile ThorInput.digit
  let tail := spec.drop ds.length
  let comma := tail.head? == some 44
  let verb := if comma then tail.tail else tail
  guard (verb == [] || verb == word "d" || verb == word "i")
  let w ← if ds.isEmpty then some 0 else decimal ds
  return .decimal x w.toNat {grouping := comma,numericZero := ds.head? == some 48}

def parts (u : File) (stop : Nat) : Nat → List Nat → Option (List Piece)
  | pos,[] => do
    guard (pos ≤ stop)
    return [.text (← chars ((u.bytes.drop pos).take (stop-pos)))]
  | pos,j::js => do
    let first := (site u j).first
    let last := (site u j).last
    guard (pos < first && first < last && last < stop && u.bytes[first-1]? == some 123)
    let before ← chars ((u.bytes.drop pos).take (first-1-pos))
    let tail := (u.bytes.drop last).take (stop-last)
    let spec := tail.takeWhile (· != 125)
    guard (spec.length < tail.length)
    return .text before :: (← format (← number u j) spec) :: (← parts u stop (last+spec.length+1) js)

def formatted (u : File) (i : Nat) : Option Job := do
  let p := site u i
  let b := bytesAt u i
  guard (b.take 2 == [102,34] && b.getLast? == some 34)
  return .text (← parts u (p.last-1) (p.first+2) (← group u i "args"))

def integerAt (n : Nat) (x : Int) (t : Term) : Option Int := do
  let .number r ← unpack (← eval {} [((0,n),value (.number x))] t) | none
  return r

def build (u : File) (i : Nat) : Option Job := do
  let [p] ← group u i "args" | none
  guard (kind u p == "ComprehensionBody" && name u (← edge u.l i "callee") == "__thor_comprehension")
  let [r] := children u (← edge u.l p "body") | none
  guard (kind u r == "Range")
  let [x] := ids u.l r | none
  let seq ← edge u.l r "expr"
  guard (kind u seq == "Binary" && op u seq == "..<")
  let lo ← number u (← edge u.l seq "left")
  let hi ← number u (← edge u.l seq "right")
  let [body] := children u (← edge u.l r "body") | none
  let term := read u (some x) u.w.length
  let (guarded,ret) ← if kind u body == "If" then do
    let [ret] := children u (← edge u.l body "body") | none
    pure (← term (← edge u.l body "cond"),ret)
    else some (.lit (value (.truth true)),body)
  let [out] ← group u ret "values" | none
  let t ← term out
  guard (kind u ret == "Return" && result t == int && result guarded == ThorParsedConstant.bool)
  let rows ← (List.range (hi-lo).toNat).mapM fun j => do
    let a := lo + Int.ofNat j
    let b ← ThorParsedConstant.test (← eval {} [((0,x),value (.number a))] guarded)
    if b then return some (← integerAt x a t)
    return none
  return .build rows
end ThorParsedCompute
