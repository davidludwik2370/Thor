import P3Nodes

/- A shared, explicit-return grammar for native companions. Admit the
   intersection at the file boundary, before Thor attribute, default,
   generic or implicit-return processing. Keep the original nodes and
   origins for ordinary package linking. -/
namespace Production.Standard.Packages.Companion
open Calls
set_option autoImplicit false

inductive Kind where
  | integer | boolean | view
  deriving DecidableEq, BEq, Repr

def kind (xs : List Node) : Option Kind :=
  match xs with
  | [t] => if t.text == "int" then some .integer else
      if t.text == "bool" then some .boolean else none
  | [b,t] => if b.text == "[" && b.body.isEmpty && t.text == "int" then some .view else none
  | _ => none

abbrev Scope := List (String × Kind)

def parameter (xs : List Node) : Option (String × Kind) := do
  let x::colon::ty := xs | none
  guard (x.id && colon.text == ":")
  return (x.text,← kind ty)

def magnitude (n : Node) : Bool :=
  let chars := n.text.toList
  !chars.isEmpty && chars.all Char.isDigit &&
    (chars.length == 1 || chars.head? != some '0') &&
    chars.foldl (fun k c => 10*k + (c.toNat - 48)) 0 < 2^63

def offset (s : Scope) : List Node → Bool
  | [x] => s.lookup x.text == some .integer || magnitude x
  | [op,x] => op.text == "-" && magnitude x
  | _ => false

def slots (s : Scope) (xs : List Node) : Option Kind := do
  match split ":" xs with
  | [item] =>
    guard (offset s item)
    return .integer
  | [lo,hi] =>
    guard ((lo.isEmpty || offset s lo) && (hi.isEmpty || offset s hi))
    return .view
  | _ => none

def simple (s : Scope) (xs : List Node) : Option Kind := do
  match xs with
  | [x] => s.lookup x.text
  | [x,y] =>
    if x.text == "len" && y.text == "(" then
      let a::rest := y.body | none
      guard (s.lookup a.text == some .view)
      if rest.isEmpty then return .integer
      let [index] := rest | none
      guard (index.text == "[" && slots s index.body == some .view)
      return .integer
    guard (s.lookup x.text == some .view && y.text == "[")
    slots s y.body
  | [x,op,y] =>
    guard (s.lookup x.text == some .integer && s.lookup y.text == some .integer)
    if ["+","-","*"].contains op.text then return .integer
    guard (["==","!=","<",">","<=",">="].contains op.text)
    return .boolean
  | _ => none

-- There is no implicit transfer of a slice from an unannotated proc.
-- Scalar readers can observe a subview through len. A writer has one
-- statement with an int value and a live slice parameter.
def signature (row : List Node) : Option (Scope × Option Kind) := do
  let f::a::b::word::params::parts := row | none
  guard (f.id && a.text == ":" && b.text == ":" && word.text == "proc" &&
    params.text == "(")
  let s ← (arguments params.body).mapM parameter
  guard ((s.map Prod.fst).Nodup && (s.lookup f.text).isNone)
  let body ← parts.getLast?
  guard (body.text == "{")
  let stmt := if body.body.getLast?.any (·.text == ";") then body.body.dropLast else body.body
  if parts.length == 1 then
    let [xs,idx,eq,val] := stmt | none
    guard (s.lookup xs.text == some .view && idx.text == "[" &&
      slots s idx.body == some .integer && eq.text == "=" && s.lookup val.text == some .integer)
    return (s,none)
  let arrow::ty := parts.dropLast | none
  guard (arrow.text == "->")
  let result ← kind ty
  guard (result != .view)
  let kw::rhs := stmt | none
  guard (kw.text == "return" && simple s rhs == some result)
  return (s,some result)

def supported (rows : List (List Node)) : Bool :=
  !rows.isEmpty && rows.all (fun row => (signature row).isSome)

end Production.Standard.Packages.Companion
