import P3Meaning
import ThorFrontParse

namespace Production.Standard.Calls
open PartC
open ThorFrontParse (txt finish join isName)
set_option autoImplicit false

-- Delimiters with exactly matched closers are single nodes. Empty groups
-- differ from missing ones. Offsets are half-open and refer to raw bytes.
inductive Node where
  | mk (text : String) (whereAt : Site) (inside : List Node)
def Node.text : Node → String | .mk t _ _ => t
def Node.site : Node → Site | .mk _ p _ => p
def Node.body : Node → List Node | .mk _ _ xs => xs
def Node.id (x : Node) :=
  isName ⟨ThorFrontResolve.spelling x.text,x.site.2.1⟩ &&
    !["main","fmt","int","bool","true","false","nil","make","delete","len",
      "cap","typeid","context","string","byte","i64","u64","uintptr"].contains x.text

def span (a b : Site) : Site := (a.1,a.2.1,b.2.2)
def region (xs : List Node) : Option Site := do
  return span (← xs.head?).site (← xs.getLast?).site

abbrev Layers := List (Node × List Node)
-- Only a pending question at the current nesting level can continue
-- through an implicit line separator. An explicit semicolon wins.
def waitingColon : List Node → Nat → Bool
  | [],_ => false
  | x::xs,k =>
    if x.text == ";" then false
    else if x.text == ":" then waitingColon xs (k+1)
    else if x.text == "?" then k == 0 || waitingColon xs (k-1)
    else waitingColon xs k

def group (file : String) (bs : ThorInput.Bytes) (acc : Layers × List Node) (t : ThorInput.Token) :
    Option (Layers × List Node) := do
  let key := txt t
  let s : Site := (file,t.pos,finish t)
  let x := Node.mk key s []
  if ["(","[","{"].contains key then return ((x,acc.2)::acc.1,[])
  if [")","]","}"].contains key then
    let (first,before)::tail := acc.1 | none
    guard ([("(",")"),("[","]"),("{","}")].contains (first.text,key))
    return (tail,.mk first.text (span first.site s) acc.2.reverse :: before)
  if key == ":" then
    if let semi::prev := acc.2 then
      if semi.text == ";" && bs[semi.site.2.1]? != some 59 && waitingColon prev 0 then
        return (acc.1,x::prev)
  return (acc.1,x :: acc.2)

def tokens (file : String) (bs : ThorInput.Bytes) : Option (List Node) := do
  -- Keep the simple reader's file restrictions outside text tokens.
  let special := fun (b : Nat) => b > 126 || b == 92 || b == 96
  guard (bs.all fun b => b == 10 || b == 9 || (32 ≤ b && b ≤ 255))
  guard (!(bs.zip (bs.drop 1)).contains (35,33))
  let ts := join (← ThorFrontLex.scan bs 0)
  if bs.any special then
    guard (ThorFrontLex.decode bs).isSome
    let quoted := ts.filter fun t => match t.text with
      | 34::_ | 39::_ | 96::_ | 102::34::_ | 102::96::_ | 102::33::34::_ | 102::33::96::_ => true
      | _ => false
    guard (bs.filter special == (quoted.flatMap (·.text)).filter special)
  let ([],rev) ← ts.foldlM (group file bs) ([],[]) | none
  return rev.reverse

def nodes (file : String) (bs : ThorInput.Bytes) : Option (List Node) := do
  -- Imports and directives require package-wide elaboration.
  guard (!bs.contains 47 && !bs.contains 35)
  tokens file bs

def split (sep : String) (xs : List Node) : List (List Node) :=
  xs.foldr (fun x parts => if x.text == sep then []::parts else
    match parts with
    | [] => [[x]]
    | y::ys => (x::y)::ys) [[]]

def arguments (xs : List Node) : List (List Node) :=
  if xs.isEmpty then [] else split "," xs

end Production.Standard.Calls
