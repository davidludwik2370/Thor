import P3IterationParts

/- One left-to-right construction. Sequence destinations append, keyed
   destinations replace. A row may itself carry references. Insertion
   never recursively clones or destroys those references. -/
namespace Production.Standard.Calls.Gather
open PartC
set_option autoImplicit false

def keyed (dest : Shape) := dest == some .keys || dest == some .pairs

def put {K V : Type} [DecidableEq K] (dest : Shape)
    (prior : List (K × V)) (pair : K × V) : List (K × V) :=
  pair :: (if keyed dest then prior.filter (fun kv => decide (kv.1 ≠ pair.1)) else prior)

def appendRows {K V : Type} [DecidableEq K] (dest : Shape)
    (prior rows : List (K × V)) := rows.foldl (put dest) prior

def result : Shape → Ty
  | none => .slice
  | some k => .table k

def spreadable (dest source : Shape) : Bool :=
  if dest == some .pairs then source == some .pairs
  else source.isNone || source == some .growing || (dest == some .keys && source == some .keys)

-- A single predicate before the contribution. The two halves of a
-- map entry remain separate expressions, even for a repeated key.
abbrev Reader := Check → List Node → Option Expr

def integer (read : Reader) (c : Check) (xs : List Node) := argumentIndex (read c) xs

def output (read : Reader) (c : Check) (p : Site) (dest : Shape)
    (terms : List Node) (spread : Bool) : Option (List Step) := do
  let a::more := terms | none
  if a.text == ".." then
    guard spread
    let xs ← read c more
    let source ← match xs.ty with
      | some .slice => some none
      | some (.table k) => some (some k)
      | _ => none
    guard (spreadable dest source)
    return xs.code ++ [.gather p (.spread dest source)]
  let values ← if dest == some .pairs then do
      let key := terms.takeWhile (·.text != "=")
      let _::value := terms.drop key.length | none
      pure ((← integer read c key) ++ (← integer read c value))
    else integer read c terms
  return values ++ [.gather p (.insert dest)]

def split (word : String) (ts : List Node) : Option (List Node × Node × List Node) := do
  let left := ts.takeWhile (·.text != word)
  let op::right := ts.drop left.length | none
  guard (!left.isEmpty && !right.isEmpty)
  return (left,op,right)

def localName (c : Check) (v : Node) : Option Check :=
  if v.text == "_" then some c else Iteration.localInt c v

-- An immutable array value has no mutable header to observe. Unlike a
-- live slice, it can be indexed from its value snapshot without a heap
-- access. This path is only for established arrays of machine integers.
def sequence (read : Reader) (outer child : Check) (source : List Node)
    (cursor header index tag : Site) (value : Option Site) (bits : Nat) :
    Option Iteration.Parts := do
  if let some (.sequence a) := outer.constant source then
    guard (a.outer == .array && a.elem == .number "int" && a.content.length < 2^63)
    let words ← a.content.mapM fun item => do
      let .num n := item | none
      guard (-(2^63) ≤ n && n < 2^63)
      pure (BitVec.ofInt 64 n)
    let fetch := match value with
      | none => []
      | some v => [Step.read v cursor,.gather v (.element words),.bind v v]
    return {entry := [.push (.number 0),.bind cursor cursor]
            test := [.read cursor cursor,.push (.number (BitVec.ofNat 64 words.length)),.binary .lt]
            visit := Iteration.gate cursor tag bits ++ [.read index cursor,.bind index index] ++
              fetch ++ Iteration.nextIndex cursor
            context := child, element := value}
  let input ← read outer source
  guard (input.ty == some .slice || input.ty == some (.table .growing))
  return Iteration.byValue cursor header index tag value bits input.code child

-- The upper bound of a comprehension is evaluated once. An ordinary
-- typed loop tests the original upper expression at every iteration.
-- Use a private cell for the captured bound, disjoint from the loop's
-- own cursor, last-value and liveness slots.
def iterator (read : Reader) (c : Check) (p : Site) (head sep : Node)
    (names source : List Node) : Option Iteration.Parts := do
  let name::tail := names | none
  let child ← localName c name
  let low := source.takeWhile fun x => x.text != "..<" && x.text != "..="
  if let op::high := source.drop low.length then
    guard (tail.isEmpty || tail.map Node.text == [":","int"])
    let lo ← integer read c low
    let hi ← integer read c high
    let bound := span sep.site op.site
    let parts := Iteration.rangeSteps head.site op.site sep.site name.site
      (op.text == "..=") lo [.read bound bound] child
    return {parts with entry := parts.entry ++ hi ++ [.bind bound bound]}
  let value := if name.text == "_" then none else some name.site
  if tail.isEmpty then
    return ← sequence read c child source head.site sep.site (span head.site sep.site) p value 63
  let [comma,ix] := tail | none
  guard (comma.text == ",")
  let (index,tag,bits) ← if ix.text == "(" then do
      let [i,colon,ty] := ix.body | none
      guard (colon.text == ":" && (c.catalogue.names.lookup ty.text).isNone)
      pure (i,ty,← Iteration.width ty.text)
    else pure (ix,ix,63)
  guard (index.text != name.text && index.text != "_")
  let child ← Iteration.localInt child index
  let scope := if ix.text != "(" || tag.text == "int" then child else
    {child with indexTypes := (index.site,tag.text)::child.indexTypes}
  sequence read c scope source head.site sep.site index.site tag.site value bits

def destination (xs : List Node) : Option (Shape × Node) := do
  match xs with
  | [group] =>
    guard (group.text == "[" && group.body.any (·.text == "for"))
    return (none,group)
  | [a,b,group] =>
    guard (group.text == "{")
    if a.text == "set" && b.text == "[" && b.body.map Node.text == ["int"] then
      return (some .keys,group)
    guard (a.text == "[" && b.text == "int")
    if a.body.map Node.text == ["dynamic"] then return (some .growing,group)
    guard (a.body.isEmpty && group.body.any (·.text == "for"))
    return (none,group)
  | [a,b,t,group] =>
    guard (a.text == "map" && b.text == "[" && b.body.map Node.text == ["int"] &&
      t.text == "int" && group.text == "{")
    return (some .pairs,group)
  | _ => none

mutual
  def nested : Node → Bool
    | .mk k _ xs => k == "for" || nestedIn xs
  def nestedIn : List Node → Bool
    | [] => false
    | x::xs => nested x || nestedIn xs
end

def construction (read : Reader) (c : Check) (p : Site) (dest : Shape)
    (body : List Node) : Option (List Step) := do
  if !body.any (·.text == "for") then
    -- Ordinary map and dynamic literals require the Odin file feature.
    -- A Thor set literal is available without it.
    guard (dest == some .keys)
    let rows ← (Choice.elements body).mapM fun item => output read c p dest item false
    return rows.flatten
  let (out,head,terms) ← split "for" body
  guard (!nestedIn out && !nestedIn terms)
  let (names,sep,rest) ← split "in" terms
  let source := rest.takeWhile (·.text != "if")
  let parts ← iterator read c p head sep names source
  let actions ← output read parts.context p dest out true
  let insert ← if let cond::rhs := rest.drop source.length then do
      guard (!rhs.any (·.text == "if"))
      let pred ← read parts.context rhs
      guard (pred.ty == some .bool)
      pure (pred.code ++ [.branch cond.site actions []])
    else pure actions
  return parts.entry ++ [.loop head.site parts.test (parts.visit ++ insert)]

def build (read : Reader) (c : Check) (xs : List Node) : Option Expr := do
  let (dest,group) ← destination xs
  let p ← region xs
  let code ← construction read c p dest group.body
  return ⟨some (result dest),[.gather p .start] ++ code ++ [.gather p (.seal dest)],false⟩

end Production.Standard.Calls.Gather
