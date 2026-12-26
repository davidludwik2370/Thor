import P3Choice
import P3Attributes

/- Declaration annotations are not executable terms. Keep the original
   sites for advisory decisions and the entire initializer for execution.
   A possible reference that cannot be disambiguated here leaves the
   source reading open. It is never a proof of an invalid program. -/
namespace Production.Standard.General.Reference.Surface.Notices
open PartC Calls Attributes
set_option autoImplicit false
abbrev Nodes := List Node

structure Annotated where
  body : Nodes
  targets : Nodes := []
  policy : Policy := {}

def Annotated.tags (r : Annotated) : Policies :=
  r.targets.map (fun k => (k.site,r.policy))

-- An import has one advisory target at the keyword, including imports
-- which open several members. It cannot make an unused promise.
def isImport (xs : Nodes) := (peel xs {}).any fun (_,ts) =>
  ts.head?.any (·.text == "import")

def names (ts : Nodes) : Option Nodes := do
  let left := ts.takeWhile (·.text != ":")
  guard (left.length+1 < ts.length)
  let ks ← (arguments left).mapM fun term => do
    let k::endPart := term | none
    guard ((k.id || k.text == "main" || k.text == "_") &&
      (endPart.isEmpty || endPart.map Node.text == ["~"]))
    return k
  let named := ks.filter (·.text != "_")
  guard (!named.isEmpty && (named.map Node.text).Nodup)
  return named

def policyFor (top : Bool) (pol : Policy) (body : Nodes) : Option Annotated := do
  let k::_ := body | none
  guard (pol.problem.isNone && k.text != "@")
  if pol.start.isNone then return ⟨body,[],pol⟩
  if k.text == "import" then
    guard (top && pol.free.isNone && pol.unused.isNone && pol.ignoreAt.isSome)
    return ⟨body,[k],pol⟩
  guard (top || pol.free.isNone)
  let targets ← names body
  guard (pol.unused.isNone || !top || !targets.any (·.text == "main"))
  return ⟨body,targets,pol⟩

-- Local declarations and imports never acquire procedure contracts.
def annotate (top : Bool) (xs : Nodes) : Option Annotated := do
  let (a,body) ← peel xs {}
  guard a.contract.isEmpty
  policyFor top a.policy body

-- Keep physical semicolons distinct from the implicit line break after
-- a complete annotation. Preserve every other separator at its own site.
def sections (raw : ThorInput.Bytes) : Nat → Nodes → Option (List (Nodes × Nodes))
  | 0,_ => none
  | _+1,[] => some []
  | n+1,xs => do
    let first := xs.takeWhile (·.text != ";")
    let semi::rest := xs.drop first.length | return [(first,[])]
    let later ← sections raw n rest
    if first.head?.any (·.text == "@") then
      let (_,body) ← peel first {}
      if body.isEmpty then
        guard (raw[semi.site.2.1]? != some 59)
        let (next,sep)::tail := later | none
        guard (!next.isEmpty)
        return (first ++ next,sep)::tail
    return (first,[semi])::later

-- Only a genuine, nested declaration ends lookup of an outer variable.
-- Its initializer still sees the surrounding scope. In particular '='
-- is never a declaration. Unresolved labels and f-string fields are
-- deliberately conservative. A same-named ordinary string is data.
def occurs (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c::cs => needle.isPrefixOf (c::cs) || occurs needle cs

def different (k x : Node) : Bool :=
  let chars := x.text.toList
  x.site == k.site || (x.text != k.text &&
    !(chars.head? == some 'f' && (chars.contains '"' || chars.contains '`') &&
      occurs k.text.toList chars))

def avoids (k : Node) : Nat → Bool → Nodes → Bool
  | 0,_,_ => false
  | _+1,_,[] => true
  | n+1,inner,xs =>
    let first := xs.takeWhile (·.text != ";")
    let rest := xs.drop (first.length+1)
    let ordinary := fun (terms : Nodes) => terms.all fun x =>
      different k x && (x.body.isEmpty || avoids k n false x.body)
    let after := fun (_ : Unit) => avoids k n inner rest
    match first with
    | [b] => if b.text == "{" then avoids k n true b.body && after ()
      else ordinary first && after ()
    | x::colon::op::rhs =>
      if inner && x.text == k.text && colon.text == ":" &&
          ["=",">"].contains op.text && !rhs.isEmpty then ordinary rhs
      else if x.text == "when" && op.text == "{" && ["true","false"].contains colon.text then
        -- Only these closed, literal tests license pruning. An if is
        -- always checked on both paths, even with a constant condition.
        let selected := if colon.text == "true" then [op] else rhs
        ordinary selected && after ()
      else if x.text == "if" && first.getLast?.any (·.text == "{") then
        let test := first.takeWhile (·.text != "{")
        let arms := first.drop test.length
        ordinary test && arms.all (fun arm => arm.text == "else" ||
          (arm.text == "{" && avoids k n true arm.body)) && after ()
      else ordinary first && after ()
    | _ => ordinary first && after ()

def unmentioned (fuel : Nat) (ns : Nodes) (rows : List Nodes) : Bool :=
  ns.all fun name => rows.all (avoids name fuel false)

def containsTag : Nat → Nodes → Bool
  | 0,_ => true
  | n+1,xs => xs.any fun x => x.text == "@" || (!x.body.isEmpty && containsTag n x.body)

def procBody (xs : Nodes) : Bool :=
  xs[3]?.any (fun x => x.text == "proc" || x.text == "fn") &&
    xs.getLast?.any (·.text == "{")

-- Constant/procedure names may be visible before their declaration.
-- Mutable and immutable variables scope only over following statements.
def fixed (xs : Nodes) :=
  ((xs.dropWhile (·.text != ":"))[1]?).any (·.text == ":")

structure Checked where
  body : Nodes
  tags : Policies := []

def locals (raw : ThorInput.Bytes) : Nat → Nodes → Option Checked
  | 0,_ => none
  | n+1,xs => do
    if !containsTag (n+1) xs then return ⟨xs,[]⟩
    let parts ← sections raw (xs.length+1) xs
    let rows ← parts.mapM fun (terms,sep) => do
      if terms.isEmpty then return (Annotated.mk [] [] {},sep,[])
      let row ← annotate false terms
      let tokens := row.body
      let first::_ := tokens | none
      let mut body := []
      let mut tags := row.tags
      for x in tokens do
        if x.body.isEmpty || !containsTag n x.body then
          body := x::body
        else
          -- Never interpret a parameter list, argument list, attribute
          -- value or record field list as a declaration block.
          guard (x.text == "{" && ((tokens.length == 1) ||
            first.text == "if" || first.text == "for" ||
            (procBody tokens && tokens.getLast?.any (·.site == x.site))))
          let next ← locals raw n x.body
          tags := tags ++ next.tags
          body := Node.mk x.text x.site next.body :: body
      return ({row with body := body.reverse},sep,tags)
    let all := rows.map fun (r,_,_) => r.body
    for ((r,_,_),i) in rows.zipIdx do
      if r.policy.unused.isSome then
        let check := if fixed r.body then all else all.drop (i+1)
        guard (unmentioned (n+1) r.targets check)
    return ⟨rows.flatMap fun (r,sep,_) => r.body ++ sep,rows.flatMap (·.2.2)⟩

-- Only a callable has a body to inspect. Tag removal cannot turn a
-- previously non-callable declaration into a procedure definition.
def inside (raw : ThorInput.Bytes) (xs : Nodes) : Option Checked := do
  if !raw.contains 64 || !containsTag (raw.length+1) xs then return ⟨xs,[]⟩
  guard (procBody xs && !containsTag (raw.length+1) xs.dropLast)
  let last ← xs.getLast?
  let result ← locals raw (raw.length+1) last.body
  return ⟨xs.dropLast ++ [.mk last.text last.site result.body],result.tags⟩

end Production.Standard.General.Reference.Surface.Notices
