import P3Instances

/- Check tagged declarations after specialization, but before any optional
   constant folding. A declaration's identity is its original binder site.
   Steps for runtime branches survive even when the condition is false. -/
namespace Production.Standard.Attributes
open PartC Calls Packages
set_option autoImplicit false

def allTags (pages : List Page) (fs : Calls.Package) : Policies :=
  pages.flatMap Page.tags ++ fs.flatMap fun (_,f) => f.tags

structure Occurrence where
  atUse : Site
  binder : Site
  deriving DecidableEq

def occurrence (ps : Policies) (p slot : Site) : List Occurrence :=
  if p != slot && (ps.lookup slot).any (·.unused.isSome) then [⟨p,slot⟩] else []

-- Synthetic cleanup has no source use. An explicit delete, including
-- one in defer, blames the operand rather than the whole call.
mutual
  def localStep (ps : Policies) : Step → List Occurrence
    | .read p k | .patch p k _ | .bind p k | .openFields p k | .free p k _ => occurrence ps p k
    | .short _ body | .retained _ body | .required _ _ _ body | .candidate _ _ _ _ body =>
      localUses ps body
    | .branch _ a b | .loop _ a b | .again _ a b => localUses ps a ++ localUses ps b
    | _ => []
  def localUses (ps : Policies) : List Step → List Occurrence
    | [] => []
    | x::xs => localStep ps x ++ localUses ps xs
end

def parsedName (pages : List Page) (x : Occurrence) : Option Site := do
  let some file := pages.find? (fun page => page.declarations.any
    (fun (_,d) => d.atName.1 == x.binder.1)) | none
  let ts ← ThorFrontLex.scan file.source 0
  let binder ← ts.find? (·.pos == x.binder.2.1)
  let useSite ← ts.find? fun t => x.atUse.2.1 ≤ t.pos && ThorFrontParse.finish t ≤ x.atUse.2.2 &&
    t.text == binder.text
  return (x.atUse.1,useSite.pos,ThorFrontParse.finish useSite)

def blame (o : Occurrence) : Cause := ⟨"check","attr-unused",o.atUse,[o.binder]⟩

-- A folded constant or a local alias of a procedure can disappear from
-- the runtime stream completely. Recover these uses from the active
-- source, looking up names in the referring file's import table.
def referenced (scope : Index) (ps : Policies) (name : String) (site : Site) :=
  match scope.lookup name with
  | some d => occurrence ps site d.atName
  | none => []

def uses (scope : Index) (ps : Policies) (constants : Choice.Constants) :
    Nat → List Node → Option (List Occurrence)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,x::xs => do
    if x.text == "@" then
      let (_,rest) ← peel (x::xs) {}
      return ← uses scope ps constants n rest
    if x.text == "when" then
      let row := xs.takeWhile (·.text != ";")
      let selected ← Choice.conditional (Choice.eval constants n) n (x::row)
      let test ← uses scope ps constants n (row.takeWhile (·.text != "{"))
      let hits ← selected.mapM (uses scope ps constants n)
      return test ++ hits.flatten ++ (← uses scope ps constants n (xs.drop row.length))
    -- Value choices, methods and selected expression arms require
    -- their own name judgments. Do not scan discarded arms as uses.
    guard (!Choice.tagged (x::xs))
    if let dot::field::more := xs then
      if x.id && dot.text == "." && field.id then
        let key := x.text ++ "." ++ field.text
        let refs := if (scope.lookup key).isSome then referenced scope ps key field.site
          else referenced scope ps x.text x.site
        return refs ++ (← uses scope ps constants n more)
    let children ← if x.body.isEmpty then some [] else uses scope ps constants n x.body
    let own := referenced scope ps x.text x.site
    -- A field name, formal or named-argument label is not a use of a
    -- global of the same spelling. Leave ambiguous labels unclassified.
    guard (own.isEmpty || !xs.head?.any (fun next => [":","="].contains next.text))
    return own ++ children ++ (← uses scope ps constants n xs)

def globalUses (pages : List Page) (paths : Paths) (r : Resolved) : Option (List Occurrence) := do
  let ps := pages.flatMap Page.tags
  if !ps.any (fun (_,a) => a.unused.isSome) then return []
  let ds ← declarations pages paths
  let hits ← ds.mapM fun d => do
    let constants := (r.inFile d.scope).constants
    uses d.scope ps constants d.file.weight d.decl.rhs
  return hits.flatten

-- Later reads through a promoted field use its own spelling, not
-- the receiver's name. A definitely earlier use (including the using
-- statement itself) determines the first diagnostic. Keep overlapping
-- ranges until token selection, regardless of execution order.
def contenders : List Occurrence → Option (List Occurrence)
  | [] => some []
  | first::rest => do
    guard (rest.all fun o => o.binder == first.binder && o.atUse.1 == first.atUse.1)
    let stop := rest.foldl (fun n x => min n x.atUse.2.2) first.atUse.2.2
    return (first::rest).filter fun o => decide (o.atUse.2.1 ≤ stop)

def errors (pages : List Page) (paths : Paths) (r : Resolved) (fs : Calls.Package) :
    Option (List Cause) := do
  let ps := allTags pages fs
  if let some issue := ps.findSome? (·.2.problem) then return [issue]
  let outside ← globalUses pages paths r
  let inside ← fs.mapM fun (_,f) => do
    if f.tags.isEmpty then return []
    (← contenders (localUses f.tags f.code)).mapM fun o => do
      return Occurrence.mk (← parsedName pages o) o.binder
  -- Multiple readers of one tagged declaration report its first use.
  -- Use original offsets, not destination commit or specialization order.
  if let start::rest := outside ++ inside.flatten then
    guard (rest.all fun o => o.binder == start.binder && o.atUse.1 == start.atUse.1)
    let first := rest.foldl (fun a b => if b.atUse.2.1 < a.atUse.2.1 then b else a) start
    return [blame first]
  return []

end Production.Standard.Attributes
