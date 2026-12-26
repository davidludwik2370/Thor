import P3FinalClaim

/- B3. Retain the nested syntax as well as the positional packets.
   The effective world is the only source of project bytes. An unsuccessful
   discovery or an absent parser answer does not constitute an error. -/
namespace Production.Standard.Final.Files
open PartC General General.Source
open ThorFrontDiscovery (Entry)
open ThorShipReads (run)
set_option autoImplicit false

def dialect (fs : Raw.Files) (file : String) : Option Dialect.Source :=
  FileRules.atSite (fs.map Prod.fst) (file,0,0)

def prepared (p : Platform) (x : Input) (i : Origins.Prepared) :=
  run (Physical.effective x) (Origins.prepare p (Origins.request x)) = some i

def selected (p : Platform) (x : Input) (i : Origins.Prepared) (fs : Raw.Files) :=
  prepared p x i ∧ Raw.read (Physical.effective x) p i = some fs

def bound (i : Origins.Prepared) (fs : Raw.Files) (m : Project) :=
  m.trees = Raw.packets fs ∧ m.basis.settings = i.command ∧
  m.basis.file = dialect fs

-- A frontier can fail inside a newly read directory, before the walk
-- records any file in the batch. Never consult files outside this prefix.
def frontier (p : Platform) (x : Input) (i : Origins.Prepared) (img : ThorFrontDiscovery.Image)
    (batch : List Entry) :=
  prepared p x i ∧ Raw.config p i = some img ∧
  ∃ walk request tail entries,
    Physical.Walked (Physical.effective x) (Raw.follow p i img) i.root walk ∧
    walk.pending = request :: tail ∧ request ∉ walk.visited ∧
    run (Physical.effective x) (Physical.files request) = some entries ∧
    batch = Physical.unseen walk.sources entries

def location (e : Entry) (span : ThorIndexRoute.Span) : Site :=
  (Origins.key e.dir e.name,span)

def bad (e : Entry) (span : ThorIndexRoute.Span) (rule : String) : Cause :=
  ⟨"read",rule,location e span,[]⟩

-- Only tokens are examined here. Quoted braces and comments cannot
-- create a delimiter error. Keep the first disagreeing closer, or the
-- innermost still open token at EOF.
def mismatch : List (String × ThorIndexRoute.Span) → ThorInput.Tokens →
    Option ThorIndexRoute.Span
  | stack, [] => stack.head?.map Prod.snd
  | stack, t::ts =>
    let word := ThorFrontParse.txt t
    let span := ThorFrontParse.extent t
    match [("(",")"),("[","]"),("{","}")].lookup word with
    | some close => mismatch ((close,span)::stack) ts
    | none =>
      if [")","]","}"].contains word then
        if stack.head?.map Prod.fst == some word then mismatch stack.tail ts
        else some span
      else mismatch stack ts

-- An absent packet alone is not evidence of bad source. Recognize
-- an operator immediately followed by an end of expression, on the
-- same continued token stream as the grammar. A lone colon is legal
-- in slices and empty cases. Postfix dereference also needs no RHS.
def unfinished : Bool → ThorInput.Tokens → Option (ThorIndexRoute.Span × String)
  | _, [] => none
  | afterColon, t::ts =>
    let word := ThorFrontParse.txt t
    let next := ts.head?.map ThorFrontParse.txt
    let endExpr := next.all fun s => [";", "}", ")", "]", ","].contains s
    -- The unexpected closer occupies the operand position. At EOF
    -- report the last real token instead of a fabricated source byte.
    let atFault := ThorFrontParse.extent (ts.head?.getD t)
    let binding := afterColon && [":", ">"].contains word &&
      next.all (fun s => [";", "}"].contains s)
    if endExpr && word == "@" then some (atFault,"missing-attribute")
    else if binding || (endExpr && ((Spec.Calculus.Update.operator word).isSome ||
        ["=", "+", "-", "*", "/", "%", "&&", "||", "==", "!="].contains word))
    then some (atFault,"missing-operand")
    else unfinished (word == ":") ts

-- Positive evidence of a missing separator. Require a complete first
-- expression in a statement or operand position, then a second atom
-- where the grammar requires an operator, separator or closing token.
-- In particular, an unknown keyword or an exhausted reader is no cause.
open ThorFrontParse in
def adjacent (ts : ThorInput.Tokens) : Option ThorIndexRoute.Span := do
  let (left,t::rest) ← expression ts | none
  guard (left.span.2 ≤ t.pos && left.span.1 < left.span.2)
  guard (isName t || (ThorFrontLex.number t.text).isSome ||
    t.text.head?.any (fun n => [34,39,96].contains n))
  let (right,_) ← expression (t::rest)
  guard (right.span.1 == t.pos)
  return extent t

def separation : ThorInput.Tokens → Option ThorIndexRoute.Span
  | [] => none
  | t::ts =>
    let s := ThorFrontParse.txt t
    if ["{",";","=","return","(",","].contains s || (Spec.Calculus.Update.operator s).isSome then
      (adjacent ts).orElse fun _ => separation ts
    else separation ts

def heading (u : Frontend.Unit) : Option ThorIndexRoute.Span :=
  match ThorFrontParse.continuations u.file.raw (ThorFrontParse.join u.pieces) with
  | kw::name::semi::_ =>
    if ThorFrontParse.txt kw != "package" then some (ThorFrontParse.extent kw)
    else if !ThorFrontParse.isName name then some (ThorFrontParse.extent name)
    else if ThorFrontParse.txt semi != ";" then some (ThorFrontParse.extent semi)
    else none
  | _ => some (u.tags.offset,u.file.raw.length)

-- Use the literal path, and never mistake a missing world response or
-- an SDK edge for a negative project lookup.
def importFault (p : Platform) (x : Input) (i : Origins.Prepared) (img : ThorFrontDiscovery.Image)
    (e : Entry) (row : ThorIndexFrontend.Row) : Option Cause := do
  guard (row.kind == "Import")
  let text ← Literal.unquote row.op
  let span := (row.wire.roles.lookup "path").getD row.span
  match Imports.resolve (Imports.library p i.root) img.collections e.dir text with
  | none => return bad e span "names-import"
  | some (.project (.package path _)) =>
    let some .missing := Physical.effective x (.binding path) | none
    return Packages.Missing.cause (path,location e span)
  | _ => none

def inFile (p : Platform) (x : Input) (i : Origins.Prepared) (img : ThorFrontDiscovery.Image)
    (e : Entry) : List Cause := Id.run do
  let cfg := ThorC1ScanBoundary.Physical.config img
  unless listedName cfg e do return []
  let whole := (0,e.raw.length)
  if (ThorFrontLex.decode e.raw).isNone then return [bad e whole "encoding"]
  let issues := ThorC1ScanBoundary.Surface.issues 0 e.raw
  let some (_,tags) := ThorC1ScanBoundary.Prologue.read cfg img.testing e.raw |
    -- Missing package token, as distinct from an unrecognized file tag.
    if let some ts := ThorFrontLex.scan e.raw 0 then
      if !(ts.any fun t => ThorFrontParse.txt t == "package") then
        return [bad e whole "package"]
    return []
  unless tags.active do return []
  if let some (atByte,_) := issues.head? then
    return [bad e (atByte,min (atByte+1) e.raw.length) "lexical"]
  let some (some u) := Frontend.select img e | return []
  if let some span := heading u then return [bad e span "package"]
  if let some span := mismatch [] u.pieces then return [bad e span "delimiter"]
  -- The header is checked above. Inspect the unrestricted tree before
  -- imposing the file dialect. Forcing Odin here hides both dialect
  -- faults in .odin and import faults in files with Thor extensions.
  let tokens := ThorFrontParse.continuations u.file.raw (ThorFrontParse.join u.pieces)
  let kw::pkg::_::body := tokens | return []
  let some ds := Frontend.Declarations.parse body |
    let cause := (unfinished false tokens).orElse fun _ =>
      (separation body).map fun span => (span,"missing-separator")
    return cause.toList.map fun (span,rule) => bad e span rule
  let packet := ThorFrontParse.exportTree e.raw (Frontend.fileNode u kw pkg ds)
  if !ThorFrontParse.thorMode e.name false && !ThorFrontParse.common packet then
    return [bad e whole "program-odin"]
  return packet.input.raw.filterMap (importFault p x i img e)

def first (p : Platform) (x : Input) (i : Origins.Prepared) (c : Cause) :=
  ∃ img batch, frontier p x i img batch ∧
    (batch.flatMap (inFile p x i img)).head? = some c

def conflict (fs : Raw.Files) : Option Cause := do
  fs.findSome? fun (u,t) => do
    let (_,prev) ← fs.find? (fun f => f.1.file.dir == u.file.dir)
    guard ((Raw.header t).name != (Raw.header prev).name)
    return bad u.file (← (Raw.header t).wire.roles.lookup "package") "package"

end Production.Standard.Final.Files
