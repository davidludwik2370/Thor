import P3NativePatch
import P3Frontend

/- Data needed for unused-local recovery in rust/src/backend.rs. Run
   the grammar on these exact bytes. For syntax outside its fragment,
   keep the missing parser visible, independently of any diagnostic. -/
namespace Production.Delivery.Child.Decl
open ThorInput (Bytes)
open ThorIndexFrontend (Wire)
open ThorIndexRoute (Span)
open ThorC1ScanBoundary.Prologue (collectTags)
set_option autoImplicit false

structure Parsed where
  nodes : Wire
  tags : List Bytes
  dos : List Span

def parseFile (thor : Bool) (raw : Bytes) : Option Parsed := do
  let bom := ThorFrontLex.bomWidth raw
  let header ← collectTags (true,true) (raw.length+1) (raw.drop bom) bom
  let atPkg := header.packageAt
  let tokens ← ThorFrontLex.scan (raw.drop atPkg) atPkg
  let kw::pkg::semi::body := ThorFrontParse.continuations raw (ThorFrontParse.join tokens) | none
  guard (ThorFrontParse.txt kw == "package" && ThorFrontParse.isName pkg &&
    ThorFrontParse.txt semi == ";")
  let ds ← ThorFrontParse.decls body.length body
  let packet := ThorFrontParse.exportTree raw
    (ThorFrontParse.fileTree raw atPkg kw pkg ds)
  guard (thor || ThorFrontParse.common packet)
  let dos := tokens.filterMap fun t =>
    if t.text == ThorInput.word "do" then some (ThorFrontParse.extent t) else none
  return ⟨ThorFrontResolve.rows packet.input,header.tags.map ThorInput.Token.text,dos⟩

abbrev Missing := Bool → Bytes → Option Parsed

def read (missing : Missing) (thor : Bool) (raw : Bytes) :=
  parseFile thor raw <|> missing thor raw

theorem fixed {thor raw parsed} (ok : parseFile thor raw = some parsed)
    (missing : Missing) : read missing thor raw = some parsed := by
  simp [read,ok]

theorem gap {thor raw} (missing : Missing) (absent : parseFile thor raw = none) :
    read missing thor raw = missing thor raw := by
  simp [read,absent]

def untag : List Char → List Char
  | '#'::'+'::cs => untag cs
  | cs => cs

def vetTag (raw : Bytes) : Bool :=
  match ThorFrontLex.decode raw with
  | none => false
  | some text =>
    ((untag text.toList).dropWhile whitespace).takeWhile (fun c => !whitespace c)
      == "vet".toList

-- AST parents always precede children. Searching by the number of
-- rows also bounds malformed inputs. Only strictly earlier parents count.
def inProcedure (w : Wire) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,id =>
    match w[id]?.bind (·.parent) with
    | some parent =>
      parent < id && ((w[parent]?.any (·.kind == "Procedure")) || inProcedure w fuel parent)
    | none => false

def declaration (row : ThorIndexFrontend.Row) (off : Nat) :=
  row.kind == "Declaration" &&
    ((row.wire.groups.lookup "names").getD []).any fun name => name.1 == off

def tokenBefore (spans : List Span) (low high : Nat) :=
  spans.reverse.find? (fun s => low ≤ s.1 && s.1 < high)

-- A short body needs its own nearest 'do' within the parent, not
-- any matching word in a string, comment or sibling block.
def wrapper (raw : Bytes) (p : Parsed) (block : ThorIndexFrontend.Row) :
    Option (Option Block) := do
  let start := block.span.1
  if raw[start]? == some 123 then return none
  let parent ← p.nodes[block.parent.getD p.nodes.length]?
  let tok ← tokenBefore p.dos parent.span.1 start
  guard (tok.2 == tok.1+2)
  return some ⟨tok.1,start,block.span.2⟩

end Production.Delivery.Child.Decl
