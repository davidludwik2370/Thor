import P3GeneralRecords

/- A string value can be a constant or a header into allocated storage.
   Preserve the latter across assignments and calls. Access the bytes
   only at the consumer, so a stale header still denotes stale storage. -/
namespace Production.Standard.General.Resolved.Core.Text
open PartC Control
set_option autoImplicit false

def emit (p : Site) (v : Calls.Datum) (ending : ThorInput.Bytes) : Code :=
  inspect p v fun d =>
    match Calls.chunk d with
    | some bytes => .action (.advance p (Effect.io "stdout" (bytes ++ ending)) skip)
    | none => malformed "text output"

def print (p : Site) (v : Calls.Datum) : Code := emit p v [10]

-- Core string comparisons operate on bytes. Read each current view through
-- the same store interface as formatting, after argument evaluation.
def affix (p : Site) (atEnd : Bool) (whole piece : Calls.Datum) : Code :=
  inspect p whole fun a => inspect p piece fun b =>
    match Calls.chunk a, Calls.chunk b with
    | some x, some y =>
      let agrees := if atEnd then y.reverse.isPrefixOf x.reverse else y.isPrefixOf x
      values [.data (.flag agrees)]
    | _,_ => malformed "string comparison"

-- All arguments are already values before formatting begins. In
-- particular a later argument can change the backing an earlier
-- argument will read. String arguments use raw bytes, without quotes.
def output (p : Site) (done : List ThorInput.Bytes → Code) : List Item → List ThorInput.Bytes → Code
  | [],rev => done rev.reverse
  | item::rest,rev =>
    match item with
    | .data (.textOwner w) => inspect p (.textOwner w) fun d =>
        match Calls.chunk d with
        | some bytes => output p done rest (bytes::rev)
        | none => malformed "text argument"
    | .data (.view w) => Fixed.snapshot p w fun array =>
        match Fixed.render array with
        | some text => output p done rest (ThorFrontResolve.spelling text::rev)
        | none => malformed "slice argument"
    | .data (.record raw) =>
        match Calls.chunk (.record raw) with
        | some bytes => output p done rest (bytes::rev)
        | none => malformed "record argument"
    | _ => match Fixed.render item with
        | some s => output p done rest (ThorFrontResolve.spelling s::rev)
        | none => malformed "line argument"

def line (p : Site) : List Item → List ThorInput.Bytes → Code :=
  output p fun rows =>
    let bytes := (List.intersperse [32] rows).flatten ++ [10]
    .action (.advance p (Effect.io "stdout" bytes) skip)

def field (p widthAt : Site) (spec : Interpolation.Spec)
    (v : Calls.Datum) (width : Int) : Code :=
  if width < 0 then trap widthAt "width" else
    inspect p v fun d =>
      match (Calls.scalarField d).bind (Interpolation.render spec width.toNat) with
      | some bs => values [.data (Calls.textChunk bs)]
      | none => malformed "unsupported field"

def compatible (t : Calls.Ty) (spec : Interpolation.Spec) : Bool :=
  match t with
  | .int => Interpolation.allowed "int" spec && (spec.verb == 'T' || Interpolation.integral spec)
  | .bool => Interpolation.allowed "bool" spec
  | .info .text => Interpolation.allowed "string" spec
  | _ => false

-- The default allocator's exact clone of zero bytes is the empty
-- header. Do this after rendering all fields, including those with
-- effects. There is no storage to release or to leave outstanding.
def join (p : Site) (parts : List Item) : Code :=
  let bs := parts.mapM fun x => match x with
    | .data v => Calls.chunk v
    | _ => none
  match bs with
  | none => malformed "expected rendered field"
  | some rows =>
    let bytes := rows.flatten
    if bytes.isEmpty then values [.data (Calls.textChunk [])]
    else .fresh fun n =>
      .action (.allocate p n 0 ⟨"string",bytes,[]⟩ fun w => values [.data (.textOwner w)])

theorem emptyJoin (p : Site) :
    join p [] = values [.data (Calls.textChunk [])] ∧
    join p [.data (Calls.textChunk []),.data (Calls.textChunk [])] =
      values [.data (Calls.textChunk [])] := ⟨rfl,rfl⟩

theorem staleHeader (p : Site) (w : Window) (resume) :
    inspect p (.textOwner w) resume =
      .action (.load p w 0 w.size "string" fun raw => resume (.record raw)) := rfl

theorem invalidWidth (p q : Site) (spec : Interpolation.Spec) (value : Calls.Datum)
    {n : Int} (bad : n < 0) : field p q spec value n = trap q "width" := by
  simp [field,bad]

end Production.Standard.General.Resolved.Core.Text
