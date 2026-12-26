import P3GeneralHeaderRights
import P3GeneralInlineScalar

/- Named records use the ordinary native layout. Constructors carry
   fields in *written* order. Projection and printing use the declaration,
   so changing initializer order never reorders the representation. -/
namespace Production.Standard.General.Resolved.Core.Records
open PartC Control
set_option autoImplicit false

-- Two local declarations at different sites remain distinct even
-- when the spelling, fields, offsets and size all happen to agree.
def localName (name : String) (site : Site) : String :=
  name ++ "#" ++ toString site.2.1 ++ "#" ++ toString site.2.2 ++ "#" ++ site.1

def caption (s : Calls.Shape) : String :=
  String.ofList (s.layout.identity.toList.takeWhile (· != '#'))

def supported (t : Calls.Ty) := t.plain || t == .slice || t == .info .text

-- Storage inside a record follows the 64-bit runtime layout. The
-- reference carries one logical ticket for the entire exact number,
-- never a client-visible backend field. Its first 16 bytes describe
-- that ticket. The remaining bytes keep later field offsets intact.
def numericShape (k : Numbers.Kind) : Calls.Shape :=
  ⟨⟨k.name, if k == .integer then 56 else 112, 8, []⟩,[]⟩

def embedded (t : Calls.Ty) : Option Numbers.Kind := do
  let .record shape := t | none
  let k ← Numbers.Kind.read shape.layout.identity
  guard (shape == numericShape k)
  return k

def fieldAbi (t : Calls.Ty) : Abi :=
  match embedded t with
  | some k => .big k
  | none => .base t

def memberType (c : Calls.Catalogue) (ts : List Calls.Node) : Option Calls.Ty := do
  if let [t] := ts then
    if let some k := Numbers.Kind.read t.text then return .record (numericShape k)
  c.simple ts

def canonicalField (c : Calls.Catalogue) (key : String) : Option Calls.Ty :=
  match Numbers.Kind.read key with
  | some k => some (.record (numericShape k))
  | none => if key == "string" then some (.info .text) else c.canonical key

-- Keep the earlier plain reader separate. Offsets and padding use the
-- same native placement, with each slice or string header occupying two words.
def recordLayout (name : String) (members : List (String × Calls.Ty)) :
    Option Calls.Shape := do
  guard (members.all (fun m => supported m.2))
  guard (!members.isEmpty && (members.map Prod.fst).Nodup)
  let (bytes,a,items,tests) := members.foldl (fun (past,big,items,booleans) f =>
    let start := Calls.align past f.2.alignment
    let desc := (f.1,start,f.2.name)
    (start+f.2.width,max big f.2.alignment,desc::items,
      booleans ++ f.2.bools.map (start+·))) (0,1,[],[])
  return ⟨⟨name,Calls.align bytes a,a,items.reverse⟩,tests⟩

def fields (c : Calls.Catalogue) (shape : Calls.Shape) : Option (List Calls.Field) :=
  shape.layout.fields.mapM fun (name,pos,key) => do
    let ty ← canonicalField c key
    guard (supported ty && pos + ty.width ≤ shape.layout.width)
    return ⟨name,pos,ty⟩

def store (raw : Value) (item : Calls.Field × Calls.Datum) : Option Value := do
  let (f,d) := item
  -- Inline string bytes, even a literal exactly 16 bytes long, cannot
  -- be mistaken for a stored header. prepare supplies its backing.
  if f.ty == .info .text then
    match d with
    | .textOwner _ => pure ()
    | .record v => guard (v = Text.vacant)
    | _ => none
  let v ← Rights.encode d
  guard (v.ty == f.ty.native && v.bits.length == f.ty.width &&
    f.offset + f.ty.width ≤ raw.bits.length)
  return Production.overwrite 8 raw f.offset v

def build (shape : Calls.Shape) (fs : List Calls.Field) (args : List Calls.Datum) :
    Option Calls.Datum := do
  guard (fs.length == args.length)
  let zero : Value := ⟨shape.layout.identity,List.replicate shape.layout.width 0,[]⟩
  return .record (← (fs.zip args).foldlM store zero)

-- Only an intact pointer representation crosses a projection. Scalar
-- decoding still rejects any pointer in the scalar's own byte range.
def decode (t : Calls.Ty) (v : Value) : Option Calls.Datum := do
  if t == .info .text || t == .slice then return ← Rights.read t v
  let .record shape := t | Calls.decode t v
  guard (t.native == v.ty && v.bits.length == shape.layout.width &&
    v.bits.all (· < 256) && shape.boolBytes.all (fun i => v.bits[i]?.any (· ≤ 1)) &&
    (v.references.map Prod.fst).Nodup &&
    v.references.all (fun (i,_) => i % 8 == 0 && i+8 ≤ v.bits.length))
  return .record v

def project (raw : Value) (f : Calls.Field) : Option Calls.Datum := do
  guard (f.offset + f.ty.width ≤ raw.bits.length)
  decode f.ty (Production.bytesAt 8 raw f.offset f.ty.width f.ty.native)

-- A whole reference copied from an initializer can be projected again
-- at exactly the same relative offset, including in an inner record.
theorem roundtrip {dst src : Value} {i j : Nat} {r : Ref} (tag : String)
    (fits : i + src.bits.length ≤ dst.bits.length) (whole : j + 8 ≤ src.bits.length) :
    (j,r) ∈ (bytesAt 8 (Production.overwrite 8 dst i src) i src.bits.length tag).references ↔
      (j,r) ∈ src.references := by
  constructor
  · intro h
    have h' := (copiedReference _ _ _ _ _ _ _ h).2.2.2
    rcases writtenPointer h' with ⟨_,a|a|a⟩ | ⟨k,eq,mem,_⟩
    · simp at a
      rw [a] at whole
      contradiction
    · omega
    · omega
    · have : k = j := by omega
      exact this ▸ mem
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨(i+j,r), List.mem_append.mpr (.inr ?_), ?_⟩
    · exact List.mem_filterMap.mpr ⟨(j,r),h,by simp [whole]⟩
    · have len : i + j + 8 ≤ (Production.overwrite 8 dst i src).bits.length := by
        simp [Production.overwrite]
        omega
      simp [len,show i+j+8 ≤ i+src.bits.length by omega]

def split : Abi → Option (Calls.Shape × List Nat)
  | .base (.record s) => some (s,[])
  | .guarded s frozen => some (s,frozen)
  | _ => none

def qualify (shape : Calls.Shape) (locks : List Nat) : Abi :=
  if locks.isEmpty then .base (.record shape) else .guarded shape locks

def slots (c : Calls.Catalogue) : Nat → Calls.Shape → Option (List Nat)
  | 0,_ => none
  | k+1,shape => do
    let groups ← (← fields c shape).mapM fun f => do
      if (embedded f.ty).isSome then return []
      match f.ty with
      | .slice => return [f.offset]
      | .record t => return (← slots c k t).map (f.offset + ·)
      | _ => return []
    return groups.flatten

-- Text has no writable elements, so it is absent from the slice
-- lock map. It still requires an ownership proof on a pure return.
def textInShape (c : Calls.Catalogue) : Nat → Calls.Shape → Option Bool
  | 0,_ => none
  | k+1,shape => do
    let members ← (← fields c shape).mapM fun f => do
      match f.ty with
      | .info .text => return true
      | .record child => textInShape c k child
      | _ => return false
    return members.any id

def carriesText (c : Calls.Catalogue) : Abi → Option Bool
  | .fixed _ elem | .literalSpan elem => carriesText c elem
  | .base (.record s) | .guarded s _ => textInShape c (c.records.length + 1) s
  | .base (.info .text) => some true
  | _ => some false

def freeze (c : Calls.Catalogue) : Abi → Option Abi
  | .fixed n t => (freeze c t).map (.fixed n)
  | .base (.record s) | .guarded s _ => do
    return qualify s (← slots c (c.records.length + 1) s)
  | .base .slice | .protectedSlice => some .protectedSlice
  | t => some t

def inside (f : Calls.Field) (i : Nat) : Bool :=
  f.offset ≤ i && i + 8 ≤ f.offset + f.ty.width

def part (locks : List Nat) (f : Calls.Field) : Abi :=
  match f.ty with
  | .slice => if locks.contains f.offset then .protectedSlice else .base .slice
  | .record t => qualify t ((locks.filter (inside f)).map (· - f.offset))
  | _ => .base f.ty

-- A projected slot keeps its physical locks. At the language
-- boundary a numeric slot exposes a number and no backend fields.
def readPart (locks : List Nat) (f : Calls.Field) : Abi :=
  if (embedded f.ty).isSome then fieldAbi f.ty else part locks f

def physical : Abi → Abi
  | .guarded s _ => .base (.record s)
  | .protectedSlice => .base .slice
  | t => t

def shifted (f : Calls.Field) : Abi → List Nat
  | .protectedSlice => [f.offset]
  | .guarded _ locks => locks.map (f.offset + ·)
  | _ => []

def member (shape : Calls.Shape) (f : Calls.Field) : Bool :=
  supported f.ty && shape.layout.fields.contains (f.key,f.offset,f.ty.name) &&
    f.offset + f.ty.width ≤ shape.layout.width

def fieldsFit (shape : Calls.Shape) (fields : List Calls.Field) (types : List Abi) : Bool :=
  decide (fields.map Calls.Field.key).Nodup && fields.all (member shape) &&
    types == fields.map (fun f => fieldAbi f.ty)

theorem distinct {shape fields types} (ok : fieldsFit shape fields types) :
    (fields.map Calls.Field.key).Nodup ∧ (∀ f ∈ fields, member shape f) ∧
    types = fields.map (fun f => fieldAbi f.ty) := by
  simpa [fieldsFit,List.all_eq_true,and_assoc] using ok

-- The only operation that can clear a protected slot is a successful
-- assignment to that exact header. Nested paths descend inline records,
-- never through a slice or another indirect edge.
def slot : Calls.Shape → List Calls.Field → Option Nat
  | _,[] => none
  | shape,f::rest => do
    guard (member shape f)
    match f.ty with
    | .record child => return f.offset + (← slot child rest)
    | .slice => guard rest.isEmpty; return f.offset
    | _ => none

def afterStore (shape : Calls.Shape) (locks : List Nat) (path : List Calls.Field) :
    Option Abi := do
  let atByte ← slot shape path
  guard (locks.contains atByte)
  return qualify shape (locks.filter (· != atByte))

theorem otherLocks {i j : Nat} {locks : List Nat} (other : i ≠ j) :
    i ∈ locks.filter (· != j) ↔ i ∈ locks := by simp [other]

def location (shape : Calls.Shape) (f : Calls.Field) (w : Window) : Option Window := do
  guard (member shape f && w.size == shape.layout.width)
  w.project f.offset f.ty.width w.mutable

theorem projected {shape f w v} (ok : location shape f w = some v) :
    member shape f ∧ w.size = shape.layout.width ∧
    w.project f.offset f.ty.width w.mutable = some v := by
  obtain ⟨_,h,step⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at h
  exact ⟨h.1,h.2,step⟩

def depth : Abi → Nat
  | .fixed _ ty => depth ty + 1
  | _ => 0

def includesRecord : Abi → Bool
  | .fixed _ ty => includesRecord ty
  | .base (.record _) | .guarded .. => true
  | _ => false

-- Each descent consumes one fixed dimension or a distinct layout
-- from the acyclic catalogue. A nested field inherits its declared type.
-- Read slice elements when display runs. Projecting or copying the
-- enclosing record itself never walks the referenced data.
def present (p : Site) (c : Calls.Catalogue) (types : InlineScalar.Table) : Nat → Abi → Item → (String → Code) → Code
  | 0,_,_,_ => malformed "record depth"
  | k+1,.fixed n t,.array xs,next =>
    if xs.length != n then malformed "record extent" else
    xs.foldr (fun x rest rev => present p c types k t x fun s => rest (s::rev))
      (fun rev => next ("[" ++ String.intercalate ", " rev.reverse ++ "]")) []
  | k+1,.base (.record s),.data (.record raw),next
  | k+1,.guarded s _,.data (.record raw),next =>
    if raw.ty != s.layout.identity || raw.bits.length != s.layout.width then
      malformed "record layout"
    else if let some t := InlineScalar.resolve types (.record s) then
      match InlineScalar.showField t raw with
      | some text => next text
      | none => malformed "scalar field"
    else match fields c s with
      | none => malformed "record type"
      | some fs =>
        fs.foldr (fun f rest rev =>
          -- Native display requires the caller’s formatter registry.
          if (embedded f.ty).isSome then malformed "numeric formatter registry" else
          match project raw f with
          | none => malformed "record projection"
          | some d => present p c types k (.base f.ty) (.data d) fun value =>
            rest ((f.key ++ " = " ++ value)::rev))
          (fun rev => next (caption s ++ "{" ++ String.intercalate ", " rev.reverse ++ "}")) []
  | _+1,.base .slice,.data (.view w),next =>
    Fixed.snapshot p w fun v =>
      match Fixed.render v with
      | some s => next s
      | none => malformed "record slice"
  | _+1,.base (.info .text),.data d,next => Text.quoted p d next
  | _+1,.base .int,.data (.number i),next => next (toString i.toInt)
  | _+1,.base .bool,.data (.flag b),next => next (if b then "true" else "false")
  | _,_,_,_ => malformed "record display"

def display (p : Site) (shapes : List Calls.Shape) (types : InlineScalar.Table)
    (ty : Abi) (v : Item) : Code :=
  present p {records := shapes} types (depth ty + shapes.length + 1) ty v fun s =>
    .action (.advance p (Effect.io "stdout" (ThorFrontResolve.spelling (s ++ "\n"))) skip)

end Production.Standard.General.Resolved.Core.Records
