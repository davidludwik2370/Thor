import P3GeneralScalars

/- A typed scalar field occupies its native bytes. The shared record
   layout has string keys and plain data slots. A reserved layout name
   connects each such slot to its declared type. No source record has
   that name. Converting the descriptor never allocates backing memory. -/
namespace Production.Standard.General.Resolved.Core.InlineScalar
open PartC Control
set_option autoImplicit false

abbrev Table := List (String × Abi)

def layout (t : Abi) : Option Calls.Shape := do
  let r ← t.reprOf
  let kind ← match t with
    | .named (.localName k) _ => some ("distinct/" ++ k)
    | .named (.enumeration k _) _ => some ("enum/" ++ k)
    | .named .duration _ => some "sdk/core:time.Duration"
    | .nativeWord _ | .floating _ => some "native"
    | _ => none
  let size := Scalars.bytes r
  guard ([1,2,4,8,16].contains size)
  return ⟨⟨"#scalar/" ++ kind ++ "/" ++ Scalars.tag r,size,size,[]⟩,if r == .flag then [0] else []⟩

def carrier (t : Abi) : Option Calls.Ty := (layout t).map Calls.Ty.record

def resolve (types : Table) (ty : Calls.Ty) : Option Abi := do
  let t ← types.lookup ty.name
  guard (carrier t == some ty)
  return t

def pack (t : Abi) (x : Item) : Option Item := do
  let s ← layout t
  let raw ← Scalars.image (← t.reprOf) x
  return .data (.record {raw with ty := s.layout.identity})

def unpack (t : Abi) (raw : Value) : Option Item := do
  let s ← layout t
  guard (raw.ty == s.layout.identity)
  let r ← t.reprOf
  Scalars.recover r {raw with ty := Scalars.tag r}

def showField (t : Abi) (raw : Value) : Option String := do
  let item ← unpack t raw
  if let some fs := t.members then
    let (_,v) ← Scalars.integralValue item
    if let some name := EnumLayout.first v fs then return "\"" ++ name ++ "\""
    return EnumLayout.display fs v
  if t == .duration then return Scalars.durationString (← Scalars.integralValue item).2
  Fixed.render item

theorem agreement {types ty t} (ok : resolve types ty = some t) :
    types.lookup ty.name = some t ∧ carrier t = some ty := by
  unfold resolve at ok
  obtain ⟨_,found,tail⟩ := Option.bind_eq_some_iff.mp ok
  simp [Option.bind_eq_some_iff,guard,failure] at tail
  obtain ⟨eq,rfl⟩ := tail
  exact ⟨found,eq⟩

theorem bytesOnly {t : Abi} {v : Item} {raw : Value}
    (ok : unpack t raw = some v) :
    ∃ r, t.reprOf = some r ∧ raw.references = [] ∧ raw.bits.length = Scalars.bytes r := by
  unfold unpack at ok
  obtain ⟨_,_,guarded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp guarded
  obtain ⟨r,hr,back⟩ := Option.bind_eq_some_iff.mp tail
  unfold Scalars.recover at back
  obtain ⟨_,dec,_⟩ := Option.bind_eq_some_iff.mp back
  unfold Scalars.unpack at dec
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp dec
  simp [guard,failure] at h
  exact ⟨r,hr,by grind,h.1⟩

end Production.Standard.General.Resolved.Core.InlineScalar
