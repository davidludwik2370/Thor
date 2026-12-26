import P3GeneralRendered

/- Logical storage for direct exact values. A word-sized indirection
   distinguishes a variable's own header from the backing it currently
   owns. This is a reference model, independent of native limb layout.
   Every data access goes through the ordinary Control instructions. -/
namespace Production.Standard.General.Resolved.Core.Big
open PartC Control
set_option autoImplicit false

inductive Op where
  | localValue | destroy | fromInt | rational | fraction
  | parsePair | parse (k : Numbers.Kind)
  | toText | isZero | equal | part (name : String)
  | unary (op : String) | binary (op : String)
  | setFraction (recover : Bool)
  | errorIs (division : Bool)

def zero : Numbers.Kind → Numbers.Number
  | .integer => .whole 0
  | .rational => .fraction 0

def vacant : Value := ⟨"numeric owner",List.replicate 16 0,[]⟩

-- Only the owner slot can decode the release ticket. The parameter
-- and value representations expose neither the slot nor its target.
def header (w : Window) : Value :=
  ⟨"numeric owner",List.replicate 8 0 ++ (Pilot.encode (BitVec.ofNat 64 w.size)).bits,[(0,w.base)]⟩

def backing (raw : Value) : Option (Option Window) := do
  guard (raw.bits.length == 16)
  let n := (Pilot.decode {raw with bits := raw.bits.drop 8}).toNat
  if raw.references.isEmpty && n == 0 then return none
  let [(0,base)] := raw.references | none
  guard (base.offset == 0 && 0 < n && n < 2^63)
  return some ⟨base,n,true,some 0⟩

def inspect (p : Site) (slot : Window) (done : Option Window → Code) : Code :=
  .action (.load p slot 0 16 "numeric owner" fun raw =>
    match backing raw with
    | some block => done block
    | none => malformed "invalid numeric owner")

-- Any packed header, including one read from a shallow snapshot,
-- keeps its original address and generation. Check the backing on
-- use, so a stale copy is never interpreted as zero or fresh data.
def fetch (p : Site) (k : Numbers.Kind) : Option Window → Code
  | none => values [.big (zero k)]
  | some data => .action (.load p data 0 data.size k.name fun raw =>
      match Exact.parse 0 k (raw.bits.map Char.ofNat) with
      | some v => values [.big v]
      | none => malformed "invalid exact value")

def load (p : Site) (k : Numbers.Kind) (slot : Window) : Code :=
  inspect p slot (fetch p k)

def component (p : Site) (raw : Value) (field : Calls.Field) (k : Numbers.Kind) : Code :=
  if field.offset + field.ty.width ≤ raw.bits.length && 16 ≤ field.ty.width then
    match backing (bytesAt 8 raw field.offset 16 "numeric owner") with
    | some target => fetch p k target
    | none => malformed "invalid embedded owner"
  else malformed "numeric field layout"

def place (k : Numbers.Kind) (w : Window) : Code :=
  match w.project 0 16 w.mutable with
  | some v => values [.bigSlot k v]
  | none => malformed "numeric field window"

-- A materialized nonzero value has one logical backing. Zero has
-- none. An operation returning a mathematical value alone does not
-- confer the ability to destroy its inputs.
def retain (p : Site) (v : Numbers.Number) (resume : Value → Code) : Code :=
  if v.asRat == 0 then resume vacant else
    let bits := ThorFrontResolve.spelling v.display
    if bits.length < 2^63 then
      .fresh fun n => .action (.allocate p n 0 ⟨v.kind.name,bits,[]⟩ fun w => resume (header w))
    else trap p "numeric storage too large"

-- Pack one independently retained ticket for a direct numeric
-- initializer. A nested record already contains headers and copies
-- them verbatim. Never retain recursively when copying a whole record.
def pack (k : Numbers.Kind) (h : Value) : Calls.Datum :=
  .record ⟨k.name,h.bits ++ List.replicate ((Records.numericShape k).layout.width - 16) 0,
    h.references⟩

def record (p : Site) (shape : Calls.Shape) (fs : List Calls.Field) (args : List Item) : Code :=
  if fs.length != args.length then malformed "record arity" else
  let finish := fun (rev : List Calls.Datum) =>
    match Records.build shape fs rev.reverse with
    | some d => values [.data d]
    | none => malformed "record initializer"
  (fs.zip args).foldr (fun (f,v) next rev =>
    match Records.embedded f.ty,v with
    | none,.data d => Text.prepare p f.ty d fun value => next (value::rev)
    | some k,.big n =>
      if k == n.kind then retain p n (fun h => next (pack k h :: rev))
      else malformed "numeric field kind"
    | _,_ => malformed "record field") finish []

def localValue (p : Site) (v : Numbers.Number) : Code :=
  retain p v fun h => .fresh fun n =>
    .action (.allocate p n 0 h fun slot => values [.bigSlot v.kind slot])

def replace (p : Site) (slot : Window) (v : Numbers.Number) (done : Code) : Code :=
  retain p v fun h => inspect p slot fun old =>
    let write : Code := .action (.store p slot 0 h done)
    match old with
    | none => write
    | some current => .action (.release p current write)

def setFraction (p : Site) (slot : Window) (a b : Int) (recover : Bool) : Code :=
  if b == 0 then
    if recover then values [.bigError true] else trap p "zero denominator"
  else replace p slot (.fraction (Rat.divInt a b)) (if recover then values [.bigError false] else skip)

-- Syntax failure returns zero with false. A syntactically valid zero
-- denominator and exponent overflow are runtime errors. An evaluator
-- limit on expansion is not an input error.
def parse (p : Site) (k : Numbers.Kind) (cs : List Char) : Code := Id.run do
  let failed := values [Item.big (zero k),.data (.flag false)]
  let success := fun x => values [Item.big x,.data (.flag true)]
  if let some n := Exact.whole cs then
    return success (if k == .integer then .whole n else .fraction (Rat.ofInt n))
  if k == .integer then return failed
  let (ns,ds) := Exact.cut (· == '/') cs
  if let some den := ds then
    let some x := Exact.whole ns | return failed
    let some y := Exact.whole den | return failed
    if y == 0 then return trap p "zero denominator"
    return success (.fraction (Rat.divInt x y))
  let some d := Exact.decimal cs | return failed
  if d.scale.natAbs ≥ 2^63 then return trap p "exponent overflow"
  if (d.before ++ d.after ++ d.cycle).all (· == 0) then return success (.fraction 0)
  return success (.fraction d.exact)

def apply (p : Site) : Op → List Item → Code
  | .localValue,[.big n] => localValue p n
  | .destroy,[.bigSlot k slot] => replace p slot (zero k) skip
  | .fromInt,[.nativeWord w i] =>
    if w.fits i then values [.big (.whole i)] else malformed "integer range"
  | .fromInt,[.data (.number i)] => values [.big (.whole i.toInt)]
  | .rational,[.big (.whole i)] => values [.big (.fraction (Rat.ofInt i))]
  | .fraction,[.big (.whole x),.big (.whole y)] =>
    if y == 0 then trap p "zero denominator" else values [.big (.fraction (Rat.divInt x y))]
  | .parsePair,[.data n,.data d] => Text.inspect p n fun x => Text.inspect p d fun y =>
    match Calls.chunk x,Calls.chunk y with
    | some a,some b => parse p .rational ((a.map Char.ofNat) ++ ['/'] ++ b.map Char.ofNat)
    | _,_ => malformed "fraction text inputs"
  | .parse k,[.data t] => Text.inspect p t fun d =>
    match Calls.chunk d with
    | some bs => parse p k (bs.map Char.ofNat)
    | none => malformed "exact parse input"
  | .toText,[.big n] => Text.join p [.data (Calls.textChunk (ThorFrontResolve.spelling n.display))]
  | .isZero,[.big v] => values [.data (.flag (v.asRat == 0))]
  | .equal,[.big a,.big b] => values [.data (.flag (a == b))]
  | .part name,[.big v] =>
    match v.part name with
    | some n => values [.big n]
    | none => malformed "unknown rational component"
  | .unary op,[.big x] =>
    match Numbers.unary op x with
    | some n => values [.big n]
    | none => malformed "unknown numeric unary operation"
  | .binary op,[.big a,.big b] =>
    match Numbers.compare op a b with
    | some yes => values [.data (.flag yes)]
    | none =>
      match Numbers.binary op a b with
      | some n => values [.big n]
      | none => trap p "numeric domain"
  | .setFraction recover,[.bigSlot .rational slot,.big (.whole a),.big (.whole b)] =>
    setFraction p slot a b recover
  | .errorIs b,[.bigError e] => values [.data (.flag (e == b))]
  | _,_ => malformed "exact operand type"

end Production.Standard.General.Resolved.Core.Big
