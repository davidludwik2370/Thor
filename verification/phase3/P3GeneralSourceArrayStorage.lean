import P3GeneralSourceDirect
import P3GeneralParameterUse
import P3GeneralSourceLayout

/- A fixed array is a value when copied and a region of the same storage
   as its elements when addressed. A projection never owns that region.
   Use the scalar codecs at the leaves, including for nested arrays. -/
namespace Production.Standard.General.Source.Raw.Slot
open PartC (Site Value Callee)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

inductive Shape where
  | leaf (rep : ScalarRep)
  | numeric (kind : Numbers.Kind)
  | row (s : Calls.Shape)
  | fixed (count : Nat) (element : Shape)
  | callback (ty : Calls.Arrow) (targets : List Callee)
  | header
  | text
  | growing

def inlineType : Ground → Option Shape
  | .fixed n t => (inlineType t).map (Shape.fixed n)
  | t => (Body.reprOf t).map Shape.leaf

def Shape.abi : Shape → Abi
  | .callback a _ => .base (.callback a)
  | .numeric k => .big k
  | .growing => .dynamicInts false
  | .text => .base (.info .text)
  | .header => .base .slice
  | .row s => .base (.record s)
  | .leaf r => r.abi
  | .fixed n e => .fixed n e.abi

def Shape.size : Shape → Nat
  | .callback .. => 8
  | .growing => 40
  | .header | .text | .numeric _ => 16
  | .row s => s.layout.width
  | .leaf r => Scalars.bytes r
  | .fixed n e => n * e.size

def ofType : Ground → Option Shape
  | .native "string" => some .text
  | .pointer false _ => some (.row Types.pointerWord)
  | .dynamic (.native "int") => some .growing
  | .slice elem => do
    guard ((← inlineType elem).size > 0)
    return .header
  | t => (numberKind t).map Shape.numeric <|> inlineType t

def resolved (lookup : Types.Lookup) (ty : Ground) : Option Shape := do
  if let some s := ofType ty then return s
  return .row (← (← Types.rowOf lookup ty).2.layout)

-- The declaration table gives the private encoding of a stored callback.
-- The value written to the slot, never the position of a matching
-- declaration in the table, determines which body will run.
def candidates (s : Universe) (a : Catalog.Answers) (ty : Ground) :=
  ((declarations s).filterMap (Types.signature s a)).filter fun h => shaped h.signature ty

theorem compatible {s a ty h} (mem : h ∈ candidates s a ty) :
    (∃ p ∈ declarations s, Types.signature s a p = some h) ∧ shaped h.signature ty := by
  simpa only [candidates,List.mem_filter,List.mem_filterMap] using mem

def port : Ground → Option Calls.Port
  | .native "int" => some .int
  | .native "bool" => some .bool
  | .native "string" => some (.info .text)
  | .slice (.native "int") => some .slice
  | _ => none

def arrow (ty : Ground) : Option Calls.Arrow := do
  let .callable q "odin" ps rs := ty | none
  guard (rs.length ≤ 1)
  let ins ← ps.mapM fun p => do
    guard (p.supplied = none ∧ p.variadic = false)
    guard (p.permission == .inferred || p.type == .slice (.native "int"))
    port p.type
  return ⟨q,ins,(← rs.mapM port).head?⟩

def localShape (s : Universe) (a : Catalog.Answers) (lookup : Types.Lookup)
    (ty : Ground) : Option Shape := do
  if let .callable .. := ty then
    return .callback (← arrow ty) ((candidates s a ty).map (·.key))
  resolved lookup ty

def Shape.zero : Shape → Option Item
  | .callback .. => some (.callback none)
  | .numeric k => some (.big (Big.zero k))
  | .text => some (.data (Calls.textChunk []))
  | .growing => some (.buffer Grow.nil 0)
  | t => Fixed.zero t.abi

def Shape.atWindow (w : Window) : Shape → Item
  | .callback _ ts => .callbackSlot ts w
  | .numeric k => .bigSlot k w
  | .growing => .bufferSlot w
  | .text => .cell (.info .text) w
  | .header => .cell .slice w
  | .row s => .cell (.record s) w
  | .leaf r => .scalarSlot r w
  | .fixed .. => .backing w

def Shape.child (e : Shape) (w : Window) (i : Nat) (write : Bool) : Option Window :=
  w.project (i*e.size) e.size write

theorem projection {e : Shape} {w v i write} (ok : e.child w i write = some v) :
    v.base.offset = w.base.offset + i*e.size ∧ v.size = e.size ∧
    v.owner = none ∧ (v.mutable → w.mutable) := by
  unfold Shape.child Window.project at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,rfl,h.2⟩
  · contradiction

def image : Item → Option ThorInput.Bytes
  | .array xs => (xs.mapM image).map List.flatten
  | v => do
    let rep ← match v with
      | .data (.number _) => some ScalarRep.integer
      | .nativeWord w _ => some (.word w)
      | .data (.flag _) => some .flag
      | .floating f => some (.binary f.width)
      | _ => none
    return (← Scalars.image rep v).bits

def Shape.decode : Shape → ThorInput.Bytes → Option Item
  | .callback ..,_ | .numeric _,_ | .growing,_ | .header,_ | .text,_ | .row _,_ => none
  | .leaf r,bs => Scalars.recover r ⟨Scalars.tag r,bs,[]⟩
  | .fixed n elem,bs => do
    guard (bs.length == n*elem.size)
    return .array (← (List.range n).mapM fun i =>
      elem.decode ((bs.drop (i*elem.size)).take elem.size))

-- Internal header slots store a byte extent, independently of the
-- element width. The logical pointer is a relocation, never an integer.
-- Two logical bits keep the existing release ticket separate from
-- element permission. Only direct headers can carry a ticket.
def headerImage (w : Window) : Option Value := do
  guard (w.size < 2^64 ∧ (w.owner = none ∨ Rights.granted w))
  let extent := Pilot.encode (BitVec.ofNat 64 w.size)
  return Rights.mark w ⟨"view",0 :: w.mutable.toNat :: List.replicate 6 0 ++ extent.bits,[(0,w.base)]⟩

def headerWindow (v : Value) : Option Window := do
  let [(0,r)] := v.references | none
  let n := (Pilot.decode {v with bits := v.bits.drop 8}).toNat
  let w := Rights.permission v ⟨r,n,v.bits[1]? == some 1,none⟩
  guard (headerImage w = some v)
  return w

theorem canonical {v w} (ok : headerWindow v = some w) :
    w.owner = (if Rights.marked v then some 0 else none) ∧ headerImage w = some v := by
  unfold headerWindow at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    rw [← ok.2]
    refine ⟨?_,ok.1⟩
    unfold Rights.permission
    split <;> rfl
  · contradiction

def Shape.create (p : Site) (v : Item) : Shape → Term Item
  | .numeric k =>
    match v with
    | .big n => if k == n.kind then operations.prim p (.exactOp .localValue) [v]
      else Resolved.malformed "numeric binding type"
    | _ => Resolved.malformed "numeric initializer"
  | .growing => Grow.run p (.localHeader false) [v]
  | .callback a ts => operations.prim p (.localCallback a ts) [v]
  | .text => operations.prim p (.localCell (.info .text)) [v]
  | .header =>
    match v with
    | .data (.view w) => match headerImage w with
      | some raw => .fresh fun i =>
        .action (.allocate p i 0 raw (fun slot => values [.cell .slice slot]))
      | none => Resolved.malformed "slice header"
    | _ => Resolved.malformed "slice value"
  | .row s => operations.prim p (.localCell (.record s)) [v]
  | .leaf r => operations.prim p (.scalarCell r.abi) [v]
  | shape@(.fixed ..) =>
    match image v with
    | some bs => if bs.length = shape.size then
        .fresh fun i => .action (.allocate p i 0 ⟨"array",bs,[]⟩ (fun w => values [.backing w]))
      else Resolved.malformed "array initializer extent"
    | none => Resolved.malformed "array initializer"

theorem privateNumber (p : Site) (x : Numbers.Number) :
    Shape.create p (.big x) (.numeric x.kind) = Big.localValue p x := by
  simp only [Shape.create,beq_self_eq_true,ite_true]
  rfl

def write (p : Site) (dst src : Item) : Term Item :=
  match dst,src with
  | .cell .slice slot,.data (.view w) => match headerImage w with
    | some raw => .action (.store p slot 0 raw skip)
    | none => Resolved.malformed "slice assignment"
  | .backing w,.array _ =>
    match image src with
    | some bs => if bs.length = w.size then
        .action (.store p w 0 ⟨"array",bs,[]⟩ skip)
      else Resolved.malformed "array replacement extent"
    | none => Resolved.malformed "array replacement value"
  | _,_ => operations.write p dst src

def snapshot (p : Site) (s : Shape) (w : Window) : Term Item :=
  let unpack := fun bs => match s.decode bs with
    | some a => values [a]
    | none => Resolved.malformed "array bytes"
  if w.size == 0 then unpack [] else
    .action (.load p w 0 w.size "array" (fun b => unpack b.bits))

def read (p : Site) (t : Ground) (x : Item) : Term Item :=
  match x with
  | .cell .slice slot =>
    .action (.load p slot 0 slot.size "view" fun raw =>
      match headerWindow raw with
      | some w => values [.data (.view w)]
      | none => Resolved.malformed "slice header read")
  | .backing w => match ofType t with
    | some s => snapshot p s w
    | none => Resolved.malformed "array type"
  | .callbackSlot .. | .bigSlot .. | .cell .. | .bufferSlot _ | .scalarSlot .. => operations.prim p .load [x]
  | _ => values [x]

theorem replace {v bs w} (h : image (.array v) = some bs)
    (eq : bs.length = w.size) (p : Site) :
    write p (.backing w) (.array v) =
      .action (.store p w 0 ⟨"array",bs,[]⟩ skip) := by simp [write,h,eq]

-- Resolve explicit local types in the declaration's own scope, before
-- adding its names. Array dimensions can refer to local constants.
def localType (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (readAt : Site → Option Constant) (lookup : Types.Lookup) (t : ThorFrontParse.Tree) : Option Ground := do
  (← Types.readScoped s a u bs lookup readAt t).ground

end Production.Standard.General.Source.Raw.Slot
