import P3GeneralTree
import P3GeneralBinary
import P3GeneralDigits
import P3RichExpr

/- Fixed aggregates carry their elements by value. A view carries the
   existing storage identity. A copy of a view, even inside a copied
   aggregate, must never acquire ownership of the underlying storage. -/
namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

-- Keep fixed widths distinct from the platform int through the
-- conversion. In particular u128 must not pass through a 64-bit word.
structure WordType where
  signed : Bool
  width : Nat
  deriving DecidableEq

def WordType.read (s : String) : Option WordType := do
  let w ← [8,16,32,64,128].find? fun n => s == "i" ++ toString n || s == "u" ++ toString n
  return ⟨s.startsWith "i",w⟩

def WordType.fits (w : WordType) (v : Int) : Bool :=
  let bound : Int := 2 ^ (if w.signed then w.width-1 else w.width)
  [8,16,32,64,128].contains w.width &&
    (if w.signed then -bound ≤ v else 0 ≤ v) && v < bound

-- A package type declaration generates a new identity. The surface
-- package is one namespace, independent of source-file order. SDK
-- types use a disjoint key and never acquire the local import alias.
inductive Identity where
  | localName (key : String)
  | enumeration (key : String) (members : List (String × Int))
  | duration
  deriving DecidableEq

inductive ScalarRep where
  | integer
  | word (width : WordType)
  | binary (width : Floating.Width)
  | flag
  deriving DecidableEq

inductive Abi where
  | named (key : Identity) (storage : ScalarRep)
  | nativeWord (w : WordType)
  | big (kind : Numbers.Kind)
  | bigError
  | base (ty : Calls.Ty)
  | floating (fmt : Floating.Width)
  -- A fresh slice literal with no addressable backing exposed in this
  -- fragment. Its copied element list retains embedded text headers.
  -- Keep it distinct from fixed arrays, including at length zero.
  | literalSpan (element : Abi)
  -- Internal only. One already-read batch for this destination.
  | contribution (dest : Calls.Gather.Shape)
  | protectedSlice
  -- Each level stores slice headers. Level zero contains []int,
  -- level one contains [][]int, and so on. Protection is transitive.
  | rows (level : Nat) (locked : Bool)
  | dynamicInts (locked : Bool)
  -- A typed borrow can identify a place without owning its allocation.
  | pointer (element : Calls.Ty)
  -- Offsets of embedded references whose targets cannot be written.
  -- The surrounding inline bytes remain copyable and replaceable.
  | guarded (shape : Calls.Shape) (locks : List Nat)
  -- Odin ABI representation of a read-only fixed int parameter.
  | indirectInts (extent : Nat)
  | fixed (extent : Nat) (element : Abi)
  deriving DecidableEq

def ScalarRep.abi : ScalarRep → Abi
  | .integer => .base .int
  | .word w => .nativeWord w
  | .binary w => .floating w
  | .flag => .base .bool

def Abi.reprOf : Abi → Option ScalarRep
  | .named _ r => some r
  | .base .int => some .integer
  | .nativeWord w => some (.word w)
  | .floating w => some (.binary w)
  | .base .bool => some .flag
  | _ => none

def Abi.storage : Abi → Abi
  | .named _ r => r.abi
  | t => t

-- An enum retains the ordered declarations even when two names use
-- the same code. Integer slots do not retain this information.
def Abi.members : Abi → Option (List (String × Int))
  | .named (.enumeration _ fields) _ => some fields
  | _ => none

def Abi.duration := Abi.named .duration (.word ⟨true,64⟩)

inductive Item where
  | scalarSlot (rep : ScalarRep) (slot : Window)
  | nativeWord (w : WordType) (value : Int)
  -- A scalar expression has a mathematical value. A direct owner is a
  -- distinct mutable header with its own generation of persistent digits.
  | big (n : Numbers.Number)
  | bigSlot (kind : Numbers.Kind) (header : Window)
  -- Dynamic array value copies its header. The slot for that header is
  -- distinct from the backing window and its allocation generation.
  | buffer (storage : Window) (count : Nat)
  | bufferSlot (header : Window)
  | rows (level : Nat) (storage : Window)
  | rowSlot (level : Nat) (header : Window)
  | pointer (element : Calls.Ty) (borrow : Window)
  | bigError (divisionByZero : Bool)
  | data (d : Calls.Datum)
  | floating (v : Floating.Value)
  | callback (target : Option Callee)
  | cell (ty : Calls.Ty) (w : Window)
  | callbackSlot (targets : List Callee) (w : Window)
  | array (items : List Item)
  | contribution (dest : Calls.Gather.Shape) (items : List Item)
  | backing (w : Window)
  | table (kind : Calls.Gather.Header) (w : Window)
  | discard

abbrev Code := Term Item

namespace Fixed
def printable : Abi → Bool
  | .named (.localName _) _ => true
  | .base .int | .base .bool | .base (.info .text) | .floating _ | .nativeWord _ => true
  | .fixed _ ty => printable ty
  | _ => false

def zero : Abi → Option Item
  | .named _ .integer => some (.data (.number 0))
  | .named _ .flag => some (.data (.flag false))
  | .named _ (.word w) => if w.fits 0 then some (.nativeWord w 0) else none
  | .named _ (.binary w) => (Floating.make 0 false w).map Item.floating
  | .nativeWord w => if w.fits 0 then some (.nativeWord w 0) else none
  | .big .integer => some (.big (.whole 0))
  | .big .rational => some (.big (.fraction 0))
  | .base .slice => some (.data (.view ⟨⟨0,0,0⟩,0,true,none⟩))
  | .base .int => some (.data (.number 0))
  | .base (.callback _) => some (.callback none)
  | .base .bool => some (.data (.flag false))
  | .base (.info .text) => some (.data (Calls.textChunk []))
  | .base (.record shape) => (Calls.buildRecord shape [] []).map Item.data
  | .floating fmt => (Floating.make 0 false fmt).map Item.floating
  | .fixed n elem => (zero elem).map fun v => .array (List.replicate n v)
  | _ => none

def element (items : List Item) (native : Bool) (offset : Int) : Option Item := do
  let i := if native then offset else Calls.position items.length offset
  guard (i ≥ 0)
  items[i.toNat]?

-- No equality on addresses or memory lookup is used for the fixed
-- value. The copy has its own selection even after a later slot write.
theorem hit {xs : List Item} {i : Int} {x} :
    element xs false i = some x ↔
      0 ≤ Calls.position xs.length i ∧ xs[(Calls.position xs.length i).toNat]? = some x := by
  simp [element,guard,failure]
  split <;> simp_all <;> omega

theorem beforeWrite (xs : List Item) (n : Nat) (old new : Item)
    (atSlot : xs[n]? = some old) :
    element xs false n = some old ∧ element (xs.set n new) false n = some new := by
  have bounds : n < xs.length := by
    apply Classical.byContradiction
    intro fail
    have h : xs.length ≤ n := by omega
    rw [List.getElem?_eq_none h] at atSlot
    contradiction
  have pos : (0 : Int) ≤ ↑n := by omega
  simp [hit,Calls.position,bounds,Int.not_lt.mpr pos,pos]
  simpa [bounds] using atSlot

mutual
def render : Item → Option String
  | .nativeWord _ v => some (toString v)
  | .data (.number v) => some (toString v.toInt)
  | .data (.flag b) => some (if b then "true" else "false")
  | .data (.record raw) => do
    guard (raw.ty == "string" && raw.references.isEmpty)
    let chars ← (← ThorFrontLex.decode raw.bits).toList.mapM Interpolation.quoteChar
    return String.ofList (['"'] ++ chars.flatten ++ ['"'])
  | .floating x => some x.text
  | .array xs => (texts xs).map fun ss => "[" ++ String.intercalate ", " ss ++ "]"
  | _ => none
def texts : List Item → Option (List String)
  | [] => some []
  | x::xs => do return (← render x) :: (← texts xs)
end

def printValue (p : Site) (x : Item) : Code :=
  match render x with
  | some s => .action (.advance p (Effect.io "stdout" (ThorFrontResolve.spelling (s ++ "\n"))) skip)
  | none => malformed "display type"

-- Storage specialization of the native int array. A fresh local has
-- separate bytes. A whole-array assignment replaces those bytes in
-- place, without retargeting any slice that points into the array.
def word : Item → Option (BitVec 64)
  | .data (.number v) => some v
  | _ => none

def pack (items : List Item) : Option Value := do
  let xs ← items.mapM word
  return ⟨"int-array",xs.flatMap (fun x => (Pilot.encode x).bits),[]⟩

def unpack (bytes : ThorInput.Bytes) : List Item :=
  (List.range (bytes.length / 8)).map fun i =>
    .data (.number (Pilot.decode ⟨"int",((bytes.drop (8*i)).take 8),[]⟩))

def create (p : Site) (items : List Item) : Code :=
  match pack items with
  | some raw => .fresh fun slot => .action (.allocate p slot 0 raw (fun w => values [.backing w]))
  | none => malformed "array storage type"

def snapshot (p : Site) (w : Window) (next : Item → Code) : Code :=
  if w.size == 0 then next (.array []) else
  .action (.load p w 0 w.size "int-array" (fun raw => next (.array (unpack raw.bits))))

def overwrite (p : Site) (w : Window) (xs : List Item) : Code :=
  match pack xs with
  | some raw =>
    if raw.bits.length == w.size then .action (.store p w 0 raw skip)
    else malformed "array storage size"
  | none => malformed "array element type"

def borrow (w : Window) : Window := {w with owner := none}

def protect (w : Window) : Window := {borrow w with mutable := false}

theorem protection (w : Window) :
    (protect w).base = w.base ∧ (protect w).size = w.size ∧
    (protect w).mutable = false ∧ (protect w).owner = none ∧
    protect (protect w) = protect w := by
  simp [protect,borrow]

theorem borrowed (w : Window) :
    (borrow w).base = w.base ∧ (borrow w).size = w.size ∧
    (borrow w).mutable = w.mutable ∧ (borrow w).owner = none := by
  simp [borrow]

theorem replacement {xs : List Item} {v : Value} (p : Site) (w : Window)
    (good : pack xs = some v) (width : v.bits.length = w.size) :
    overwrite p w xs = .action (.store p w 0 v skip) := by simp [overwrite,good,width]
end Fixed
end Production.Standard.General.Resolved.Core
