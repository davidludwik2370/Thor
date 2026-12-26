import P3GeneralGrow
import P3GeneralHeaderRights

/- A slice of slices has its own backing. Each element stores exactly a
   two-word header. Reading that header does not read, clone or reserve
   the pointed-to row. References survive a byte copy with their original
   generation. Row assignment never destroys the old pointee. -/
namespace Production.Standard.General.Resolved.Core.Nested
open PartC Control
set_option autoImplicit false

-- Level zero holds []int. Adding a dimension changes the length units
-- of its elements from words to headers, never the slot size.
def element : Nat → Bool → Abi
  | 0,false => .base .slice
  | 0,true => .protectedSlice
  | n+1,locked => .rows n locked

def stride (level : Nat) := if level == 0 then 8 else 16

def item : Nat → Window → Item
  | 0,w => .data (.view w)
  | n+1,w => .rows n w

def part : Nat → Item → Option Window
  | 0,.data (.view w) => some w
  | n+1,.rows m w => if m == n then some w else none
  | _,_ => none

-- Reuse the checked signed bounds rule on a word view of the same
-- number of elements. Only the final projection touches the true
-- backing. Its offset is relative to the captured base, also for cuts.
def select (native : Bool) (w : Window) (form : Calls.Subscript) (indices : List Int) :
    Option Window := do
  guard (w.size % 16 == 0)
  let shape : Window := ⟨⟨0,0,0⟩,w.size/16*8,true,none⟩
  let extent ← Calls.checkedWindow native shape form indices
  w.project (extent.base.offset*2) (extent.size*2) w.mutable

-- A nil slice has no relocation. A length-zero projection of real
-- storage still has its own relocation and no cleanup ticket.
def encode (level : Nat) (w : Window) : Option Value := do
  let step := stride level
  guard (w.size % step == 0 && w.size < 2^63)
  let n := w.size / step
  let refs := if w == Grow.nil then [] else [(0,w.base)]
  return Rights.mark w ⟨"slice-header",List.replicate 8 0 ++ Grow.word n,refs⟩

def decode (level : Nat) (mutable : Bool) (raw : Value) : Option Window := do
  guard (raw.bits.length == 16 && raw.bits.all (· < 256) &&
    (Rights.strip raw).bits.take 8 == List.replicate 8 0)
  let n := Grow.extent raw 8
  let size := n * stride level
  guard (size < 2^63)
  let w ← match raw.references with
    | [] => do
      guard (size == 0 && !Rights.marked raw)
      pure Grow.nil
    | [(0,base)] => do
      guard (!Rights.marked raw || base.offset == 0)
      pure (Rights.permission raw ⟨base,size,true,none⟩)
    | _ => none
  return if mutable then w else Fixed.protect w

def load (p : Site) (level : Nat) (slot : Window) : Code :=
  .action (.load p slot 0 16 "slice-header" fun raw =>
    match decode level slot.mutable raw with
    | some w => values [item level w]
    | none => malformed "row header")

def store (p : Site) (level : Nat) (slot : Window) (v : Item) : Code :=
  match (part level v).bind (encode level) with
  | some raw => .action (.store p slot 0 raw skip)
  | none => malformed "row element type"

def index (p : Site) (native : Bool) (form : Calls.Subscript) (level : Nat)
    (w : Window) (indices : List Int) : Code :=
  match select native w form indices with
  | none => trap p "bounds"
  | some slot => match form with
    | .item => if w.mutable then values [.rowSlot level slot] else load p level slot
    | .range .. => values [.rows level slot]

def make (p : Site) (level : Nat) (n : Int) : Code :=
  if n < 0 then trap p "Invalid slice length for make" else
  if n*16 < 2^63 then
    Sequence.freshView p (n.toNat * 16) fun w => values [.rows level w]
  else .action (.opaque p none (malformed "row byte count exceeds the allocation profile"))

def pack (level : Nat) (xs : List Item) : Option Value := do
  let images ← xs.mapM fun x => do encode level (← part level x)
  let refs := images.zipIdx.flatMap fun (v,i) =>
    v.references.map fun (offset,base) => (16*i+offset,base)
  return ⟨"slice-headers",images.flatMap (·.bits),refs⟩

def literal (p : Site) (level : Nat) (xs : List Item) : Code :=
  if xs.isEmpty then values [.rows level Grow.nil] else
  match pack level xs with
  | some raw => .fresh fun slot =>
    .action (.allocate p slot 0 raw (fun w => values [.rows level w]))
  | none => malformed "row literal"

end Production.Standard.General.Resolved.Core.Nested
