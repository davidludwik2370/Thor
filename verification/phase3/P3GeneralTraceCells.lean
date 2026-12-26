import P3GeneralObserveCall
import P3GeneralCore

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

abbrev Code := Term Datum

-- This allocation is an ordinary step on the command heap. The
-- operand is created in the allocator continuation, without reading
-- an ownership table at some later use.
def newCell (t : Representation Ground) (site : Site) (raw : Value)
    (use : Held t → Datum) : Code :=
  .fresh fun n => .action (.allocate site n 0 raw fun w =>
    if size : w.size = t.width then
      values [use ⟨⟨slot (site,[]) false n,[],⟨w,size⟩,fun _ => none⟩,0,[]⟩]
    else malformed "allocation layout")

def create (site : Site) (count : Int) : Code :=
  if count < 0 then trap site "Invalid slice length for make"
  else if count = 0 ∨ 2^63 ≤ count * 8 then malformed "outside backed slice domain"
  else newCell (extent wordInt count.toNat) site
    ⟨"int-array",List.replicate (count.toNat * 8) 0,[]⟩ (.slice wordInt count.toNat)

def bits (n : Int) : Bits wordInt :=
  ⟨Pilot.encode (BitVec.ofInt 64 n),rfl,by simp [Pilot.encode,wordInt]⟩

def booleanBits (v : Bool) : Bits boolean :=
  ⟨⟨"bool",[if v then 1 else 0],[]⟩,rfl,rfl⟩

def write (p : Site) : Datum → Datum → Code
  | .item x,.int n => emit (put x p ⟨bits n,fun _ => none⟩ skip)
  | .truth x,.flag b => emit (put x p ⟨booleanBits b,fun _ => none⟩ skip)
  | _,_ => malformed "assignment type"

def load (p : Site) : Datum → Code
  | .item x => emit (fetch x p fun raw => values [.int (Pilot.decode raw).toInt])
  | .truth x => emit (fetch x p fun raw =>
    match raw.bits with
    | [0] => values [.flag false]
    | [1] => values [.flag true]
    | _ => malformed "boolean representation")
  | _ => malformed "load type"

def index : Datum → Option Int
  | .int i => some i
  | _ => none

-- Use the existing Thor or migrated bounds policy for both item
-- selection and views. Projection drops ownership. The selected
-- address is already absolute and includes the parent view offset.
def select (site : Site) (native : Bool) (kind : Standard.Calls.Subscript)
    {t : Representation Ground} (x : Held t) (args : List Int) : Code :=
  let old := route x
  match Standard.Calls.checkedWindow native old.allocation kind args with
  | none => trap site "bounds"
  | some w =>
    let i := (w.base.offset - old.allocation.base.offset)/8
    let child := fun (ty : Representation Ground) (size : w.size = ty.width) =>
      Held.mk (t := ty) ⟨old.localSlot,old.path ++ [.item i],⟨w,size⟩,x.place.authority⟩
        x.ticket x.through
    match kind with
    | .item =>
      if h : w.size = wordInt.width then values [.item (child wordInt h)]
      else malformed "element layout"
    | .range .. =>
      let n := w.size/8
      if h : w.size = (extent wordInt n).width then
        values [.slice wordInt n (child (extent wordInt n) h)]
      else malformed "view layout"

theorem typedWrite (p : Project Datum) (site : Site) (x : Held wordInt) n h fs k :
    entry p h (write site (.item x) (.int n)) fs k =
      some ⟨some site,h,some (.write (route x).allocation 0 8),
        (writeWindow p.pointerBytes h (route x).allocation 0 (bits n).raw).getD h,[route x]⟩ := rfl

theorem typedLoad (p : Project Datum) (site : Site) (x : Held wordInt) h fs k :
    entry p h (load site (.item x)) fs k =
      some ⟨some site,h,some (.read (route x).allocation 0 8),h,[route x]⟩ := rfl

end Production.Standard.General.History.SourcePlace.Calls.Replay
