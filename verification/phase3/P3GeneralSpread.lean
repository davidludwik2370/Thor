import P3GeneralGrow
import P3GatherRuntime

/- Spread consumes one operand at each selected iteration. Load its
   entire contribution now. Keeping the header until the collection
   finishes would observe later writes and releases. A rejected row
   has no evaluated producer or element read. -/
namespace Production.Standard.General.Resolved.Core.Spread
open PartC Control
open Calls.Gather (Shape spreadable)
set_option autoImplicit false

def source : Abi → Option Shape
  | .base .slice | .protectedSlice | .fixed _ (.base .int) => some none
  | .dynamicInts _ => some (some .growing)
  | .base (.table kind) => some (some kind)
  | _ => none

def result (dest : Shape) (ty : Abi) : Option Abi := do
  guard (spreadable dest (← source ty))
  return .contribution dest

def entry (dest : Shape) (kv : BitVec 64 × BitVec 64) : Item :=
  if dest == some .pairs then .array [.data (.number kv.1),.data (.number kv.2)]
  else .data (.number kv.1)

def materialize (p : Site) (dest src : Shape) (w : Window) : Code :=
  if spreadable dest src then
    match Calls.Gather.readAll p src w (fun entries =>
        values [.contribution dest (entries.map (entry dest))]) with
    | some action => .action action
    | none => malformed "spread extent"
  else malformed "spread source"

def run (p : Site) (dest : Shape) : List Item → Code
  | [] => values [.contribution dest []]
  | [.data (.view w)] => materialize p dest none w
  | [.table kind w] => materialize p dest (some kind) w
  | [.buffer w n] =>
    match Grow.visible w n true with
    | some visible => materialize p dest (some .growing) visible
    | none => malformed "dynamic spread extent"
  | [.array xs] =>
    if spreadable dest none && xs.all (fun x => (Fixed.word x).isSome) then
      values [.contribution dest xs]
    else malformed "fixed spread"
  | _ => malformed "spread operand"

def part (dest : Shape) : Item → Option (List Item)
  | .contribution d xs => if d == dest then some xs else none
  | _ => none

-- The ordinary key/value constructor is an array of two words.
-- It must still produce one entry, even when there are just two keys.
def combine (dest : Shape) (items : List Item) : Option (List Item) :=
  match items with
  | .contribution .. :: _ => List.flatten <$> items.mapM (part dest)
  | _ => some items

end Production.Standard.General.Resolved.Core.Spread
