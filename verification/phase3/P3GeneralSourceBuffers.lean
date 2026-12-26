import P3GeneralSourceViews

/- A successful ordinary allocator uses the same fresh identity and
   ticket as the general sequence rules. Count elements at the source
   and bytes in the heap. Allocation failure packs need another profile. -/
namespace Production.Standard.General.Source.Raw.Slot
open PartC (Site)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

def ints := Ground.dynamic (.native "int")

inductive Buffer where
  | grow (op : Grow.Op)
  | freeText
  | freeDynamic
  | destroyNumber (kind : Numbers.Kind)
  | make (elem count : Ground)
  | copy (elem : Ground)
  | release (elem : Ground)

def Buffer.output : Buffer → Option Ground
  | .grow .make => some ints
  | .grow (.view _) => some (.slice (.native "int"))
  | .grow .capacity | .grow .pop | .grow (.append _) => some (.native "int")
  | .grow _ | .freeText | .freeDynamic | .destroyNumber _ => none
  | .make elem _ => some (.slice elem)
  | .copy _ => some (.native "int")
  | .release _ => none

-- Only operations on a writable name may take the header's place.
-- The operand port holds its location while later arguments run.
def growthPorts (op : Grow.Op) (sites : List Site) : Option (List (Site × Wiring.Pack)) := do
  let slot := [(ints,Wiring.Role.place true true)]
  let int := [(Ground.native "int",Wiring.Role.value)]
  let count := sites.length
  let ins ← match op with
    | .make => do guard (count <= 2); pure (List.replicate count int)
    | .capacity | .view _ => some [[(ints,.value)]]
    | .resize | .reserve => some [slot,int]
    | .clear | .pop => some [slot]
    | .append true => some [slot,[(.slice (.native "int"),.value)]]
    | .append false => do guard (count > 1); pure (slot :: List.replicate (count-1) int)
    | .localHeader _ => none
  guard (count == ins.length)
  return sites.zip ins

def Buffer.ports (b : Buffer) (want : Wiring.Pack) (sites : List Site) :
    Option (List (Site × Wiring.Pack)) := do
  guard (want == b.output.toList.map (fun ty => (ty,.value)))
  let (elem,inputs) ← match b with
    | .grow op => return ← growthPorts op sites
    | .destroyNumber k => do
      let [pos] := sites | none
      return [(pos,[(numericType k,.place true true)])]
    | .freeText => do
      let [pos] := sites | none
      return [(pos,[(.native "string",.value)])]
    | .freeDynamic => pure (Ground.native "int",[ints])
    | .make e t => do
      guard (Scalars.integralType (← Body.reprOf t))
      pure (e,[t])
    | .copy e => pure (e,[Ground.slice e,.slice e])
    | .release e => pure (e,[Ground.slice e])
  let _ ← ofType (.slice elem)
  guard (sites.length == inputs.length)
  return sites.zip (inputs.map fun ty => [(ty,.value)])

-- An immutable owner retains its private cleanup right. Projecting a
-- subrange always removes it, even when the range has the full extent.
def lock (w : Window) : Window := {w with mutable := false}
def disposal (w : Window) : Window :=
  if w.owner.isSome then {w with mutable := true} else w

theorem noTicket (w : Window) : (disposal (lock w)).owner = w.owner := by
  cases e : w.owner <;> simp [disposal,lock,e]

theorem restore {w : Window} (can : Rights.granted w) : disposal (lock w) = w := by
  simp [Rights.granted] at can
  have own : w.owner.isSome := by simp [can.2]
  simp [disposal,lock,own,← can.1.1]

def dispose (p : Site) : Item → Term Item
  | .data (.view w) => operations.prim p .release [.data (.view (disposal w))]
  | .buffer w n => operations.prim p .release [.buffer (disposal w) n]
  | x@(.data (.textOwner _)) | x@(.data (.record _)) => operations.prim p .release [x]
  | _ => Resolved.malformed "release needs a buffer"

def allocate (p : Site) (stride : Nat) (count : Int) : Term Item :=
  if count < 0 then trap p "Invalid slice length for make" else
  if count * stride < 2^63 then
    Resolved.Core.Sequence.freshView p (count.toNat * stride) fun dst => values [.data (.view dst)]
  else .action (.opaque p none (Resolved.malformed "slice byte count exceeds the allocation profile"))

theorem nativeInt (p : Site) (n : Int) :
    allocate p 8 n = Resolved.Core.Sequence.make p n := rfl

def Buffer.run (op : Buffer) (p : Site) (xs : List Item) : Term Item :=
  let bad := Resolved.malformed "buffer operands"
  match op,xs with
  | .grow (.view lock),[.buffer w _] => Grow.run p (.view (lock || !w.mutable)) xs
  | .grow action,_ => Grow.run p action xs
  | .destroyNumber k,[.bigSlot j _] =>
    if j == k then operations.prim p (.exactOp .destroy) xs else bad
  | .freeText,[x] | .freeDynamic,[x] => dispose p x
  | .make e _,[n] => match inlineType e,Scalars.integralValue n with
    | some t,some (_,count) => allocate p t.size count
    | _,_ => bad
  | .release _,[x] => dispose p x
  | .copy e,[dst,src] => match region e dst,region e src with
    | some d,some s => Resolved.Core.Sequence.move p d.stride d.backing s.backing Resolved.Core.Sequence.copied
    | _,_ => bad
  | _,_ => bad

end Production.Standard.General.Source.Raw.Slot
