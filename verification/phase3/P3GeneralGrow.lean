import P3GeneralSequence

/- The checked, successful default allocator profile for dynamic integer
   arrays. Length is a property of each header. Capacity belongs to the
   allocation it designates. A header copy does not copy the backing or
   introduce another release ticket. No access to a raw address is used. -/
namespace Production.Standard.General.Resolved.Core.Grow
open PartC Control
set_option autoImplicit false

inductive Op where
  | make
  | localHeader (lock : Bool)
  | view (lock : Bool)
  | capacity
  | append (spread : Bool)
  | clear
  | resize
  | reserve
  | pop

def nil : Window := ⟨⟨0,0,0⟩,0,true,none⟩

def word (n : Nat) := (Pilot.encode (BitVec.ofNat 64 n)).bits

-- Abstract 64-bit layout. The default allocator is fixed. The backing
-- identity travels in references and only the two extent words are read.
def header (w : Window) (n : Nat) : Value :=
  ⟨"dynamic-int",List.replicate 8 0 ++ word n ++ word (w.size/8) ++ List.replicate 16 0,
    if w.size = 0 then [] else [(0,w.base)]⟩

def extent (raw : Value) (atByte : Nat) :=
  (Pilot.decode {raw with bits := (raw.bits.drop atByte).take 8}).toNat

def readHeader (raw : Value) : Option (Window × Nat) := do
  let n := extent raw 8
  let cap := extent raw 16
  guard (raw.bits.length == 40 && n ≤ cap && cap*8 < 2^63)
  if cap == 0 then
    guard raw.references.isEmpty
    return (nil,n)
  let [(0,r)] := raw.references | none
  guard (r.offset == 0)
  return (⟨r,cap*8,true,some 0⟩,n)

-- Only storage in this allocator profile (ordinary ticket 0) can be
-- represented by a header. Slices cannot be promoted into owners.
def valid (w : Window) (n : Nat) :=
  n*8 ≤ w.size ∧ w.size < 2^63 ∧ w.size % 8 = 0 ∧
    (if w.size = 0 then w = nil else w.base.offset = 0 ∧ w.mutable ∧ w.owner = some 0)

instance (w : Window) (n : Nat) : Decidable (valid w n) := by
  unfold valid
  infer_instance

def save (p : Site) (slot w : Window) (n : Nat) (tail : Code) : Code :=
  if valid w n then .action (.store p slot 0 (header w n) tail)
  else malformed "invalid dynamic header"

def openSlot (p : Site) (slot : Window) (use : Window → Nat → Code) : Code :=
  .action (.load p slot 0 40 "dynamic-int" fun raw =>
    match readHeader raw with
    | some (w,n) => use w n
    | none => malformed "dynamic header layout")

def load (p : Site) (slot : Window) : Code :=
  openSlot p slot fun w n => values [.buffer w n]

def visible (w : Window) (n : Nat) (lock : Bool) :=
  w.project 0 (n*8) (!lock)

def outside (p : Site) : Code :=
  .action (.opaque p none (malformed "outside successful dynamic allocation profile"))

def create (p : Site) (count capacity : Int) : Code :=
  if count < 0 ∨ capacity < count then trap p "Invalid dynamic array parameters for make"
  else if capacity*8 < 2^63 then
    Sequence.freshView p (capacity.toNat*8) fun w => values [.buffer w count.toNat]
  else outside p

-- Preserve every byte of the old capacity, including elements outside
-- the current length. A genuine resize of the allocation retires the
-- old generation even if an allocator reuses its physical address.
def room (p : Site) (w : Window) (capacity : Nat) (use : Window → Code) : Code :=
  let bytes := capacity*8
  if bytes ≤ w.size then use w
  else if 2^63 ≤ bytes then outside p
  else if w.size == 0 then Sequence.freshView p bytes use
  else .action (.load p w 0 w.size "int-array" fun old =>
    .fresh fun k => .action (.relocate p w k 0
      {old with bits := old.bits ++ List.replicate (bytes-w.size) 0} use))

def zero (p : Site) (w : Window) (offset count : Nat) (next : Code) : Code :=
  if count = 0 then next else
    .action (.store p w (offset*8) ⟨"int-array",List.replicate (count*8) 0,[]⟩ next)

-- Resize zeroes newly visible reused bytes *before* asking for room.
-- Shrinking changes length only. Reserve never changes length.
def resize (p : Site) (slot w : Window) (n count : Nat) : Code :=
  zero p w n (min count (w.size/8)-n) (room p w count fun v => save p slot v count skip)

-- Scalar and variadic append have different growth policies in the
-- inherited runtime. A spread of length one still uses the latter.
def target (capacity n added : Nat) (single : Bool) :=
  if n + added ≤ capacity then capacity
  else if single then max (2*capacity) 8 else 2*capacity + max 8 added

def number (n : Nat) : Code := values [.data (.number (BitVec.ofNat 64 n))]

def append (p : Site) (slot w : Window) (n added : Nat) (single : Bool)
    (capture : (Value → Code) → Code) : Code :=
  if added == 0 then number 0 else
    room p w (target (w.size/8) n added single) fun v =>
      capture fun raw =>
        .action (.store p v (n*8) raw (save p slot v (n+added) (number added)))

def pop (p : Site) (slot w : Window) (n : Nat) : Code :=
  if n == 0 then trap p "pop of empty dynamic array" else
    .action (.load p w ((n-1)*8) 8 "int" fun raw =>
      save p slot w (n-1) (values [.data (.number (Pilot.decode raw))]))

def run (p : Site) : Op → List Item → Code
  | .make,[] => create p 0 0
  | .make,[.data (.number n)] => create p n.toInt n.toInt
  | .make,[.data (.number n),.data (.number cap)] => create p n.toInt cap.toInt
  | .localHeader _,[.buffer w n] =>
    if valid w n then
      .fresh fun k => .action (.allocate p k 0 (header w n) fun slot => values [.bufferSlot slot])
    else malformed "copy of invalid dynamic header"
  | .view lock,[.buffer w n] =>
    match visible w n lock with
    | some part => values [.data (.view part)]
    | none => malformed "dynamic view"
  | .capacity,[.buffer w _] => number (w.size/8)
  | .reserve,[.bufferSlot slot,.data (.number count)] =>
    openSlot p slot fun w n => room p w count.toInt.toNat fun v => save p slot v n skip
  | .resize,[.bufferSlot slot,.data (.number count)] =>
    openSlot p slot fun w n => resize p slot w n count.toInt.toNat
  | .clear,[.bufferSlot slot] => openSlot p slot fun w _ => save p slot w 0 skip
  | .pop,[.bufferSlot slot] => openSlot p slot (pop p slot)
  | .append false,.bufferSlot slot::xs =>
    match Fixed.pack xs with
    | some raw => openSlot p slot fun w n =>
      append p slot w n xs.length (xs.length == 1) fun k => k raw
    | none => malformed "dynamic element type"
  | .append true,[.bufferSlot slot,.data (.view src)] =>
    -- Evaluate the spread header before entering append. Copy from the
    -- original backing after reserving room, including for self-spread.
    openSlot p slot fun w n => append p slot w n (src.size/8) false fun k =>
      .action (.load p src 0 src.size "int-array" k)
  | _,_ => malformed "dynamic operands"

end Production.Standard.General.Resolved.Core.Grow
