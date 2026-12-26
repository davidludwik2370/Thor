import P3Gather

/- Logical storage on the successful default allocator path. A table
   has no source-observable enumeration order here. Encode its distinct
   keys next to their payloads, but expose only search and cardinality.
   No interpreter branch is allowed to read bytes through an expired
   header without first issuing a heap access to the common machine. -/
namespace Production.Standard.Calls.Gather
open PartC
open Flow (Instruction)
set_option autoImplicit false

def width (dest : Shape) := if dest == some .pairs then 16 else 8

def encodeRow (dest : Shape) (kv : Word × Word) :=
  (Pilot.encode kv.1).bits ++ (if dest == some .pairs then (Pilot.encode kv.2).bits else [])

def image (dest : Shape) (rev : Rows) : Value :=
  ⟨(result dest).name,rev.reverse.flatMap (encodeRow dest),[]⟩

def rows (source : Shape) (raw : Value) : Rows :=
  let word := fun i => Pilot.decode ⟨"int",(raw.bits.drop i).take 8,[]⟩
  (List.range (raw.bits.length / width source)).map fun i =>
    let offset := i * width source
    (word offset,if source == some .pairs then word (offset+8) else 0)

def search (answer : Option Word) (membership : Bool) :=
  if membership then Datum.flag answer.isSome else Datum.number (answer.getD 0)

variable {α : Type} (p : Site)

def readAll (source : Shape) (w : Window) (next : Rows → α) : Option (Instruction α) := do
  guard (w.size % width source == 0)
  if w.size == 0 then return .advance none none (next [])
  return .load p w 0 w.size (result source).name fun data => next (rows source data)

-- The private slot is the entire constructor's region. It is local
-- to this activation and reset even on a zero-trip subsequent loop.
def perform (op : Op) (old : Option Datum) (stack : List Datum)
    (resume : List Datum → α) (write : Rows → List Datum → α) : Option (Instruction α) := do
  match op with
  | .start => return .advance none none (write [] stack)
  | .insert dest =>
    let some (.batch rev) := old | none
    if dest == some .pairs then
      let .number y::.number x::vs := stack | none
      return .advance none none (write (put dest rev (x,y)) vs)
    let .number x::vs := stack | none
    return .advance none none (write (put dest rev (x,0)) vs)
  | .spread dest src =>
    let some (.batch rev) := old | none
    let .view w::vs := stack | none
    guard (spreadable dest src)
    readAll p src w (fun items => write (appendRows dest rev items) vs)
  | .seal dest =>
    let some (.batch rev) := old | none
    let data := image dest rev
    guard (data.bits.length < 2^63)
    return .allocate p p.2.1 p.2.1 data fun owner => resume (.view owner :: stack)
  | .element values =>
    let .number i::vs := stack | none
    let x ← values[i.toNat]?
    return .advance none none (resume (.number x :: vs))
  | .count kind =>
    let .view w::vs := stack | none
    guard (w.size % width (some kind) == 0)
    return .advance none none (resume (.number (BitVec.ofNat 64 (w.size / width (some kind))) :: vs))
  | .query kind membership =>
    let (w,key,vs) ← match membership,stack with
      | true,.view w::.number x::vs => some (w,x,vs)
      | false,.number x::.view w::vs => some (w,x,vs)
      | _,_ => none
    guard (kind == .pairs || (membership && kind == .keys))
    readAll p (some kind) w (fun items => resume (search (items.lookup key) membership :: vs))

end Production.Standard.Calls.Gather
