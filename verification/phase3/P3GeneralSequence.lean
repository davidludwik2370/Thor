import P3GeneralSearch
import P3GeneralDigits
import P3SeriesRuntime

/- Observable memory accesses for the default integer overloads of
   basic.sum and slice.reverse. Preserve the window of the incoming
   slice. An empty range cannot touch the base address. -/
namespace Production.Standard.General.Resolved.Core.Sequence
open PartC Control
set_option autoImplicit false

-- Count in elements. Both windows may designate the same allocation,
-- with either interval starting first. The load returns an independent
-- byte image, including complete references, before any destination
-- byte is changed. No load or store is legal just to copy zero bytes.
def count (stride : Nat) (dst src : Window) :=
  min (dst.size / stride) (src.size / stride)

def move (p : Site) (stride : Nat) (dst src : Window) (done : Nat → Code) : Code :=
  let n := count stride dst src
  if n == 0 then done 0 else
    .action (.load p src 0 (n * stride) "slice-data" fun image =>
      .action (.store p dst 0 image (done n)))

def copied (n : Nat) : Code := values [.data (.number (BitVec.ofNat 64 n))]

-- The default successful allocation profile. Explicit allocator
-- responses and allocator-error result packs are separate cases.
def freshView (p : Site) (bytes : Nat) (use : Window → Code) : Code :=
  if bytes == 0 then use ⟨⟨0,0,0⟩,0,true,none⟩ else
    .fresh fun slot => .action (.allocate p slot 0 ⟨"int-array",List.replicate bytes 0,[]⟩ use)

-- The checked native make takes a signed length. The length operand
-- has already run once. Overflow is outside the successful allocator
-- profile and must never justify a safety claim about the backing.
def make (p : Site) (n : Int) : Code :=
  if n < 0 then trap p "Invalid slice length for make" else
  if n * 8 < 2^63 then
    freshView p (n.toNat * 8) fun dst => values [.data (.view dst)]
  else .action (.opaque p none (malformed "slice byte count exceeds the allocation profile"))

def clone (p : Site) (src : Window) : Code :=
  freshView p src.size fun dst =>
    move p 8 dst src fun _ => values [.data (.view dst)]

-- Only the default, pure ordering on native signed integers can
-- consume one snapshot. A user comparator needs the callback rules.
def sorted (p : Site) (src : Window) : Code :=
  freshView p src.size fun dst =>
    if src.size == 0 then values [.data (.view dst)] else
      Fixed.snapshot p src fun
        | .array items =>
          match items.mapM Fixed.word with
          | some xs =>
            let raw := Calls.Series.image (Calls.Series.sortedCopy xs)
            if raw.bits.length == dst.size then
              .action (.store p dst 0 raw (values [.data (.view dst)]))
            else malformed "sorted slice extent"
          | none => malformed "integer sort"
        | _ => malformed "integer slice"

-- Native signed conversion returns the *prefix* accumulated on failure.
-- A clipped or wrapped answer on overflow is observably different even
-- if the consumer ignores the optional status. Runtime digit separators
-- follow strconv and are distinct from literal spelling in source.
def inRange (x : Int) : Bool := decide (-(2^63) ≤ x ∧ x < 2^63)

def readDigits (base sign : Int) : List Nat → Int → Bool → Int × Bool
  | [],value,any => (value,any)
  | 95::rest,value,any => readDigits base sign rest value any
  | c::rest,value,_ =>
    match Exact.digit (Char.ofNat c) with
    | some digit =>
      let next := value * base + sign * digit
      if digit < base && inRange next then readDigits base sign rest next true
      else (value,false)
    | none => (value,false)

def parseSigned (bytes : ThorInput.Bytes) (base : Int) : Int × Bool :=
  let (sign,xs) := match bytes with
    | 45::rest => ((-1 : Int),rest)
    | 43::rest => (1,rest)
    | _ => (1,bytes)
  let (radix,digits) := if base != 0 then (base,xs) else
    match xs with
    | 48::b::c::rest =>
      match (if 97 ≤ b && b ≤ 122 then Exact.radix (Char.ofNat b) else none) with
      | some n => (Int.ofNat n,c::rest)
      | none => (10,xs)
    | _ => (10,xs)
  readDigits radix sign digits 0 false

def parseText (p : Site) (pair : Bool) (s : Calls.Datum) (base : Int) : Code :=
  if base < 0 || 16 < base then
    .action (.opaque p none (malformed "outside signed conversion radix"))
  else Text.inspect p s fun v =>
    match Calls.chunk v with
    | none => malformed "expected numeric text"
    | some bytes =>
      let (n,ok) := parseSigned bytes base
      values (.data (.number (BitVec.ofInt 64 n)) :: if pair then [.data (.flag ok)] else [])

def atWord (p : Site) (w : Window) (next : BitVec 64 → Code) : Code :=
  .action (.load p w 0 w.size Calls.Ty.int.native fun raw =>
    match Calls.decode .int raw with
    | some (.number v) => next v
    | _ => malformed "integer element")

def total (p : Site) (w : Window) : Nat → Nat → BitVec 64 → Code
  | _,0,n => values [.data (.number n)]
  | i,left+1,n =>
    match Calls.checkedWindow true w .item [i] with
    | some here => atWord p here fun v => total p w (i+1) left (n+v)
    | none => malformed "sum extent"

-- For the native 8-byte element type swap(a,i,j) reads a[j],a[i]
-- before the first store. Keep all read, write and failure points.
def exchange (p : Site) (first last : Window) (next : Unit → Code) : Code :=
  atWord p last fun b =>
    atWord p first fun a =>
      .action (.store p first 0 (Pilot.encode b)
        (.action (.store p last 0 (Pilot.encode a) (next ()))))

def mirror (p : Site) (w : Window) (size : Nat) : Nat → Nat → Code
  | _,0 => skip
  | i,left+1 =>
    match Calls.checkedWindow true w .item [i],
        Calls.checkedWindow true w .item [size-i-1] with
    | some first,some last =>
      exchange p first last fun _ => mirror p w size (i+1) left
    | _,_ => malformed "reverse extent"

theorem ends {i n : Nat} (active : i < n/2) :
    i < n-i-1 ∧ n-i-1 < n ∧ n-(n-i-1)-1 = i := by omega

theorem idle (p : Site) (w : Window) (n : Nat) (short : n < 2) :
    mirror p w n 0 (n/2) = skip ∧
    total p w 0 0 0 = values [.data (.number 0)] := by
  rw [show n/2 = 0 by omega]
  exact ⟨rfl,rfl⟩

end Production.Standard.General.Resolved.Core.Sequence
