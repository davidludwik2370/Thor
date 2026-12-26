import P3GeneralFloatOps
import P3GeneralEnumLayout

/- Type identity is carried by formation, including the signatures and the
   types of locals. A relabeling requires identical representation. A
   numeric conversion instead consumes the mathematical value once.
   Neither operation gives an implicit coercion to assignment or calls. -/
namespace Production.Standard.General.Resolved.Core.Scalars
open PartC Control
set_option autoImplicit false

inductive Op where
  | relabel (fromTy toTy : Abi)
  | integral (target : ScalarRep)
  | calculate (key : String)
  | seconds
  | durationText
  | enumText (ty : Abi)

def integralType : ScalarRep → Bool
  | .integer | .word _ => true
  | _ => false

def shape : Op → List Abi → Option Abi
  | .relabel a b,[x] => do
    guard (x == a && a.reprOf.isSome && a.storage == b.storage)
    return b
  | .integral out,[t] => do
    guard (integralType out && t.storage == t)
    let src ← t.reprOf
    guard (integralType src || (match src with | .binary _ => true | _ => false))
    return out.abi
  | .calculate op,[a,b] => do
    guard (a == b && a.storage == a && integralType (← a.reprOf))
    guard (["+", "-", "*", "/", "%"].contains op)
    return a
  | .seconds,[ty] => if ty == .duration then some (.floating .double) else none
  | .enumText t,[ty] => if ty == t && t.members.isSome then some (.base (.info .text)) else none
  | .durationText,[ty] => if ty == .duration then some (.base (.info .text)) else none
  | _,_ => none

def integralValue : Item → Option (ScalarRep × Int)
  | .nativeWord w i => if w.fits i then some (.word w,i) else none
  | .data (.number n) => some (.integer,n.toInt)
  | _ => none

-- An integer-to-integer conversion preserves the low bits. A
-- floating-to-integer conversion instead requires representability.
def wrap (w : WordType) (i : Int) :=
  let m : Int := 2^w.width
  let n := i % m
  if w.signed && n ≥ m/2 then n-m else n

def number (ty : ScalarRep) (v : Int) (truncate : Bool) : Option Item := do
  match ty with
  | .integer =>
    guard (truncate || (-2^63 ≤ v && v < 2^63))
    return .data (.number (.ofInt 64 v))
  | .word w =>
    guard (w.fits 0)
    let x := if truncate then wrap w v else v
    guard (w.fits x)
    return .nativeWord w x
  | _ => none

def convert (out : ScalarRep) (x : Item) : Option Item := do
  if let .floating f := x then
    return ← number out (f.signed.num.tdiv f.signed.den) false
  number out (← integralValue x).2 true

def arithmetic (op : String) (x y : Int) : Option Int :=
  match op with
  | "+" => some (x+y)
  | "-" => some (x-y)
  | "*" => some (x*y)
  | "/" | "%" => do
    guard (y != 0)
    return if op == "/" then x.tdiv y else x.tmod y
  | _ => none

def calculate (op : String) (a b : Item) : Option Item := do
  let (ty,x) ← integralValue a
  let (other,y) ← integralValue b
  guard (ty == other)
  if op == "/" || op == "%" then guard (y != -1 || (number ty (-x) false).isSome)
  number ty (← arithmetic op x y) true

-- core:time divides signed nanoseconds before conversion. Rounding
-- the entire input to binary64 first can change the returned value.
def durationSeconds (ns : Int) : Option Item := do
  guard (WordType.fits ⟨true,64⟩ ns)
  let whole ← Floating.make (Rat.ofInt (ns.tdiv 1000000000))
  let part ← Floating.make (Rat.ofInt (ns.tmod 1000000000))
  let scale ← Floating.make 1000000000
  let fraction ← Floating.quotient part scale
  realBinary .add whole fraction

def decimal (v digits : Nat) : String :=
  let (whole,frac) := Formatting.placePoint v digits true false
  String.ofList (whole ++ frac)

def durationString (ns : Int) : String :=
  let n := ns.natAbs
  let sign := if ns < 0 then "-" else ""
  sign ++
    (if n == 0 then "0s"
    else if n < 1000 then toString n ++ "ns"
    else if n < 1000000 then decimal n 3 ++ "µs"
    else if n < 1000000000 then decimal n 6 ++ "ms"
    else
      let mins := n/60000000000
      let h := if mins < 60 then "" else toString (mins/60) ++ "h"
      let m := if mins == 0 then "" else toString (mins%60) ++ "m"
      h ++ m ++ decimal (n%60000000000) 9 ++ "s")

def result : Op → List Item → Option Item
  | .relabel ..,[x] => some x
  | .integral ty,[x] => convert ty x
  | .calculate op,[x,y] => calculate op x y
  | .seconds,[.nativeWord ⟨true,64⟩ i] => durationSeconds i
  | .enumText t,[item] => do
    let (r,n) ← integralValue item
    guard (some r == t.reprOf)
    let text := EnumLayout.display (← t.members) n
    return .data (Calls.textChunk (ThorFrontResolve.spelling text))
  | .durationText,[.nativeWord ⟨true,64⟩ i] =>
    some (.data (Calls.textChunk (ThorFrontResolve.spelling (durationString i))))
  | _,_ => none

-- An addressable scalar is stored with its ordinary byte width. The
-- lexical identity survives in the slot's formation type. A source
-- cannot reinterpret a slot via an arbitrary pointer.
def bytes : ScalarRep → Nat
  | .integer => 8
  | .flag => 1
  | .word w => w.width/8
  | .binary .half => 2
  | .binary .single => 4
  | .binary .double => 8

def tag : ScalarRep → String
  | .integer => "int"
  | .flag => "bool"
  | .word w => (if w.signed then "i" else "u") ++ toString w.width
  | .binary w => "f" ++ toString (8*bytes (.binary w))

-- Encode a finite binary value at its own width. The exponent field is
-- zero at subnormal scale, and the sign bit is independent at zero.
def binaryImage (x : Floating.Value) : Option Nat := do
  let w := x.width
  let sign := if x.negative then 2^(8*bytes (.binary w)-1) else 0
  let n := x.magnitude.num.natAbs
  let d := x.magnitude.den
  if n == 0 then return sign
  let guess := (n.log2 : Int) - d.log2
  let exponent := if n * 2^(-guess).toNat < d * 2^guess.toNat then guess-1 else guess
  let biased := (exponent + w.top).toNat
  guard (exponent ≤ w.top)
  let shift := w.top + w.fraction - max 1 (biased : Int)
  let top := n * 2^shift.toNat
  let bot := d * 2^(-shift).toNat
  let unit := 2^w.fraction
  let coefficient := top / bot
  let leading := if biased == 0 then 0 else unit
  guard (top%bot == 0 && leading ≤ coefficient && coefficient < leading+unit)
  return sign + biased*unit + (coefficient-leading)

def binaryValue (w : Floating.Width) (bits : Nat) : Option Floating.Value := do
  let high := 2^(8*bytes (.binary w)-1)
  let unit := 2^w.fraction
  let exp := bits%high/unit
  guard (bits < 2*high && exp ≤ 2*w.top.toNat)
  let significand := bits%unit + if exp == 0 then 0 else unit
  let e := (max 1 (exp : Int)) - w.top - w.fraction
  let q := Rat.divInt (significand * 2^e.toNat) (2^(-e).toNat)
  let neg := decide (bits ≥ high)
  let x ← Floating.make (if neg then -q else q) neg w
  guard (binaryImage x == some bits)
  return x

def payload (rep : ScalarRep) (x : Item) : Option Nat := do
  match rep,x with
  | .integer,.data (.number n) => return n.toNat
  | .flag,.data (.flag b) => return b.toNat
  | .word w,.nativeWord v i =>
    guard (w == v && w.fits i)
    return (i % (2^w.width : Int)).toNat
  | .binary w,.floating v =>
    guard (w == v.width)
    binaryImage v
  | _,_ => none

def image (rep : ScalarRep) (x : Item) : Option Value := do
  let n ← payload rep x
  return ⟨tag rep,(List.range (bytes rep)).map (fun i => n / 256^i % 256),[]⟩

def unpack (rep : ScalarRep) (raw : Value) : Option Item := do
  guard (raw.ty == tag rep && raw.bits.length == bytes rep && raw.references.isEmpty &&
    raw.bits.all (· < 256))
  let n := raw.bits.foldr (fun b n => b + 256*n) 0
  match rep with
  | .integer => return .data (.number (.ofNat 64 n))
  | .word w => number (.word w) n true
  | .flag => do guard (n ≤ 1); return .data (.flag (n == 1))
  | .binary w => return .floating (← binaryValue w n)

def recover (rep : ScalarRep) (raw : Value) : Option Item := do
  let x ← unpack rep raw
  guard (image rep x == some raw)
  return x

end Production.Standard.General.Resolved.Core.Scalars
