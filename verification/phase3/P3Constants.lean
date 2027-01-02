import P3CallSyntax
import ThorValues

/- Source constant storage. Index by byte for strings and by whole
   elements for sequences. The two operations share no runtime allocator. -/
namespace Production.Standard.Constants
open PartC
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
set_option autoImplicit false

structure Text where
  bytes : Bytes
  -- none is an untyped constant. A typed empty string retains its type.
  nominal : Option String := none
  deriving DecidableEq

def limit : Nat := 16 * 1024 * 1024

def repeatable (s : Text) (n : Int) := ThorValues.allowed false limit s.bytes.length n

def times (s : Text) (n : Int) : Option Text := do
  guard (repeatable s n)
  -- Do not construct an intermediate list of empty strings. Even the
  -- largest integer constant is a valid count for an empty operand.
  if s.bytes.isEmpty then return s
  return {s with bytes := (List.replicate n.toNat s.bytes).flatten}

def compatible (x y : Text) :=
  x.nominal.isNone || y.nominal.isNone || x.nominal == y.nominal

def plus (x y : Text) : Option Text := do
  guard (compatible x y)
  return ⟨x.bytes ++ y.bytes,x.nominal.orElse fun _ => y.nominal⟩

-- Odin's byte escapes do not all denote Unicode scalar values. In
-- particular \xff is one byte, whereas \u00ff is two UTF-8 bytes.
def escape (cs : Bytes) : Option (Nat × Bytes) := do
  let c::rest := cs | none
  let width ← ThorFrontLex.escapeWidth cs
  if width == 1 then
    let v ← [(97,7),(98,8),(101,27),(102,12),(110,10),(116,9),(118,11),
      (114,13),(92,92),(39,39),(34,34)].lookup c
    return (1,[v])
  let oct := width == 3 && c != 120
  let digits := if oct then cs.take 3 else rest.take (width-1)
  let n := digits.foldl (fun n d => n*(if oct then 8 else 16) + ThorFrontLex.hex d) 0
  -- December Odin encodes each escaped surrogate as one replacement
  -- character. Char.ofNat alone would turn it into NUL. Byte escapes
  -- retain their literal value, even when it is not valid UTF-8.
  if width == 3 then return (width,[n])
  let scalar := if 0xd800 ≤ n && n ≤ 0xdfff then 0xfffd else n
  return (width,spelling (String.singleton (Char.ofNat scalar)))

def decode : Nat → Bytes → Option Bytes
  | _,[] => some []
  | 0,_ => none
  | fuel+1,92::cs => do
    let (n,bytes) ← escape cs
    return bytes ++ (← decode fuel (cs.drop n))
  | fuel+1,c::cs => do
    guard (c != 34 && c != 10 && c != 13 && c != 0)
    return c :: (← decode fuel cs)

def literal (token : String) : Option Text := do
  let q::rest := spelling token | none
  guard (rest.getLast? == some q)
  let inside := rest.dropLast
  if q == 96 then
    guard (!inside.contains 96 && !inside.contains 13 && !inside.contains 0)
    return ⟨inside,none⟩
  guard (q == 34)
  return ⟨← decode inside.length inside,none⟩

-- Separate the sequence's outer identity from each element type.
-- The elements of a row retain their own aggregate and view identities.
inductive Kind where
  | unknown
  | number (name : String)
  | flag
  | text
  | fixed (count : Nat) (element : Kind)
  | view (nominal : Option String) (element : Kind)
  deriving DecidableEq

inductive Cell where
  | num (value : Int)
  | bit (value : Bool)
  | string (bytes : Bytes)
  | empty
  | cons (head tail : Cell)
  | borrowed (site : Site) (elements : Cell)
  deriving DecidableEq

def cells (xs : List Cell) := xs.foldr Cell.cons Cell.empty

def unpack : Cell → Option (List Cell)
  | .empty => some []
  | .cons x xs => (unpack xs).map (x :: ·)
  | _ => none

inductive Container where
  | array
  | slice (nominal : Option String) (atSite : Site)
  deriving DecidableEq

structure Sequence where
  outer : Container
  elem : Kind
  content : List Cell
  -- Only a literal can inherit a type. Binding the constant fixes it.
  flexible : Bool
  deriving DecidableEq

def Sequence.type (a : Sequence) :=
  match a.outer with
  | .array => Kind.fixed a.content.length a.elem
  | .slice key _ => Kind.view key a.elem

def Sequence.cell (a : Sequence) :=
  match a.outer with
  | .array => cells a.content
  | .slice _ origin => .borrowed origin (cells a.content)

def numeric : String → Option (Bool × Nat)
  | "int" | "i64" => some (true,64)
  | "i32" => some (true,32)
  | "i16" => some (true,16)
  | "i8" => some (true,8)
  | "i128" => some (true,128)
  | "uint" | "u64" => some (false,64)
  | "u32" => some (false,32)
  | "u16" => some (false,16)
  | "u8" | "byte" => some (false,8)
  | "u128" => some (false,128)
  | _ => none

def fits (name : String) (x : Int) : Bool :=
  match numeric name with
  | none => false
  | some (signed,bits) =>
    let bound : Int := 2 ^ (if signed then bits-1 else bits)
    decide ((if signed then -bound else 0) ≤ x ∧ x < bound)

def scalarType (s : String) : Option Kind :=
  if s == "string" then some .text else if s == "bool" then some .flag
  else if (numeric s).isSome then some (.number (if s == "byte" then "u8" else s))
  else none

def zero : Kind → Option Cell
  | .number _ => some (.num 0)
  | .text => some (.string [])
  | .flag => some (.bit false)
  | _ => none

def holds : Kind → Cell → Bool
  | .number name,.num x => fits name x
  | .flag,.bit _ | .text,.string _ => true
  | .fixed n ty,x => (unpack x).any fun xs => xs.length == n && xs.all (holds ty)
  | .view _ ty,.borrowed _ x => (unpack x).any fun xs => xs.all (holds ty)
  | _,_ => false

def Sequence.suitable (a : Sequence) (k : Kind) :=
  a.elem == k || (a.flexible && a.content.all (holds k))

def element (a b : Sequence) : Option Kind := do
  let k := if a.elem == .unknown || (a.flexible && !b.flexible) then b.elem else a.elem
  guard (k != .unknown && a.suitable k && b.suitable k)
  return k

def outer (atSite : Site) : Container → Container → Option Container
  | .array,.array => some .array
  | .slice a _,.slice b _ => if a == b then some (.slice a atSite) else none
  | _,_ => none

def concat (atSite : Site) (a b : Sequence) : Option Sequence := do
  let container ← outer atSite a.outer b.outer
  let k ← element a b
  return ⟨container,k,a.content ++ b.content,false⟩

-- Pick one common element type before folding. A named or explicitly
-- typed operand anywhere in the chain takes priority over bare literals.
def anchor (xs : List Sequence) : Option Sequence :=
  (xs.find? (!·.flexible)).orElse fun _ => xs.find? (·.elem != .unknown)

def chain (p : Site) (xs : List Sequence) : Option Sequence := do
  let selected ← anchor xs
  xs.foldlM (concat p) ⟨selected.outer,selected.elem,[],false⟩

end Production.Standard.Constants
