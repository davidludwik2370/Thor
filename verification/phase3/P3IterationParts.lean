import P3Operands

/- Typed iteration on machine ints and by-value elements of []int.
   Internal slots use distinct punctuation or keyword positions. Their
   contents have no source names. Only binders enter lexical lookup. -/
namespace Production.Standard.Calls.Iteration
open PartC
set_option autoImplicit false

structure Parts where
  entry : List Step
  test : List Step
  visit : List Step
  context : Check
  rangeName : Option Site := none
  element : Option Site := none

def nextIndex (slot : Site) : List Step :=
  [.read slot slot,.push (.number 1),.binary .add,.bind slot slot]

-- The user cannot name cursor, last or live. Record the successor
-- before entering source statements so continue also advances. On
-- the inclusive last visit there is neither overflow nor another
-- evaluation of the upper expression, even if the body changes it.
def rangeSteps (cursor last live name : Site) (closed : Bool)
    (low high : List Step) (context : Check) : Parts :=
  let setup := low ++ [.bind cursor cursor]
  let visit := [Step.read name cursor,.bind name name]
  let compare := [Step.read cursor cursor] ++ high
  if closed then
    let check := compare ++ [.duplicate,.bind last last,.binary .le]
    {entry := setup ++ [.push (.flag true),.bind live live,.push (.number 0),.bind last last]
     test := [.read live live,.short false check]
     visit := visit ++ [.read cursor cursor,.read last last,.binary .lt,.duplicate,.bind live live,
                        .branch cursor (nextIndex cursor) []]
     context, rangeName := some name}
  else
    {entry := setup, test := compare ++ [.binary .lt], visit := visit ++ nextIndex cursor,
     context, rangeName := some name}

-- Number of representable nonnegative indices. The source header has
-- an int length, so wider unsigned types still require no conversion
-- above the largest positive int.
def width : String → Option Nat
  | "i8" => some 7 | "u8" => some 8
  | "i16" => some 15 | "u16" => some 16
  | "i32" => some 31 | "u32" => some 32
  | "i64" | "int" => some 63 | "u64" | "uint" => some 64
  | _ => none

def overflow := "Typed loop index is out of range for its declared type."

def gate (cursor ty : Site) (bits : Nat) : List Step :=
  if bits < 63 then
    [.read cursor cursor,.push (.number (BitVec.ofNat 64 (2^bits))),.binary .lt,
     .branch ty [] [.abort ty (.panic overflow)]]
  else []

def byValue (cursor header index ty : Site) (value : Option Site)
    (bits : Nat) (source : List Step) (context : Check) : Parts :=
  let fetch := match value with
    | none => []
    | some v => [Step.read v header,.read v cursor,.pick v .item ⟨true,none⟩,.load v,.bind v v]
  {entry := source ++ [.bind header header,.push (.number 0),.bind cursor cursor]
   test := [.read cursor cursor,.read header header,.measure,.binary .lt]
   visit := gate cursor ty bits ++ [.read index cursor,.bind index index] ++ fetch ++ nextIndex cursor
   context, element := value}

def localInt (c : Check) (name : Node) : Option Check := do
  guard (name.id && name.text != "_" && (c.globals.lookup name.text).isNone &&
    (c.catalogue.names.lookup name.text).isNone &&
    (c.catalogue.constants.lookup name.text).isNone)
  return {c with locals := (name.text,⟨.int,name.site,true,.inferred,none,false⟩)::c.locals}

end Production.Standard.Calls.Iteration
