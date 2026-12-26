import P3RichSyntax

namespace Production.Standard.Interpolation
open PartC
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
open ThorHelperText (Field Flags layout)
set_option autoImplicit false

inductive Op where
  | field (atValue atWidth : Site) (spec : Spec)
  | finish (atExpr : Site) (parts : Nat) (manual : Bool)
  | length (atUse : Site)
  | literal (atText : Site)

def Op.arity : Op → Nat
  | .field .. => 2
  | .finish _ n _ => n
  | .length _ | .literal _ => 1

def digit (upper : Bool) (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else (if upper then 65 else 97)+(n-10))

def digits (radix : Nat) (upper : Bool) (n : Nat) : List Char :=
  if _h : radix > 1 ∧ n ≥ radix then
    digits radix upper (n/radix) ++ [digit upper (n%radix)]
  else [digit upper n]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) _h.1

def base (v : Char) : Nat × String :=
  match v with
  | 'b' => (2,"0b")
  | 'o' => (8,"0o")
  | 'z' => (12,"0z")
  | 'x' | 'X' => (16,"0x")
  | _ => (10,"")

def sign (s : Spec) (x : Int) : List Char :=
  if x < 0 then ['-'] else if s.plus then ['+'] else if s.space then [' '] else []

def integer (s : Spec) (x : Int) : Field :=
  let (r,mark) := base s.verb
  let head := sign s x ++ (if s.alternate then mark.toList else [])
  let ds := digits r (s.verb == 'X') x.natAbs
  let zeros := if s.verb == 'w' then 0 else s.precision.getD 0 - ds.length
  ⟨head,List.replicate zeros '0' ++ ds,[]⟩

def bytes (s : Spec) (cs : List Char) : List Char :=
  let hex := fun (b : Nat) => (if s.alternate then ['0','x'] else []) ++
    [digit (s.verb == 'X') (b/16),digit (s.verb == 'X') (b%16)]
  List.intercalate (if s.space then [' '] else []) ((spelling (String.ofList cs)).map hex)

def quoteChar (c : Char) : Option (List Char) := do
  if c == '"' || c == '\\' then return ['\\',c]
  let v := c.toNat
  if (32 ≤ v && v < 127) || (161 ≤ v && v ≤ 255 && v != 173) then return [c]
  if let some escaped := [(7,'a'),(8,'b'),(9,'t'),(10,'n'),(11,'v'),
      (12,'f'),(13,'r'),(27,'e')].lookup v then return ['\\',escaped]
  let (mark,n) := if v < 32 then ('x',2) else if v < 65536 then ('u',4) else ('U',8)
  let ds := digits 16 false v
  return ['\\',mark] ++ List.replicate (n - ds.length) '0' ++ ds

def stringField (s : Spec) (data : Bytes) : Option (List Char) := do
  let cs := (← ThorFrontLex.decode data).toList
  let cut := cs.take (s.precision.getD cs.length)
  match s.verb with
  | 'x' | 'X' => return bytes s cut
  | 'q' | 'w' => return ['"'] ++ (← cut.mapM quoteChar).flatten ++ ['"']
  | 's' | 'v' => return cut
  | _ => none

inductive Scalar where
  | number (n : Int)
  | flag (b : Bool)
  | text (data : Bytes)

def Scalar.name : Scalar → String
  | .number _ => "int"
  | .flag _ => "bool"
  | .text _ => "string"

def allowed (name : String) (s : Spec) : Bool :=
  let groupOk := !s.flags.grouping || (name == "int" && "vdifFeEgG%mM".toList.contains s.verb)
  groupOk && match name with
  | "int" => "vwTdibozxXcrUfFeEgG%mM".toList.contains s.verb
  | "string" => "vwTsqxX".toList.contains s.verb
  | "bool" => "vwTt".toList.contains s.verb && s.precision.isNone
  | _ => false

def integral (s : Spec) := "vwdibozxX".toList.contains s.verb

def prepare (s : Spec) (v : Scalar) : Option (Flags × Field) := do
  guard (allowed v.name s)
  let text := fun (cs : List Char) =>
    ({s.flags with numericZero := false}, (⟨[],cs,[]⟩ : Field))
  if s.verb == 'T' then return text v.name.toList
  match v with
  | .number x =>
    guard (integral s)
    return ({s.flags with integerPrecision := s.precision.isSome, numericZero := s.flags.numericZero && s.verb != 'w'},integer s x)
  | .flag b => return text (if b then "true" else "false").toList
  | .text bs => return text (← stringField s bs)

def render (s : Spec) (width : Nat) (v : Scalar) : Option Bytes := do
  let (flags,body) ← prepare s v
  return spelling (String.ofList (layout flags width body))

end Production.Standard.Interpolation
