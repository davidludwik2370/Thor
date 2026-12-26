import P3Choice
import ThorHelperText

/- Read a field in its original file. Keep expression syntax out of the
   suffix grammar. A nested width is one slot, regardless of its byte size. -/
namespace Production.Standard.Interpolation
open PartC Calls
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
set_option autoImplicit false

structure Spec where
  flags : ThorHelperText.Flags := {}
  plus : Bool := false
  space : Bool := false
  alternate : Bool := false
  width : Option Nat := some 0
  precision : Option Nat := none
  verb : Char := 'v'
  deriving DecidableEq

def decimal (cs : List Char) : Option (Nat × List Char) := do
  let ds := cs.takeWhile Char.isDigit
  let n : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  guard (n ≤ 9223372036854775407)
  return (n,cs.drop ds.length)

def fill : List Char → Option (Option Char × List Char)
  | '\''::'\\'::cs => do
    let (n,bs) ← Constants.escape (spelling (String.ofList cs))
    let [c] := (← ThorFrontLex.decode bs).toList | none
    let '\''::rest := cs.drop n | none
    return (some c,rest)
  | '\''::c::'\''::rest => do
    guard (!['\'','\n','\r'].contains c)
    return (some c,rest)
  | '\''::_ => none
  | cs => some (none,cs)

-- A zero byte can never occur in the raw token. It stands only for
-- the exact width range found by the interpolation lexer.
def suffix (bs : Bytes) : Option Spec := do
  let (pad,cs) ← fill (← ThorFrontLex.decode bs).toList
  let fs := cs.takeWhile ("+ -0#^".toList.contains ·)
  guard (fs.eraseDups.length == fs.length)
  let center := fs.contains '^'
  let left := fs.contains '-'
  let zero := fs.contains '0'
  guard (!(center && (left || zero) || pad.isSome && zero))
  let rest := cs.drop fs.length
  let (width,rest) ← match rest with
    | c::tail => do
      if c.toNat == 0 then pure (none,tail) else
        let (n,tail) ← decimal rest
        pure (some n,tail)
    | [] => some (some 0,[])
  let grouping := rest.head? == some ','
  let rest := if grouping then rest.drop 1 else rest
  let (precision,rest) ← match rest with
    | '.'::tail => do
      let (n,more) ← decimal tail
      guard (!more.isEmpty)
      pure (some n,more)
    | _ => some (none,rest)
  let verb := rest.head?.getD 'v'
  guard (rest.length ≤ 1 && "vwTtdibozxXcrUqfFeEgGhHspmM%".toList.contains verb)
  let flags : ThorHelperText.Flags :=
    { align := if center then .center else if left then .left else .right
      fill := pad.getD ' ', numericZero := zero, grouping }
  return { flags, plus := fs.contains '+', space := fs.contains ' ',
           alternate := fs.contains '#', width, precision, verb }

structure Hole where
  site : Site
  suffixAt : Site
  value : List Node
  width : Option (List Node)
  format : Option Spec

inductive Piece where
  | literal (bytes : Bytes)
  | hole (h : Hole)

-- Each nested delimiter consumes at least one byte of the expression.
-- Use the length witness so that this recursion computes in the kernel.
def shift (d : Nat) : Nat → Node → Option Node
  | 0,_ => none
  | n+1,.mk t (f,i,j) xs => do return .mk t (f,d+i,d+j) (← xs.mapM (shift d n))

def term (p : Site) (bs : Bytes) (lo hi : Nat) : Option (List Node) := do
  let xs ← tokens p.1 ((bs.drop lo).take (hi-lo))
  let [row] := Choice.statements xs | none
  guard (xs.all fun x => x.text != ";" || bs[lo+x.site.2.1]? != some 59)
  row.mapM (shift (p.2.1+lo) (hi-lo))

def closer : Bytes → ThorFrontLex.Interpolation → Nat →
    Option (Nat × List (Nat × Nat))
  | [],_,_ => none
  | c::cs,s,i => do
    let next ← ThorFrontLex.nextByte s i c cs
    if let [.text _] := next.stack then return (i,next.parts.reverse)
    closer cs next (i+1)

def field (p : Site) (bs : Bytes) (start last : Nat)
    (parts : List (Nat × Nat)) : Option Hole := do
  let (lo,hi)::others := parts | none
  let value ← term p bs lo hi
  let raw := fun (a b : Nat) => (bs.drop a).take (b-a)
  let (width,fmt) ← match others with
    | [] => some (none, raw (hi+1) last)
    | [(a,b)] => do
      guard (hi+1 < a && b < last)
      pure (some (← term p bs a b),raw (hi+1) (a-1) ++ [0] ++ raw (b+1) last)
    | _ => none
  return { site := (p.1,p.2.1+start,p.2.1+last+1),
           suffixAt := (p.1,p.2.1+hi+1,p.2.1+last), value, width, format := suffix fmt }

def flush (rev : Bytes) (rest : List Piece) :=
  if rev.isEmpty then rest else Piece.literal rev.reverse :: rest

def read (p : Site) (q : Nat) (bs : Bytes) :
    Nat → Nat → Bytes → Bytes → Option (List Piece)
  | _,_,[],acc => some (flush acc [])
  | 0,_,_::_,_ => none
  | n+1,i,c::cs,acc => do
    if (c == 123 || c == 125) && cs.head? == some c then
      return ← read p q bs n (i+2) (cs.drop 1) (c::acc)
    if c == 123 then
      let (last,parts) ← closer cs {stack := [.field (i+1) [] false,.text q]} (i+1)
      let h ← field p bs i last parts
      let rest ← read p q bs n (last+1) (cs.drop (last-i)) []
      return flush acc (.hole h::rest)
    if q == 34 && c == 92 then
      let (k,out) ← Constants.escape cs
      return ← read p q bs n (i+1+k) (cs.drop k) (out.reverse ++ acc)
    guard (c != 125 && q != c && (q != 34 || (c != 10 && c != 13)))
    read p q bs n (i+1) cs (c::acc)

def intro : Bytes → Option (Bool × Nat × Bytes)
  | 102::33::q::tail => some (true,q,tail)
  | 102::q::tail => some (false,q,tail)
  | _ => none

def tagged (x : Node) : Bool :=
  match intro (spelling x.text) with
  | some (_,q,_) => q == 34 || q == 96
  | _ => false

def parse (x : Node) : Option (Bool × List Piece) := do
  let bs := spelling x.text
  let (manual,q,rest) ← intro bs
  guard ((q == 34 || q == 96) && rest.getLast? == some q && !bs.contains 0)
  let offset := if manual then 3 else 2
  return (manual, ← read x.site q bs rest.length offset rest.dropLast [])

end Production.Standard.Interpolation
