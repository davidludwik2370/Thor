import ThorChecks
import ThorOwnerInput

/- Resolve the signature, read the implementation twice for a Boolean
   input, and only THEN match the attribute against the bound parameters.
   No expected effect is passed to the body reader. -/
namespace ThorStaticParse
open ThorInput (Token Tokens Bytes word scan pop op Edit)
open ThorOwnerParse (value ident stop intSlice)
open ThorCallParse (tok has semi)
open ThorDuties

def name (ts : Tokens) : Option (Bytes × Tokens) := do
  let t::ts := ts | none
  guard (ident t.text)
  return (t.text,ts)

def eat (ts : Tokens) (words : List String) := words.foldlM (fun rest s => tok s rest) ts

def count (t : Token) : Option Nat := do
  let n ← value t
  guard (n > 0 && n ≤ 256)
  return n

structure Sig where
  fn : Bytes
  arg : Bytes
  dst : Bytes := []
  flag : Bytes := []
  status : Bytes := []
  table : Bool := false
  returns : Bool := false
  deriving Repr

def signature (ts : Tokens) : Option (Sig × Tokens) := do
  let (fn,ts) ← name ts
  let ts ← eat (← op 58 58 ts) ["proc","("]
  let (dst,ts) ← if has (ts.drop 2) "^" then do
    let (d,ts) ← name ts
    pure (d,← eat ts [":","^","[","]","int",","])
    else pure ([],ts)
  let (arg,ts) ← if has ts ")" then pure ([],ts) else name ts
  let table := !arg.isEmpty && has (ts.drop 3) "["
  let ts ← if arg.isEmpty then pure ts else do
    let ts ← tok ":" ts
    let ts ← if table then eat ts ["[","]"] else pure ts
    pure (← intSlice ts).2
  let (flag,ts) ← if has ts "," then do
    let (f,ts) ← name ts.tail
    pure (f,← eat ts [":","bool"])
    else pure ([],ts)
  let ts ← tok ")" ts
  let (out,returns,ts) ← if has ts "-" then do
    let ts ← op 45 62 ts
    if has ts "[" then pure ([],true,(← intSlice ts).2)
    else
      let (s,ts) ← name (← tok "(" ts)
      pure (s,false,← eat ts [":","bool",")"])
    else pure ([],false,ts)
  let names := [fn,arg,dst,flag,out].filter (!·.isEmpty)
  guard (names.eraseDups == names && flag.isEmpty == out.isEmpty &&
    (!table || (flag.isEmpty && !returns && dst.isEmpty)))
  return (⟨fn,arg,dst,flag,out,table,returns⟩,← tok "{" ts)

def truth (ts : Tokens) : Option (Bool × Tokens) := do
  if has ts "true" then return (true,ts.tail)
  return (false,← tok "false" ts)

def flagValue (n : Bytes) (b : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let neg := has ts "!"
  return (b != neg,← pop n (if neg then ts.tail else ts))

def response (s : Sig) (b : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← tok "return" ts
  truth ts <|> flagValue s.flag b ts

def deletion (arg : Bytes) (ts : Tokens) := do
  tok ")" (← pop arg (← eat ts ["delete","("]))

def boundary (ts : Tokens) := if has ts "}" then some ts else tok ";" ts

def touches (s : Sig) : Nat → Tokens → Option (List Access × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let load := has ts "_"
    if !load && !(ts.head?.any (·.text == s.arg) && has ts.tail "[") then return ([],ts)
    guard (!s.table)
    let ts ← if load then eat ts ["_","="] else pure ts
    let i::ts ← tok "[" (← pop s.arg ts) | none
    let ts ← tok "]" ts
    let (a,ts) ← if load then pure (Access.read (← value i),ts) else do
      let x::ts ← tok "=" ts | none
      pure (Access.write (← value i) (← value x),ts)
    let (more,ts) ← touches s fuel (← boundary ts)
    return (a::more,ts)

def terminal (s : Sig) (ts : Tokens) : Option (End × Tokens) := do
  if s.table then
    let (row,ts) ← name (← tok "for" ts)
    guard (row != s.arg)
    let ts ← tok "{" (← pop s.arg (← tok "in" ts))
    return (.rows,← tok "}" (semi (← deletion row ts)))
  if s.returns then
    let ts ← tok "return" ts
    if has ts "make" then
      let n::ts ← eat ts ["make","(","[","]","int",","] | none
      return (.fresh (← count n),← tok ")" ts)
    let ts ← pop s.arg ts
    if !has ts "[" then return (.header,ts)
    let lo ← if has ts.tail ":" then some 0 else value (← ts.tail.head?)
    return (.window lo,← eat (if has ts.tail ":" then ts.tail else ts.drop 2) [":","]"])
  if has ts "delete" || has ts "defer" then
    return (.free,← deletion s.arg (if has ts "defer" then ts.tail else ts))
  if ts.head?.any (·.text == s.dst) then
    return (.insert,← pop s.arg (← eat ts.tail ["^","="]))
  return (.keep,ts)

def outcome (s : Sig) (b : Bool) (ts : Tokens) : Option (Path × Tokens) := do
  let (ops,ts) ← touches s (ts.length+1) ts
  if s.flag.isEmpty then
    let (last,ts) ← terminal s ts
    return (⟨ops,last,none⟩,← tok "}" (semi ts))
  let (cond,ts) ← flagValue s.flag b (← tok "if" ts)
  let ts ← tok "{" ts
  if has ts "return" then
    let (a,ts) ← response s b ts
    let ts := semi (← tok "}" (semi ts))
    let (last,ts) ← terminal s ts
    let (z,ts) ← response s b (← tok ";" ts)
    return (⟨ops,if cond then .keep else last,some (if cond then a else z)⟩,← tok "}" (semi ts))
  let (last,ts) ← terminal s ts
  let (r,ts) ← response s b (semi (← tok "}" (semi ts)))
  return (⟨ops,if cond then last else .keep,some r⟩,← tok "}" (semi ts))

def condition (s : Sig) (ts : Tokens) : Option (Guard × Tokens) := do
  if !has ts "if" then return (.always,ts)
  let (v,ts) ← flagValue s.status true ts.tail
  return (.reply v,ts)

def permission (t : Token) : Option Permission := do
  if t.text == word "read" then return .read
  if t.text == word "write" then return .write
  if t.text == word "exclusive" then return .exclusive
  if t.text == word "take" then return .take
  if t.text == word "consume" then return .consume
  if t.text == word "drain" then return .drain
  none

def clauses (s : Sig) (ts : Tokens) : Option Claim := do
  let ts ← tok "." ts
  if s.arg.isEmpty then
    guard (s.returns && s.dst.isEmpty && (← tok "return_owned" ts).isEmpty)
    return { input := .absent, result := .owned }
  let p ← permission (← ts.head?)
  guard ((p == .drain) == s.table)
  let (g,ts) ← condition s (← tok ")" (← pop s.arg (← tok "(" ts.tail)))
  let result ← if !s.dst.isEmpty then do
    guard (!s.returns && p == .take)
    let ts ← pop s.dst (← eat ts [",",".","owns","("])
    let (h,ts) ← condition s (← tok ")" (← pop s.arg (← tok "," ts)))
    guard (g == h && ts.isEmpty)
    pure Result.slot
  else if s.returns then do
    let ts ← eat ts [",","."]
    if has ts "return_owned" && ts.tail.isEmpty then pure Result.owned
    else
      guard ((← tok ")" (← pop s.arg (← eat ts ["return_view","("]))).isEmpty)
      pure Result.view
  else do
    guard ts.isEmpty
    pure Result.unit
  return ⟨p,result,g⟩

structure Proc where
  sig : Sig
  decl : Decl
  change : Edit

def parse (ts : Tokens) : Option (Proc × Tokens) := do
  let start := (← ts.head?).pos
  let ts ← eat ts ["@","("]
  let attrs := ts.takeWhile (·.text != word "contract")
  let names := (attrs.zipIdx.filter fun (_,i) => i%2 == 0).map (·.1.text)
  guard (attrs.length == names.length * 2 && names.eraseDups == names &&
    names.all (fun n => ["private","no_alloc","unused"].any (word · == n)) &&
    (attrs.zipIdx.all fun (t,i) => i%2 == 0 || t.text == word ","))
  let ts ← eat (ts.drop attrs.length) ["contract","=","{"]
  let tags := ts.takeWhile (·.text != word "}")
  let tags := if tags.getLast?.any (·.text == word ",") then tags.dropLast else tags
  let ts ← tok "}" (ts.dropWhile (·.text != word "}"))
  let finish := stop (← ts.head?)
  let (s,ts) ← signature (semi (← tok ")" ts))
  let (a,rest) ← outcome s false ts
  let (b,other) ← outcome s true ts
  guard (rest == other)
  let paths := if s.flag.isEmpty then [a] else [a,b]
  let d : Decl := ⟨← clauses s tags,paths,names.contains (word "no_alloc"),names.contains (word "unused")⟩
  let keep := if names.contains (word "private") then word "@(private)" else []
  return (⟨s,d,⟨start,finish,keep⟩⟩,semi rest)

end ThorStaticParse
