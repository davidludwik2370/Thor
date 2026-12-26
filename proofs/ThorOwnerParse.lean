import ThorLifetime
import ThorCallInput

/- Only original Thor bytes enter this parser. A declaration is assigned
   a slot before lowering. Diagnostic numbers and allocator suffixes in
   emitted code are never consulted for binding, lengths or call edges. -/
namespace ThorOwnerParse
open ThorInput (word Bytes Token Tokens op pop digit scan)
open ThorCallParse (tok has semi nameOK)
open ThorLifetime (Cmd)

def ident (n : Bytes) :=
  nameOK n && !["make","delete","pure","clone","type_of","fmt","len","string",
    "context","transmute","f","append","new"].any (word · == n)

def value (t : Token) : Option Nat := do
  guard (!t.text.isEmpty && t.text.length ≤ 9 && t.text.all digit &&
    (t.text.length == 1 || t.text.head? != some 48))
  return t.text.foldl (fun n c => n*10+(c-48)) 0

def stop (t : Token) := t.pos + t.text.length

structure Wrapper where
  name : Bytes
  depth : Nat
  param : Token
  paramEnd : Nat
  fnStart : Nat
  afterOpen : Nat
  ret : Nat
  expr : Nat
  endExpr : Nat
  close : Nat
  deriving Repr

def headMain (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← op 58 58 (← tok "main" ts)
  let ts ← tok ")" (← tok "(" (← tok "proc" ts))
  return (stop (← ts.head?),← tok "{" ts)

def intSlice (ts : Tokens) := do
  let ts ← tok "]" (← tok "[" ts)
  return (stop (← ts.head?),← tok "int" ts)

-- Each forwarding body must resolve to a previously derived copy.
-- A named local is accepted only if this exact binding is returned.
def wrapper (prior : List Wrapper) (ts : Tokens) : Option (Wrapper × Tokens) := do
  let name::ts := ts | none
  guard (ident name.text && !prior.any (·.name == name.text))
  let ts ← op 58 58 ts
  let fnStart := (← ts.head?).pos
  let param::ts ← tok "(" (← tok "fn" ts) | none
  guard (ident param.text && param.text != name.text)
  let (paramEnd,ts) ← intSlice (← tok ":" ts)
  let (_,ts) ← intSlice (← op 45 62 (← tok ")" ts))
  let start := stop (← ts.head?)
  let ts ← tok "{" ts
  let direct := has ts "return"
  let first ← ts.head?
  let ts ← if direct then tok "return" ts else do
    guard (ident first.text && first.text != param.text && first.text != name.text)
    op 58 61 ts.tail
  let source ← ts.head?
  let (depth,ts) ← if has ts "pure" then do
    pure (0,← tok "clone" (← tok "." ts.tail))
  else do
    let parent ← prior.find? (·.name == source.text)
    guard (source.text != param.text && (direct || source.text != first.text))
    pure (parent.depth+1,ts.tail)
  let ts ← pop param.text (← tok "(" ts)
  let last := stop (← ts.head?)
  let ts ← tok ")" ts
  let (ret,expr,last,ts) ← if direct then pure (first.pos,source.pos,last,ts)
    else do
      let ts ← tok ";" ts
      let ret := (← ts.head?).pos
      let ts ← tok "return" ts
      let ref ← ts.head?
      pure (ret,ref.pos,stop ref,← pop first.text ts)
  let ts := semi ts
  let info : Wrapper := ⟨name.text,depth,param,paramEnd,fnStart,start,ret,expr,last,(← ts.head?).pos⟩
  return (info,semi (← tok "}" ts))

def wrappers : Nat → List Wrapper → Tokens → Option (List Wrapper × Tokens)
  | 0,_,_ => none
  | fuel+1,prior,ts => do
    if has ts "main" then return (prior.reverse,ts)
    let (w,ts) ← wrapper prior ts
    wrappers fuel (w::prior) ts

structure Scoped where
  name : Token
  tilde : Nat
  operatorEnd : Nat
  immutable : Bool
  last : Nat
  deriving Repr

structure Body where
  sizes : List (Bytes × Nat) := []
  scalars : List Bytes := []
  owners : List Scoped := []
  rev : List Cmd := []
  deriving Repr

def find (b : Body) (name : Bytes) : Option (Nat × Nat) := do
  let n ← b.sizes.lookup name
  return (b.sizes.length - 1 - b.sizes.findIdx (·.1 == name),n)

def bound (b : Body) (slot : Nat) (ts : Tokens) (n : Nat) : Option (Nat × Nat × Tokens) := do
  let lo ← if has ts ":" then some 0 else value (← ts.head?)
  let ts ← tok ":" (if has ts ":" then ts else ts.tail)
  let hi ← if has ts "]" then some n else value (← ts.head?)
  guard (slot < b.sizes.length && lo ≤ hi && hi ≤ n)
  return (lo,hi,← tok "]" (if has ts "]" then ts else ts.tail))

def declaration (fns : List Wrapper) (b : Body) (name : Token) (ts : Tokens) :
    Option (Body × Tokens) := do
  let slot := b.sizes.length
  let isScoped := has ts "~"
  let tilde := (← ts.head?).pos
  let ts := if isScoped then ts.tail else ts
  let immutable := has ts.tail ">"
  let lastOp := stop (← ts.tail.head?)
  let ts ← op 58 (if immutable then 62 else 61) ts
  let src ← ts.head?
  let discard := name.text == word "_"
  guard (discard || (ident name.text && !b.scalars.contains name.text &&
    !(b.sizes.lookup name.text).isSome && !fns.any (·.name == name.text)))
  if has ts "make" || fns.any (·.name == src.text) then
    guard (!discard && (isScoped || !immutable))
    let ts ← tok "(" ts.tail
    let (n,action,ts) ← if src.text == word "make" then do
      let (_,ts) ← intSlice ts
      let count::ts ← tok "," ts | none
      let n ← value count
      guard (0 < n && n ≤ 256)
      pure (n,Cmd.make slot 0 (List.replicate n 0),ts)
    else do
      let f ← fns.find? (·.name == src.text)
      let (fromSlot,n) ← find b (← ts.head?).text
      pure (n,Cmd.copy slot fromSlot 0 f.depth,ts.tail)
    let desc : Scoped := ⟨name,tilde,lastOp,immutable,stop (← ts.head?)⟩
    let rev := action::b.rev
    let rev := if immutable then Cmd.freeze slot::rev else rev
    let rev := if isScoped then Cmd.later slot 0::rev else rev
    let owners := if isScoped then desc::b.owners else b.owners
    return ({b with rev,owners,sizes := (name.text,n)::b.sizes},← tok ")" ts)
  guard (!isScoped && !immutable && !discard)
  let (base,n) ← find b src.text
  let ts ← tok "[" ts.tail
  if has ts ":" || has ts.tail ":" then
    let (lo,hi,ts) ← bound b base ts n
    return ({b with sizes := (name.text,hi-lo)::b.sizes, rev := .slice slot base lo hi true :: b.rev},ts)
  let i ← value (← ts.head?)
  return ({b with scalars := name.text::b.scalars,rev := .read base i::b.rev},← tok "]" ts.tail)

def statement (fns : List Wrapper) (b : Body) (ts : Tokens) : Option (Body × Tokens) := do
  let name::ts := ts | none
  if name.text == word "_" then
    let src::ts ← tok "=" ts | none
    if b.scalars.contains src.text then return (b,ts)
    let (slot,_) ← find b src.text
    let n::ts ← tok "[" ts | none
    return ({b with rev := .read slot (← value n)::b.rev},← tok "]" ts)
  let later := name.text == word "defer"
  if later || name.text == word "delete" then
    let ts ← if later then tok "delete" ts else some ts
    let src::ts ← tok "(" ts | none
    let (slot,_) ← find b src.text
    let cmd := if later then Cmd.later slot 0 else Cmd.release slot 0
    return ({b with rev := cmd::b.rev},← tok ")" ts)
  if has ts "[" then
    let (slot,_) ← find b name.text
    let i ← value (← ts.tail.head?)
    let x::ts ← tok "=" (← tok "]" ts.tail.tail) | none
    return ({b with rev := .write slot i (← value x)::b.rev},ts)
  declaration fns b name ts

def body (fns : List Wrapper) : Nat → Body → Tokens → Option Body
  | 0,_,_ => none
  | n+1,b,ts => do
    if has ts "}" then
      guard ((semi ts.tail).isEmpty)
      return b
    let (b,ts) ← statement fns b ts
    body fns n b (← if has ts "}" then some ts else tok ";" ts)

structure Format where
  name : Bytes
  number : Nat
  insertAt : Nat
  call : Nat
  beginArg : Nat
  endArg : Nat
  after : Nat
  deriving Repr

def formatted (ts : Tokens) : Option Format := do
  let (ins,ts) ← headMain ts
  let name::ts := ts | none
  guard (ident name.text)
  let n::ts ← op 58 61 ts | none
  let start::ts ← tok ";" ts | none
  guard (start.text == word "fmt")
  -- The shared scanner keeps the prefix, quotes and interpolation in one token.
  let f::ts ← tok "(" (← tok "println" (← tok "." ts)) | none
  guard (f.text == word "f\"{" ++ name.text ++ word "}\"")
  let last := stop (← ts.head?)
  let ts ← tok ")" ts
  guard ((semi (← tok "}" (semi ts))).isEmpty)
  return ⟨name.text,← value n,ins,start.pos,f.pos,stop f,last⟩

inductive Plan where
  | owners (fns : List Wrapper) (main : Body)
  | fmt (q : Format)
  deriving Repr

def read (src : Bytes) : Option Plan := do
  let ts ← tok ";" (← tok "main" (← tok "package" (← scan src 0 [] [])))
  if has ts "import" && has ts.tail "\"core:fmt\"" then
    return .fmt (← formatted (← tok ";" ts.tail.tail))
  let imports := has ts "import"
  let ts ← if imports then tok ";" (← tok "\"thor:pure\"" ts.tail) else some ts
  let (fns,ts) ← wrappers (ts.length+1) [] ts
  guard (imports == !fns.isEmpty)
  let (_,ts) ← headMain ts
  let b ← body fns (ts.length+1) {} ts
  guard (!b.owners.isEmpty || !fns.isEmpty)
  return .owners fns b

def commands : Plan → List Cmd
  | .owners _ b => b.rev.reverse
  | .fmt q => ThorLifetime.argument true false 0 0 ((ThorInput.decimal q.number).map Int.ofNat)

end ThorOwnerParse
