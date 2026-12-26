import RustCrateInputs

/- Independent static fragment. The source tree supplies names and
   literal expressions. All resolutions and type checks happen later. -/
namespace Independent.RustStatic
open Cargo (Bytes Files)
open RustItems (Source)
set_option autoImplicit false

abbrev Names := List String
abbrev Words := List String

-- Adjacent punctuation is a lexical condition. The module scanner
-- alone also sees two colons in ': :'. Replay the joint tokens against
-- the complete bytes so that trivia cannot turn that into a path.
private def joinTokens : Words → Words
  | "-" :: ">" :: xs => "->" :: joinTokens xs
  | ":" :: ":" :: xs => "::" :: joinTokens xs
  | x :: xs => x :: joinTokens xs
  | [] => []

def spelling (bs : Bytes) : Option Words := do
  guard (bs.all (· < 128))
  let ts := joinTokens (← RustItems.tokens bs)
  let rest ← ts.foldlM RustSegment.piece bs
  guard (RustSegment.trivia rest).isEmpty
  return ts

def ident (s : String) :=
  RustSegment.localName s && !["std","core","bool","i32","gen"].contains s

-- Literal --cfg feature="..." in the source and the rustc request.
def feature (s : String) : Option String := do
  let name ← Cargo.Inputs.literal s
  guard (name.toList.all fun c => c.isAlphanum || c == '-' || c == '_')
  return name

inductive Guard where
  | always
  | enabled (name : String) (positive : Bool)
  deriving BEq, Repr, DecidableEq

def Guard.active (features : Names) : Guard → Bool
  | .always => true
  | .enabled name pos => features.contains name == pos

def selection : Words → Option (Guard × Words)
  | "#" :: "[" :: "cfg" :: "(" :: "feature" :: "=" :: s :: ")" :: "]" :: rest => do
    return (.enabled (← feature s) true,rest)
  | "#" :: "[" :: "cfg" :: "(" :: "not" :: "(" :: "feature" :: "=" :: s :: ")" :: ")" :: "]" :: rest => do
    return (.enabled (← feature s) false,rest)
  | "#" :: _ => none
  | ts => some (.always,ts)

inductive Ty where
  | unit | boolean | int32
  deriving BEq, Repr, DecidableEq

inductive Atom where
  | unit
  | truth (b : Bool)
  | number (v : Nat)
  | call (path : Names)
  deriving BEq, Repr, DecidableEq

-- No inference of integer type or implied conversion of an overflow.
def atom : Words → Option Atom
  | ["(",")"] => some .unit
  | ["true"] => some (.truth true)
  | ["false"] => some (.truth false)
  | [literal] => do
    -- String.toNat? cannot reduce inside the kernel here. Accumulate
    -- decimal digits directly and require the original canonical spelling.
    let n ← (literal.dropEnd 3).toString.toList.foldlM (fun acc digit => do
      guard digit.isDigit
      let next := acc * 10 + (digit.toNat - '0'.toNat)
      guard (next < 2147483648)
      return next) 0
    guard (literal == toString n ++ "i32")
    return .number n
  | xs => do
    guard (xs.reverse.take 2 == [")","("])
    let path ← ((xs.take (xs.length - 2)).splitOn "::").mapM fun part => do
      let [name] := part | none
      guard (ident name)
      return name
    guard (!path.isEmpty)
    return .call path

inductive End where
  | value | discard | exit
  deriving BEq, Repr, DecidableEq

structure Body where
  term : Atom
  finish : End
  deriving BEq, Repr, DecidableEq

def expression : Words → Option Body
  | [] | ["return",";"] => some ⟨.unit,.value⟩
  | "return" :: more => do
    guard (more.getLast? == some ";")
    return ⟨← atom more.dropLast,.value⟩
  | "std" :: "::" :: "process" :: "::" :: "exit" :: "(" :: rest => do
    let inner := if rest.getLast? == some ";" then rest.dropLast else rest
    guard (inner.getLast? == some ")")
    return ⟨← atom inner.dropLast,.exit⟩
  | xs => do
    if xs.getLast? == some ";" then return ⟨← atom xs.dropLast,.discard⟩
    return ⟨← atom xs,.value⟩

structure Function where
  name : String
  exported : Bool
  condition : Guard
  result : Ty
  body : Body
  deriving BEq, Repr, DecidableEq

def resultType : Words → Option Ty
  | [] | ["->","(",")"] => some .unit
  | ["->","bool"] => some .boolean
  | ["->","i32"] => some .int32
  | _ => none

def visibility : Words → Bool × Words
  | "pub" :: rest => (true,rest)
  | ts => (false,ts)

def function (header body : Words) : Option Function := do
  let (cond,decl) ← selection header
  let (vis,tail) := visibility decl
  let "fn" :: name :: "(" :: ")" :: result := tail | none
  guard (ident name)
  return ⟨name,vis,cond,← resultType result,← expression body⟩

structure Module where
  path : Names
  children : List (String × Bool)
  functions : List Function
  deriving BEq, Repr, DecidableEq

-- In this grammar only a function introduces braces. A header can
-- be preceded by any number of out-of-line module declarations.
private def child (ts : Words) : Option (String × Bool) := do
  let (vis,tail) := visibility ts
  let ["mod",name] := tail | none
  guard (ident name)
  return (name,vis)

-- Recover syntax before deciding which declarations are active.
def declarations (bs : Bytes) : Option (List (String × Bool) × List Function) := do
  let ts ← spelling bs
  let chunks := ts.splitOn "}"
  let mut children := []
  let mut functions := []
  for chunk in chunks.dropLast do
    let [head,body] := chunk.splitOn "{" | none
    let hs := head.splitOn ";"
    children := children ++ (← hs.dropLast.mapM child)
    let item ← function (← hs.getLast?) body
    functions := item :: functions
  let ending := (← chunks.getLast?).splitOn ";"
  guard (ending.getLast? == some [])
  children := children ++ (← ending.dropLast.mapM child)
  return (children,functions.reverse)

def items (features : Names) (src : Source) : Option Module := do
  let (children,functions) ← declarations src.content
  guard (children.map (fun e => src.location.names ++ [e.1]) == src.children.map (·.names))
  return ⟨src.location.names,children,functions.filter (·.condition.active features)⟩

end Independent.RustStatic
