import P3NumberRuntime
import P3Constants
import P3Extension

/- Non-cryptographic value hashing. Source bytes, the selected algorithm
   and the seed determine the result, independent of the field addresses
   or of how the implementation chunks the input. -/
namespace Production.Standard.ValueHash
open PartC Calls
open ThorInput (Bytes)
set_option autoImplicit false

abbrev Word := BitVec 64

def step (state : Word) (byte : Nat) := (state ^^^ BitVec.ofNat 64 byte) * 1099511628211

def initial (seed : Word) : Word := 14695981039346656037 ^^^ seed

def digest (bytes : Bytes) (seed : Word) : Word := bytes.foldl step (initial seed)

theorem chunks (a b : Bytes) (seed : Word) :
    digest (a ++ b) seed = b.foldl step (digest a seed) := by
  exact List.foldl_append

def decimal (n : Node) (limit : Nat) : Option Nat := do
  guard (n.body.isEmpty && (n.text.length == 1 || n.text.toList.head? != some '0'))
  let v ← Numbers.magnitude n.text.toList
  guard (v < limit)
  return v

def bytesOf : List Node → Option Bytes
  | [s] => do return (← Constants.literal s.text).bytes
  | [dims,ty,body] => do
    guard (dims.text == "[" && dims.body.isEmpty && ty.text == "u8" && body.text == "{")
    (arguments body.body).mapM fun xs => do
      let [x] := xs | none
      decimal x 256
  | _ => none

-- Omission of the algorithm means XXH3_64. A partial reader must
-- delegate that case rather than interpreting it as FNV64a.
def params (xs : List Node) : Option (Bytes × Word) := do
  let value::arg::others := arguments xs | none
  let raw ← bytesOf value
  let positional := arg.map Node.text == [".","FNV64a"]
  guard (positional || arg.map Node.text == ["algorithm","=",".","FNV64a"])
  match others with
  | [] => return (raw,0)
  | [[n]] =>
    guard positional
    return (raw,BitVec.ofNat 64 (← decimal n (2^64)))
  | [[name,eq,n]] =>
    guard (name.text == "seed" && eq.text == "=")
    return (raw,BitVec.ofNat 64 (← decimal n (2^64)))
  | _ => none

structure Env where
  aliasName : Option String := none
  words : List (String × Word) := []
  successful : List String := []
  usedAlias : Bool := false
  printed : Bool := false

def available (e : Env) (n : Node) :=
  Workers.identifier n && n.text != "basic" && some n.text != e.aliasName &&
    !e.successful.contains n.text && (e.words.lookup n.text).isNone

def call (e : Env) (checked : Bool) (xs : List Node) : Option (Word × Env) := do
  let [qual,dot,m,args] := xs | none
  let direct := some qual.text == e.aliasName
  guard ((direct || qual.text == "basic") && dot.text == "." &&
    m.text == (if checked then "try_hash" else "hash") && args.text == "(")
  let (bytes,seed) ← params args.body
  return (digest bytes seed,{e with usedAlias := e.usedAlias || direct})

def printable (e : Env) (xs : List Node) : Option (String × Env) := do
  if let [x] := xs then return (toString (← e.words.lookup x.text).toNat,e)
  if let [err,eq,dot,ok] := xs then
    if e.successful.contains err.text && [eq.text,dot.text,ok.text] == ["==",".","None"] then
      return ("true",e)
  let (value,next) ← call e false xs
  return (toString value.toNat,next)

abbrev Lines := List (Site × String)

def row (e : Env) (ns : List Node) : Option (Lines × Env) := do
  if let [q,d,f,args] := ns then
    if [q.text,d.text,f.text,args.text] == ["basic",".","print","("] then
      let inputs := arguments args.body
      guard (!inputs.isEmpty)
      let (values,next) ← inputs.foldlM (fun (texts,env) x => do
        let (text,out) ← printable env x
        pure (text::texts,out)) ([],e)
      return ([(span q.site args.site,String.intercalate " " values.reverse ++ "\n")],
        {next with printed := true})
  let name::separator::tail := ns | none
  guard (available e name)
  let (status,rest) ← if separator.text == "," then do
      let err::more := tail | none
      guard (available e err && err.text != name.text)
      pure (some err.text,more)
    else pure (none,separator::tail)
  let colon::op::rhs := rest | none
  guard (colon.text == ":" && ["=",">"].contains op.text)
  let (v,next) ← call e status.isSome rhs
  return ([],{next with
    words := (name.text,v)::next.words
    successful := status.toList ++ next.successful})

def raw (path : String) (input : Bytes) : Option Lines := do
  let pkg::basic::rest := Workers.lines (← tokens path input) | none
  guard (pkg.map Node.text == ["package","main"] &&
    basic.map Node.text == ["import","\"thor:basic\""])
  let (aliasName,decl) ← match rest with
    | [decl] => pure (none,decl)
    | [[imp,qual,loc],decl] => do
      guard (imp.text == "import" && available {} qual && loc.text == "\"thor:hash\"")
      pure (some qual.text,decl)
    | _ => none
  let (entry,[],body) ← Workers.procDecl decl | none
  guard (entry.text == "main")
  let (reversed,last) ← body.foldlM (fun (lines,env) step => do
    let (out,next) ← row env step
    pure (out ++ lines,next)) (([],{aliasName := aliasName}) : Lines × Env)
  guard (last.printed && last.usedAlias == aliasName.isSome)
  return reversed.reverse

def recognize (p : Platform) (i : Origins.Prepared) : Option Lines := do
  guard (Reference.plain p i.command)
  let [e] := i.entries | none
  guard (e.name == "main.thor")
  let c := Packages.context p i
  guard (c.lib.installed.isSome && c.roots.lookup "thor" == c.lib.installed)
  raw (Origins.key e.dir e.name) e.raw

end Production.Standard.ValueHash
