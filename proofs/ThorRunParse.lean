import ThorReuse
import ThorStaticParse

/- Read a closed #run program directly from Thor bytes. Record the source
   of calls and guards, never a value or activity bit from the compiler. -/
namespace ThorRunParse
open ThorInput (Bytes Token Tokens Edit word decimal scan op pop)
open ThorStaticParse (eat name count)
open ThorOwnerParse (stop value headMain)
open ThorCallParse (tok has semi)
open ThorFresh

def literal (ts : Tokens) : Option (Nat × Tokens) := do
  let t::ts := ts | none
  return (← value t,ts)

-- Product before sum. The only repeated factor is a simple bound argument.
def formula (arg : Bytes) (ts : Tokens) : Option (List Step × Tokens) := do
  let ts ← pop arg ts
  let (ops,ts) ← if has ts "*" then do
    if let some rest := pop arg ts.tail then pure ([Step.square],rest)
    else
      let (k,r) ← literal ts.tail
      pure ([Step.mul k],r)
    else pure ([],ts)
  if !has ts "+" then return (ops,ts)
  let (k,ts) ← literal ts.tail
  return (ops ++ [.add k],ts)

def index (ts : Tokens) (n : Nat) := eat ts ["[",toString n,"]"]

def allocated (arg : Bytes) (nested : Bool) (ts : Tokens) :
    Option (List (List Step) × Tokens) := do
  let (a,ts) ← name ts
  guard (a != arg)
  let ty := (if nested then ["[","]"] else []) ++ ["[","]","int",","]
  let n::ts ← eat (← op 58 61 ts) (["make","("] ++ ty) | none
  let k ← count n
  let mut rest ← eat ts [")",";"]
  let mut terms := []
  for i in [:k] do
    let mut lhs ← index (← pop a rest) i
    if nested then
      let r ← eat lhs ["=","make","(","[","]","int",",","1",")",";"]
      lhs ← index (← index (← pop a r) i) 0
    let (e,ts) ← formula arg (← tok "=" lhs)
    terms := e :: terms
    rest ← tok ";" ts
  return (terms.reverse,← pop a (← tok "return" rest))

def body (arg : Bytes) (ts : Tokens) : Option (Body × Tokens) := do
  if has ts "int" then
    let ts ← eat ts ["int","{"]
    let trap := has ts "if"
    let ts ← if trap then do
      let ts ← op 61 61 (← pop arg ts.tail)
      let msg::ts ← eat ts ["0","{","panic","("] | none
      guard (msg.text.head? == some 34)
      pure (← tok ";" (← tok "}" (semi (← tok ")" ts))))
      else pure ts
    let (e,r) ← formula arg (← tok "return" ts)
    return (⟨.scalar,[e],trap⟩,r)
  let ts ← tok "[" ts
  if has ts "]" then
    let nested := has ts.tail "["
    let ty := (if nested then ["[","]"] else []) ++ ["int","{"]
    let (fields,r) ← allocated arg nested (← eat ts.tail ty)
    return (⟨if nested then .rows else .slice,fields,false⟩,r)
  let n::ts := ts | none
  let k ← count n
  let mut rest ← eat ts ["]","int","{","return","[",toString k,"]","int","{"]
  let mut fields := []
  for i in [:k] do
    let item ← if i == 0 then some rest else tok "," rest
    let (e,ts) ← formula arg item
    fields := e::fields
    rest := ts
  return (⟨.array,fields.reverse,false⟩,← tok "}" rest)

structure Definition where
  procName : Bytes
  arg : Bytes
  fn : Bool
  key : Nat
  brace : Nat
  body : Body

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let (f,ts) ← name ts
  let k::ts ← op 58 58 ts | none
  guard (k.text == word "proc" || k.text == word "fn")
  let (arg,ts) ← name (← tok "(" ts)
  guard (arg != f)
  let ts ← op 45 62 (← eat ts [":","int",")"])
  let brace ← ts.find? (·.text == [123])
  let (b,ts) ← body arg ts
  let fn := k.text == word "fn"
  guard (!fn || (b.shape == .scalar && !b.trapZero))
  return (⟨f,arg,fn,k.pos,brace.pos+1,b⟩,← tok ";" (← tok "}" (semi ts)))

def marker (ts : Tokens) (s : String) :=
  match ts with
  | a::b::_ => a.text == [35] && b.pos == a.pos+1 && b.text == word s
  | _ => false

def leaf (qualifier f : Bytes) (ts : Tokens) : Option (Site × Tokens) := do
  let start := (← ts.head?).pos
  let explicit := marker ts "run"
  let barrier := marker ts "runtime"
  let ts := if explicit || barrier then ts.drop 2 else ts
  let first := (← ts.head?).pos
  let ts ← if qualifier.isEmpty then some ts else tok "." (← pop qualifier ts)
  let (x,ts) ← literal (← tok "(" (← pop f ts))
  let t::r := ts | none
  guard (t.text == [41])
  return (⟨x,explicit,barrier,start,first,t.pos+1⟩,r)

def selectArm (debug : Bool) (n : Nat) (ts : Tokens) : Option (Selector × Tokens) := do
  if debug then
    guard (has ts "true" || has ts "false")
    return (.debug (has ts "true"),ts.tail)
  let (k,r) ← literal ts
  let mut rest := r
  let mut ks := [k]
  for _ in [:r.length] do
    if !has rest "," then break
    let (next,ts) ← literal rest.tail
    guard (!ks.contains next)
    ks := next :: ks
    rest := ts
  return (.literal n ks.reverse,rest)

-- One tested arm and one fallback at each depth, in either source order.
def branches (qualifier f : Bytes) : Nat → Tokens → Option (Branch × Nat × Tokens)
  | 0, _ => none
  | fuel+1, ts => do
    if !marker ts "switch" then
      let (s,r) ← leaf qualifier f ts
      return (.call s,s.stop,r)
    let pos := (← ts.head?).pos
    let ts := ts.drop 2
    let debug := has ts "ODIN_DEBUG"
    let (n,ts) ← if debug then some (0,ts.tail) else literal ts
    let ts ← eat ts ["{","case"]
    let first := has ts ":"
    let (sel,ts) ← if first then some (Selector.literal 0 [],ts) else selectArm debug n ts
    let (a,_,ts) ← branches qualifier f fuel (← tok ":" ts)
    let r ← eat ts [";","case"]
    let (sel,r) ← if first then selectArm debug n r else some (sel,r)
    let (b,_,r) ← branches qualifier f fuel (← tok ":" r)
    let c::r := semi r | none
    guard (c.text == [125])
    return (.choose pos sel (if first then b else a) (if first then a else b),c.pos+1,r)

structure Plan where
  defn : Definition
  main : Nat
  start : Nat
  stop : Nat
  job : Job

def caller (qualifier : Bytes) (d : Definition) (ts : Tokens) : Option Plan := do
  let (brace,ts) ← headMain ts
  let (v,ts) ← name ts
  guard (v != d.procName && v != qualifier)
  let constant := (op 58 58 ts).isSome
  let ts ← op 58 (if constant then 58 else 61) ts
  let start := (← ts.head?).pos
  let (e,last,ts) ← branches qualifier d.procName ts.length ts
  let ts ← tok ";" ts
  let ts ← if has ts "delete" then do
    guard (d.body.shape == .slice)
    pure (← tok ")" (← pop v (← eat ts ["delete","("])))
    else pop v (← eat ts ["_","="])
  guard (semi (← tok "}" (semi ts))).isEmpty
  -- Owned results use an explicit execution site. No unspecified
  -- materialization permission for ordinary procedure calls.
  if d.body.shape != .scalar then
    let .call s := e | none
    guard (s.explicit && !constant)
  return ⟨d,brace,start,last,⟨d.body,d.fn,constant,e⟩⟩

def read (src : Bytes) : Option Plan := do
  let (d,ts) ← definition (← eat (← scan src 0 [] []) ["package","main",";"])
  caller [] d ts

end ThorRunParse
