import ThorStatic
import ThorStaticParse

/- One resolved call in main. Both status continuations must parse. Only
   the taken one runs. No outcome or cleanup list comes from the producer. -/
namespace ThorCaller
open ThorInput (Token Tokens Bytes word pop op)
open ThorOwnerParse (Body value ident intSlice statement find)
open ThorCallParse (tok has semi)
open ThorStaticParse
open ThorStatic ThorDuties ThorLifetime

def available (b : Body) (id : Bytes) :=
  !b.scalars.contains id && (b.sizes.lookup id).isNone

def more (b : Body) (ts : Tokens) : Option (Body × Tokens) := do
  let (b,rest) ← statement [] b ts
  guard b.owners.isEmpty
  return (b,← boundary rest)

def block : Nat → Body → Tokens → Option (Body × Tokens)
  | 0,_,_ => none
  | n+1,b,ts => do
    if has ts "}" then return (b,ts.tail)
    let (b,ts) ← more b ts
    block n b ts

def beforeCall (s : Sig) : Nat → Body → Tokens → Option (Body × Tokens)
  | 0,_,_ => none
  | n+1,b,ts => do
    guard (available b s.fn)
    let call := if s.returns || !s.status.isEmpty then ts.drop 3 else ts
    if has ts "}" || call.head?.any (·.text == s.fn) then return (b,ts)
    let (b,ts) ← more b ts
    beforeCall s n b ts

def conditional (b : Body) (status : Bytes) (yes : Bool) (ts : Tokens) : Option (List Cmd) := do
  let (select,ts) ← flagValue status yes (← tok "if" ts)
  let (a,ts) ← block (ts.length+1) {b with rev := []} (← tok "{" ts)
  let (z,ts) ← if has ts "else" then block (ts.length+1) {b with rev := []} (← tok "{" ts.tail)
    else pure ({b with rev := []},ts)
  guard ((semi (← tok "}" (semi ts))).isEmpty)
  return (if select then a else z).rev.reverse

-- When exclusive input yields a view, only access the result until its
-- last use. New aliases in this interval need a larger loan analysis.
def useSlot : Cmd → Option Nat
  | .write x .. | .read x .. | .release x .. | .later x .. => some x
  | _ => none

def borrows (afterCall : List Cmd) (arg dst : Nat) :=
  (afterCall.dropWhile (fun op => useSlot op != some arg)).all (fun op => useSlot op != some dst)

theorem last_use {rest arg dst} (ok : borrows rest arg dst = true)
    (op) (mem : op ∈ rest.dropWhile (fun op => useSlot op != some arg)) :
    useSlot op ≠ some dst := by
  simp [borrows] at ok
  exact ok _ mem

def direct (p : Proc) (ts : Tokens) : Option Program := do
  let s := p.sig
  let (dst,ts) ← if s.dst.isEmpty then pure ([],ts) else do
    let (x,ts) ← name ts
    guard (x != s.fn)
    pure (x,← eat ts [":","[","]","int",";"])
  let init : Body := {scalars := if dst.isEmpty then [] else [dst]}
  let (b,ts) ← beforeCall s (ts.length+1) init ts
  if has ts "}" then
    guard (dst.isEmpty && (semi ts.tail).isEmpty)
    return {decl := some p.decl,plain := b.rev.reverse}
  let (out,ts) ← if s.returns || !s.status.isEmpty then do
    let (id,ts) ← name ts
    guard (id != s.fn && available b id)
    pure (id,← op 58 61 ts)
    else pure ([],ts)
  let ts ← tok "(" (← pop s.fn ts)
  let ts ← if dst.isEmpty then pure ts else tok "," (← pop dst (← tok "&" ts))
  let (arg,len,ts) ← if s.arg.isEmpty then pure (0,0,ts) else do
    let (arg,n) ← find b (← ts.head?).text
    pure (arg,n,ts.tail)
  let (choice,ts) ← if s.flag.isEmpty then pure (0,ts) else do
    let (v,ts) ← truth (← tok "," ts)
    pure (v.toNat,ts)
  let ts ← boundary (← tok ")" ts)
  let path ← p.decl.paths[choice]?
  let sz := match path.last with | .fresh n => n | .window n => len-n | _ => len
  let toSlot := b.sizes.length
  let binding := if s.returns then out else dst
  let sizes := if binding.isEmpty then b.sizes else (binding,sz)::b.sizes
  let post : Body := { sizes,scalars := if s.status.isEmpty then b.scalars else out::b.scalars }
  let tail ← if let some yes := path.reply then conditional post out yes ts
    else do
      let (post,rest) ← block (ts.length+1) post ts
      guard (semi rest).isEmpty
      pure post.rev.reverse
  let unique := p.decl.claim.input == .exclusive && p.decl.claim.result == .view
  if unique then
    guard (b.rev.all (fun op => match op with | .slice .. => false | _ => true) &&
      tail.all (fun op => (useSlot op).isSome))
  let f : Frame := ⟨b.rev.reverse,arg,toSlot,len,[],tail,unique && !borrows tail arg toSlot⟩
  return {decl := some p.decl,invocation := some ⟨choice,f⟩}

-- Allocation and drain loops both range over the full outer table.
-- Separate logical slots for rows preserve release identity and order.
def table (p : Proc) (ts : Tokens) : Option Program := do
  let (outer,ts) ← name ts
  guard (outer != p.sig.fn)
  let n::ts ← eat (← op 58 61 ts) ["make","(","[","]","[","]","int",","] | none
  let n ← count n
  let (i,ts) ← name (← eat ts [")",";","for"])
  guard (i != outer)
  let ts ← op 46 46 (← eat ts ["in","0"])
  let ts ← pop outer (← eat ts ["<","len","("])
  let ts ← pop outer (← eat ts [")","{"])
  let m::ts ← eat (← pop i (← tok "[" ts)) ["]","=","make","(","[","]","int",","] | none
  let m ← count m
  let ts ← pop p.sig.fn (← eat (semi (← tok ")" ts)) ["}",";"])
  let ts ← tok ")" (← pop outer (← tok "(" ts))
  let ts ← deletion outer (← tok ";" ts)
  guard (semi (← tok "}" (semi ts))).isEmpty
  let slots := (List.range n).map (·+1)
  let prior := Cmd.make 0 0 (List.replicate n 0) ::
    slots.map (fun j => Cmd.make j 0 (List.replicate m 0))
  let f : Frame := ⟨prior,0,n+1,n,slots,[.release 0 0],false⟩
  return {decl := some p.decl,invocation := some ⟨0,f⟩}

end ThorCaller
