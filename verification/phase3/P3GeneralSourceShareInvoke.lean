import P3GeneralSourceShareState

namespace Production.Standard.General.Source.Raw.Sharing
open PartC (Site Ref)
open Resolved.Core
open Tickets (Handle)
set_option autoImplicit false

def guardAt (p : Site) (f : Family) (h : Handle) (write : Bool) (msg : String) :
    Action Tickets.Cell := do
  match access (← get) f h write with
  | some c => return c
  | none => stop p msg

def pointer (r : Ref) : Item := .data (.record (Slot.pointerImage r))

def nullSource : Item → Bool
  | .data (.record v) => v == ⟨Types.pointerWord.layout.identity,List.replicate 8 0,[]⟩
  | _ => false

def sourceRef (p : Site) (x : Item) : Action Ref := do
  let .data (.record v) := x | return ← missing
  if nullSource x then
    return ← stop p "shared copy needs a live source"
  let [(0,r)] := v.references | return ← missing
  if v != Slot.pointerImage r then return ← missing
  return r

-- Re-evaluate no argument during dispatch. Reading the guard requires
-- a live ticket even if the last strong owner has already been closed.
def perform (io : Support) (p : Site) (call : Call) (args : List Datum) :
    Action (Option Datum) := do
  let f := call.family
  let strong := fun h => some (Datum.token f .strong h)
  match call.op,args with
  | .create,[.ordinary v] =>
    let rep ← require (Body.reprOf f.base)
    let image ← require (Scalars.image rep v)
    return strong (← newCell io p f none image)
  | .issue _ k,[.token _ _ h] =>
    return some (.token f k (← issue io p f h k))
  | .valid _,[.token _ _ h] =>
    let pool := (← get).pool f
    let yes := (h.bind pool.cell).any (fun c => c.shape == f.shape)
    return some (.ordinary (.data (.flag yes)))
  | .get _,[.token _ _ h] =>
    let c ← guardAt p f h false "shared.get needs a live read or write guard"
    let rep ← require (Body.reprOf f.base)
    let image ← raw (c.view false)
    return some (.ordinary (← require (Scalars.recover rep image)))
  | .set,[.token _ _ h,.ordinary v] =>
    let c ← guardAt p f h true "shared.set needs a live write guard"
    let rep ← require (Body.reprOf f.base)
    put (c.view true) (← require (Scalars.image rep v))
    return none
  | .release _,[.token _ _ h] =>
    close io p f.base f.depth h
    return none
  | .parent,[.token _ _ h] =>
    let some owned ← issue io p f h .strong | return some (.token f.parent .strong none)
    let a ← newCell io p f.parent (some owned) (Graph.pointer owned.generation)
    return some (.token f.parent .strong a)
  | .child _,[.token _ _ h] =>
    let some c := access (← get) f.parent h false | return strong none
    let some owned := c.child | return ← missing
    let owner ← require (reference (← raw (c.view false)))
    if owner != owned.generation then return ← missing
    return strong (← issue io p f c.child .strong)
  | .createCopy,[.ordinary v] =>
    let r ← memory p (io.clone f.base (← sourceRef p v))
    return strong (← newCell io p f none (Graph.pointer r))
  | .snapshot _,[.token _ _ h] =>
    let c ← guardAt p f h false "shared.snapshot needs a live guard"
    let r ← require (reference (← raw (c.view false)))
    return some (.ordinary (pointer (← memory p (io.clone f.base r))))
  | .freeSnapshot,[.ordinary v] =>
    if nullSource v then return none
    memory p (io.release f.base (← sourceRef p v))
    return none
  | .copySlice _,[.token _ _ h] =>
    let c ← guardAt p f h false "shared.copy_slice needs a live guard"
    let r ← require (reference (← raw (c.view false)))
    return some (.ordinary (← memory p (io.slice f.base r)))
  | .replaceCopy,[.token _ _ h,.ordinary v] =>
    let c ← guardAt p f h true "shared.replace_copy needs a live writer"
    let replacement ← memory p (io.clone f.base (← sourceRef p v))
    let previous ← require (reference (← raw (c.view false)))
    put (c.view true) (Graph.pointer replacement)
    memory p (io.release f.base previous)
    return none
  | _,_ => missing

-- Values on the operand stack are consumed once. Positions are a
-- permutation from the call site, not the order in which terms run.
def invoke (io : Support) (p : Site) (call : Call) (positions : List Nat)
    (stack : List Datum) : Action (List Datum) := do
  let vs ← require (Service.arrange positions (stack.take positions.length).reverse)
  if vs.length != call.inputs.length ||
      !(call.inputs.zip vs).all (fun (ty,v) => v.fits ty) then return ← missing
  let out ← perform io p call vs
  return out.toList ++ stack.drop positions.length

variable {c : Body.Context}

-- The evaluator of an ordinary expression receives its actual
-- context-checked piece. It may access locals and run other services.
abbrev Evaluate (c : Body.Context) := Site → Ground → Body.Piece c → Action Item

def step (io : Support) (run : Evaluate c) (stack : List Datum) :
    Step c → Action (List Datum)
  | .localValue k ty => do
    let v ← require ((← get).locals.lookup k)
    if !v.fits ty then return ← missing
    return v::stack
  | .ordinary p ty x => do return .ordinary (← run p ty x) :: stack
  | .service p call positions => invoke io p call positions stack

def evaluate (io : Support) (run : Evaluate c) (e : Expr c) : Action (Option Datum) := do
  match e.output,← e.steps.foldlM (step io run) [] with
  | none,[] => return none
  | some t,[x] => if x.fits t then return some x else missing
  | _,_ => missing

-- Ground constants need no further evaluator or storage premise.
def literal : Evaluate c := fun _ ty x => do
  let [u] := x.uses | return ← missing
  let v ← require u.operand.scalar
  require (v.asType ty)


end Production.Standard.General.Source.Raw.Sharing
