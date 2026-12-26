import P3GeneralSourceBodies
import P3GeneralContractProgram

/- Use the same source operands and lexical regions as execution.
   Calls.Step is the input language of Contracts.verify. It tracks
   authority, not runtime values. No unsupported action is a no-op. -/
namespace Production.Standard.General.Source.Raw.Check.Actions
open PartC (Site Callee)
open Reference.Surface.Ownership
open Body (Actions)
set_option autoImplicit false

abbrev Code := List Calls.Step

def flat : Ground → Option Calls.Ty
  | .native "bool" => some .bool
  | .native "int" => some .int
  | .slice (.native "int") => some .slice
  | _ => none

def zero : Ground → Option Calls.Step
  | .native "bool" => some (.push (.flag false))
  | .native "int" => some (.push (.number 0))
  | _ => none

-- Leave positional arguments on the operand stack. When an argument
-- names a later formal, save the complete pack before placing any
-- argument. Scratch sites are private to this call and disjoint from
-- lexical names. Omitted scalars come from the declaration.
def arrange (d : Direct) (args : Code) : Option Code := do
  guard d.bundle.isNone
  let order := d.slots.flatten
  let wanted := List.range d.head.inputs.length
  if order == wanted && d.omitted.isEmpty then return args
  let all := order ++ d.omitted.map Prod.fst
  guard (all.Nodup && all.length == wanted.length)
  let save := fun (i : Nat) => (("#arg" ++ toString i,d.atCall.2) : Site)
  let sites := d.written.flatMap fun (p,is) => is.map fun i => (i,p)
  let capture := order.reverse.map fun i => Calls.Step.bind d.atCall (save i)
  let place ← wanted.mapM fun i => do
    if let some p := sites.lookup i then return Calls.Step.read p (save i)
    pushed (← d.omitted.lookup i)
  return args ++ capture ++ place

def scalar (op : ScalarOp.OperationAt) (args : List Code) : Option Code := do
  match op.action,args with
  | .strict prim,_ => afterArgs op.atUse prim args.length args.flatten
  | .negateInt (.binary .sub) _,[x] => return [.push (.number 0)] ++ x ++ [.binary .sub]
  | .identity,[x] => some x
  | .logic andOp,[a,b] => return a ++ [.short (!andOp) b]
  | .select,[test,yes,no] => return test ++ [.branch op.atUse yes no]
  | _,_ => none

def series (c : Context) (op : Slot.Op) (xs : List Operand) (args : Code)
    (place : Bool) : Option Code := do
  let p := op.pos
  let n := xs.length
  match op.form with
  | .view (.item (.native "int") _) =>
    afterArgs p (if place then .subscript false .item else .observe false) n args
  | .view (.range none (.native "int") lo hi) =>
    afterArgs p (.subscript false (.range lo.isSome hi.isSome)) n args
  | .view (.length (.native "int")) => afterArgs p .length n args
  | .buffer (.make (.native "int") _) => afterArgs p .makeView n args
  | .buffer (.copy (.native "int")) =>
    -- Read the source and require write authority over the destination
    -- after evaluating both operands. The copied length is a scalar.
    guard (n == 2)
    return args ++ [.load p,.store p,.push (.number 0)]
  | .buffer (.release (.native "int")) =>
    let [.input k _] := xs | none
    return [.free p (← Reference.Surface.Ownership.slot c k) false]
  | .service (.console out) =>
    let ts := out.inputs.flatten
    guard (ts.length == n && ts.all (fun t => t == .native "int" || t == .native "bool"))
    return (← afterArgs p .println n args) ++ [.push (.number 0)]
  | _ => none

def expression (c : Context) : Operand → Site × Bool → Option Code
  | .input k t,(p,_) => do
    guard (flat t).isSome
    return [.read p (← Reference.Surface.Ownership.slot c k)]
  | .exact x,_ => do
    if let some b := x.flag? then return [.push (.flag b)]
    guard x.integer?.isSome
    return [.push (.number 0)]
  | .compute op sites xs,_ => do
    let args ← Operand.applyPacks (xs.map (expression c)) (sites.map (·,false))
    scalar op args
  | .series op sites xs,(_,place) => do
    let args ← Operand.applyPacks (xs.map (expression c)) (sites.map (·,false))
    series c op xs args.flatten place
  | .call d xs,_ => do
    guard (d.written.length == xs.length && (d.slots.map List.length == xs.map Operand.width))
    let args ← Operand.applyPacks (xs.map (expression c)) (d.written.map fun (p,_) => (p,false))
    return (← arrange d args.flatten) ++ [← call c d.atCall d.head.key d.head.inputs.length]
  | _,_ => none

-- A block needs an explicit boundary only if it registers deferred
-- operations. Close its pending suffix on fallthrough and all pending
-- cleanups on an early return. Delay reads the local slot at exit.
def delimited (p : Site) (steps : Code) :=
  if steps.any (fun op => match op with | .free _ _ true => true | _ => false) then
    [Calls.Step.push (.flag true),.branch p steps []]
  else steps

def stores (c : Context) (p : Site) (dst : List Actions) (rhs : Code) : Option Code := do
  match dst with
  | [.value _ (.input k _)] => return rhs ++ [.bind p (← Reference.Surface.Ownership.slot c k)]
  | [.value q x@(.series ⟨_,.view (.item ..),_⟩ ..)] =>
    return (← expression c x (q,true)) ++ rhs ++ [.store p]
  | _ => none

def locals (p : Site) (slots : List (Callee × Ground)) (blank : List Bool)
    (owners : List Site) (init rest : Code) : Option Code := do
  guard (slots.all (fun x => (flat x.2).isSome))
  let mut keys := slots.map fun x => x.1.1
  let mut binds := []
  for skip in blank do
    if skip then binds := Calls.Step.discard :: binds
    else
      let key::tail := keys | none
      keys := tail
      binds := Calls.Step.bind key key :: binds
  guard keys.isEmpty
  let free := slots.filterMap fun (k,_) =>
    if owners.contains k.1 then some (Calls.Step.free k.1 k.1 true) else none
  return init ++ binds ++ delimited p (free ++ rest)

def project (c : Context) : Actions → Option Code
  | .unknown => none
  | .value p x => expression c x (p,false)
  | .zero ts => ts.mapM zero
  | .discard (.value p x) => do
    return (← expression c x (p,false)) ++ List.replicate x.width Calls.Step.discard
  | .discard _ => none
  | .block p xs => do return delimited p (← xs.mapM (project c)).flatten
  | .scope p slots _ mask owners _ xs rest => do
    locals p slots mask owners (← xs.mapM (project c)).flatten (← project c rest)
  | .store p dst xs => do stores c p dst (← xs.mapM (project c)).flatten
  | .delay x => do
    let [.free p key false] ← project c x | none
    return [.free p key true]
  | .branch p test yes no => do
    return (← project c test) ++ [.branch p (← project c yes) (← project c no)]
  | .loop p test body post => do
    return [.loop p (← project c test) ((← project c body) ++ (← project c post))]
  | .exit p xs => do return (← xs.mapM (project c)).flatten ++ [.leave p]

def locks : Actions → List Site
  | .scope _ slots mutable _ _ _ xs rest =>
    (if mutable then [] else slots.map fun x => x.1.1) ++ xs.flatMap locks ++ locks rest
  | .block _ xs | .exit _ xs => xs.flatMap locks
  | .store _ dst xs => dst.flatMap locks ++ xs.flatMap locks
  | .branch _ x y z | .loop _ x y z => locks x ++ locks y ++ locks z
  | .delay x | .discard x => locks x
  | _ => []

end Production.Standard.General.Source.Raw.Check.Actions
