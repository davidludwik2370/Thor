import P3GeneralProductCells

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

abbrev Continue := List Object → Replay.Code
abbrev Next := Cells → List Operand → Replay.Code
abbrev Returning := Cells → Site → List Operand → Replay.Code
abbrev Task := Env Operand → Cells → Returning → Next → Replay.Code

def nextAtoms (term : Replay.Code) (more : Continue) : Replay.Code :=
  .bind term fun vs => more (vs.map Object.atom)

def answer (v : Option Object) (more : Continue) : Replay.Code :=
  match v with
  | none => malformed "record shape or field"
  | some item => more [item]

-- Copying an inline record copies its headers. It never copies,
-- allocates or releases what they point at. The cell rules below
-- handle mutable projections separately.
def primitive (c : Standard.Calls.Catalogue) (p : Site) (o : Core.Operation)
    (xs : List Object) (more : Continue) : Replay.Code :=
  match o,xs with
  | .record shape fs,items => answer (construct c shape fs items) more
  | .localCell (.record expected),[.record shape false vs] =>
    if expected == shape then more [.record shape true vs] else malformed "record declaration"
  | .field f locked,[x] =>
    match field c f x with
    | some (.atom (.slice t n r)) =>
      more [.atom (.slice t n (if locked then Replay.protect r else r))]
    | value => answer value more
  | .disposeField f,[x] =>
    match field c f x with
    | some (.atom (.slice t n r)) => nextAtoms (Replay.op p .release [.slice t n r]) more
    | _ => malformed "missing header for field cleanup"
  | op,items =>
    match items.mapM Object.single with
    | some vs => nextAtoms (Replay.op p op vs) more
    | _ => malformed "unsupported product operation"

-- A temporary alias to a destination keeps its original address.
-- A new mutable record, by contrast, gets new inline storage.
def localize (c : Catalogue) (atName : Slot) (x : Operand) :
    Option (Operand × Cells × List Datum) := do
  match x with
  | .place _ => return (x,[],[])
  | .value (.record shape true vs) =>
    let a : Address := ⟨atName,[],.base (.record shape)⟩
    let fresh ← a.prepare c (vs.map some)
    return (.place a,fresh,fresh.filterMap Prod.snd)
  | .partialValue ty vs =>
    let a : Address := ⟨atName,[],ty⟩
    let bound ← a.prepare c vs
    return (.partialValue ty (bound.map Prod.snd),[],bound.filterMap Prod.snd)
  | .value v =>
    let value ← attach c atName v
    return (.value value,[],value.values)

def localBody (c : Catalogue) (env : Env Operand) (keys : List Callee)
    (xs : List Operand) (body : Task) (s : Cells) (ret : Returning) (more : Next) : Replay.Code :=
  .fresh fun n => Id.run do
    if keys.length != xs.length || !decide keys.Nodup then return malformed "result arity"
    let some bound := (keys.zip xs).mapM (fun (k,x) => do
      let name := slot k false n
      let (v,fresh,charges) ← localize c name x
      return ((name,v),fresh,charges))
      | return malformed "result binding"
    let fresh := bound.flatMap fun b => b.2.1
    if !disjoint fresh s || !decide (fresh.map Prod.fst).Nodup then
      return malformed "duplicate local cell"
    return sequence (Replay.register (bound.flatMap fun b => b.2.2))
      (body (bound.map Prod.fst ++ env) (fresh ++ s) ret more)

def call (p : Program) (atCall : Site) (target : Callee)
    (xs : List Object) (more : Continue) : Replay.Code := Id.run do
  let some u := choose p target | return malformed "unknown callee"
  let d := u.ports
  let some operands := flatten d.catalogue d.arguments xs | return malformed "argument pack"
  return .bind (.call target atCall operands) fun vs =>
    match unpack d.catalogue d.results vs with
    | none => malformed "result pack"
    | some ys => more ys

def exitAt (d : Ports) (p : Site) (xs : List Object) : Replay.Code :=
  match flatten d.catalogue d.results xs with
  | some vs => .finish (.ret p vs)
  | none => malformed "invalid return values"

-- Capture all destinations and all right sides before the first
-- write. Each commit sees the cells left by the preceding commit.
def storePairs (c : Catalogue) (p : Site) : List Operand → List Operand → Cells → (Cells → Replay.Code) → Replay.Code
  | [],[],s,more => more s
  | .place a::dst,x::src,s,more =>
    match (x.payload a.type).bind fun vs => a.write c vs s with
    | some (next,charges) => sequence (Replay.register charges) (storePairs c p dst src next more)
    | none => malformed "invalid slot assignment"
  | .value (.atom loc)::dst,.value (.atom v)::src,s,more =>
    sequence (Replay.write p loc v) (storePairs c p dst src s more)
  | _,_,_,_ => malformed "assignment shape"

def store (c : Catalogue) (p : Site) (dst src : List Operand) (s : Cells)
    (more : Cells → Replay.Code) : Replay.Code :=
  if dst.length = src.length then storePairs c p dst src s more
  else malformed "assignment arity"

def endBlock : Next
  | _,[] => skip
  | _,_ => malformed "unexpected expression result"


end Production.Standard.General.History.SourcePlace.Calls.Products
