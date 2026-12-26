import P3GeneralProductActions

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

def receive (s : Cells) (more : Next) : Continue := fun vs => more s (vs.map Operand.value)

def single (s : Cells) (more : Next) : Option Operand → Replay.Code
  | some v => more s [v]
  | none => malformed "invalid inline projection"

def operate (c : Catalogue) (p : Site) (o : Core.Operation)
    (s : Cells) (xs : List Operand) (more : Next) : Replay.Code :=
  match o,xs with
  | .load,[.place a] => single s more do snapshot c a.type (← a.read c s)
  | .fieldPlace f,[.place a] => single s more ((a.child c f).map Operand.place)
  | .field f locked,[.partialValue t vs] =>
    match projectField c t vs f with
    | some (.value (.atom (.slice ty n r))) =>
      more s [.value (.atom (.slice ty n (if locked then Replay.protect r else r)))]
    | other => single s more other
  | .length,[.partialValue _ [none]] => more s [.value (.atom (.int 0))]
  | .retire,[.place a] =>
    match a.retire c s with
    | some next => more next []
    | none => malformed "invalid retirement"
  | .disposeField f,[.partialValue t vs] =>
    match projectField c t vs f with
    | some (.value (.atom (.slice ty n r))) =>
      nextAtoms (Replay.op p .release [.slice ty n r]) (receive s more)
    | _ => malformed "missing field owner"
  | .disposeField f,[.place a] =>
    match a.child c f |>.bind (fun b => b.read c s) with
    | some [some (.slice t n x)] =>
      nextAtoms (Replay.op p .release [.slice t n x]) (receive s more)
    | _ => malformed "missing field owner"
  | _,_ =>
    match xs.mapM Operand.material with
    | some raw => primitive c p o raw (receive s more)
    | none => malformed "operation on an inline reference"

-- Explicit result assignment precedes unwinding. Save the RHS values,
-- not addresses whose contents might change when cleanup runs.
def save (c : Catalogue) (p : Site) (dest vs : List Operand) (s : Cells)
    (ret : Returning) : Replay.Code :=
  store c p dest vs s fun changed => ret changed p vs

-- Delay captures the lexical environment of the registration, but reads
-- the cells at scope exit. Values already chosen for return stay frozen.
def unwind (body cleanup : Task) : Task := fun env s ret more =>
  let later := fun (state : Cells) (resume : Cells → Replay.Code) =>
    cleanup env state ret fun next vs =>
      if vs.isEmpty then resume next else malformed "nonempty cleanup"
  body env s (fun after site vs => later after fun final => ret final site vs)
    (fun after vs => later after fun final => more final vs)

def outputsAt (d : Ports) (n : Nat) : Option (Env Operand × Cells) := do
  let results := d.results.filter (!·.name.isEmpty)
  guard (results.isEmpty || results.length == d.results.length)
  let rows ← results.mapM fun r => do
    let a : Address := ⟨slot (r.binder,d.callee.2) false n,[],r.type⟩
    let loc := slot (r.binder,[]) false n
    return ((loc,Operand.place a),← a.initial d.catalogue)
  let cells := rows.flatMap Prod.snd
  guard (cells.map Prod.fst).Nodup
  return (rows.map Prod.fst,cells)

def publish (d : Ports) : Returning := fun _ p vs =>
  match vs.mapM Operand.material with
  | some raw => exitAt d p raw
  | none => malformed "result has no backed value"

end Production.Standard.General.History.SourcePlace.Calls.Products
