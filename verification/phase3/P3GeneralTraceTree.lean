import P3GeneralTracePrimitives
import P3GeneralContractProgram

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

abbrev TermTree := Tree Datum Action

def registerAt (ks : List Callee) (body : TermTree) : TermTree :=
  match ks with
  | [] => body
  | k::_ => .thenDo (.primitive k.1 .names (ks.map .name)) body

-- Add registration immediately inside each successful binding. The resolved
-- keys, sites, operations and structural evaluator determine evaluation
-- order, scope entry, assignment, defers and the selected call.
mutual
def liftTree : Core.Expr → Option TermTree
  | .name k => some (.name k)
  | .literal (.data v) => (scalar v).map .literal
  | .list args => (liftMany args).map .list
  | .primitive p o args => (liftMany args).map (.primitive p (.ordinary o))
  | .direct p key args => (liftMany args).map (.direct p key)
  | .assign p dst vs => do return .assign p (← liftMany dst) (← liftMany vs)
  | .thenDo a b => do return .thenDo (← liftTree a) (← liftTree b)
  | .local ks a b => do return .local ks (← liftTree a) (registerAt ks (← liftTree b))
  | .ensure a b => do return .ensure (← liftTree a) (← liftTree b)
  | .conditional t l r => do return .conditional (← liftTree t) (← liftTree l) (← liftTree r)
  | .loop p t b post => do return .loop p (← liftTree t) (← liftTree b) (← liftTree post)
  | .ret p args => (liftMany args).map (.ret p)
  | .namedReturn p ks vs => do return .namedReturn p (← liftMany ks) (← liftMany vs)
  | .leave p l => some (.leave p l)
  | .again p l => some (.again p l)
  | .fall p l => some (.fall p l)
  | .label p x => (liftTree x).map (.label p)
  | .trapAt p why => some (.trapAt p why)
  | _ => none
def liftMany : List Core.Expr → Option (List TermTree)
  | [] => some []
  | x::xs => do return (← liftTree x) :: (← liftMany xs)
end

def ground : Core.Abi → Option Ground
  | .base .int => some wordInt.source
  | .base .bool => some boolean.source
  | .base .slice | .protectedSlice => some (.slice wordInt.source)
  | _ => none

def parameter (f : Linking.Formal Core.Abi) : Option (Linking.Formal Ground) := do
  let mode := if f.param.type == .protectedSlice then
    Standard.Calls.Permission.readOnly else f.param.permission
  return ⟨f.name,f.binder,⟨← ground f.param.type,mode,f.param.supplied,f.param.variadic⟩⟩

def profile (decl : Core.Decl) (h : Standard.Calls.Header) : Option Profile := do
  let d := decl.head
  let ins ← d.inputs.mapM parameter
  let outs ← d.outputs.mapM fun r => do pure (Result.mk (← ground r.type) r.binder)
  guard (h.decl == d.key.1 && (ins.map Linking.Formal.binder).Nodup)
  return ⟨⟨d.key,d.pureFn,d.convention,ins,outs⟩,h.resultAt⟩

theorem key {decl header d} (hit : profile decl header = some d) :
    d.head.key = decl.head.key ∧ d.head.key.1 = header.decl ∧
    d.resultAt = header.resultAt ∧ (d.head.inputs.map Linking.Formal.binder).Nodup := by
  obtain ⟨ins,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨outs,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  simp [guard,failure] at ok
  exact ⟨rfl,ok.1.symm,rfl,ok.2⟩

theorem named {ks init rest lifted} (hit : liftTree (.local ks init rest) = some lifted) :
    ∃ a b, liftTree init = some a ∧ liftTree rest = some b ∧ lifted = .local ks a (registerAt ks b) := by
  simpa [liftTree,Option.bind_eq_some_iff,eq_comm (a := lifted),and_assoc] using hit

end Production.Standard.General.History.SourcePlace.Calls.Replay
