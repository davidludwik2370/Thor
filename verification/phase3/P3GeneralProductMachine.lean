import P3GeneralProductSlotOps

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- The evaluator passes a completed product to the next subterm.
-- Effects always pass through the ordinary control machine. Operand
-- order is independent of the layout order chosen after evaluation.
mutual
def evaluate (p : Program) (d : Ports) : Core.Expr → Task
  | .name key => fun env s _ more => single s more (Resolved.read env key)
  | .literal (.data x) => fun _ s _ more =>
    answer ((Replay.scalar x).map Object.atom) (receive s more)
  | .list xs => series p d xs
  | .direct site callee args => fun env s ret more =>
    series p d args env s ret fun after vs =>
      match vs.mapM Operand.material with
      | some raw => call p site callee raw (receive after more)
      | none => malformed "nonmaterial argument"
  | .primitive site op args => fun env s ret more =>
    series p d args env s ret fun after vs => operate d.catalogue site op after vs more
  | .assign site lhs rhs => fun env s ret more =>
    series p d lhs env s ret fun destState dest =>
      series p d rhs env destState ret fun valueState vs =>
        store d.catalogue site dest vs valueState fun next => more next []
  | .local keys init body => fun env s ret more =>
    evaluate p d init env s ret fun after vs =>
      localBody d.catalogue env keys vs (evaluate p d body) after ret more
  | .thenDo first rest => fun env s ret more =>
    evaluate p d first env s ret fun after _ => evaluate p d rest env after ret more
  | .conditional test yes no => fun env s ret more =>
    evaluate p d test env s ret fun after => fun
      | [.value (.atom (.flag true))] => evaluate p d yes env after ret more
      | [.value (.atom (.flag false))] => evaluate p d no env after ret more
      | _ => malformed "non-boolean condition"
  | .ensure body cleanup => unwind (evaluate p d body) (evaluate p d cleanup)
  | .ret site args => fun env s ret _ =>
    series p d args env s ret fun after vs => ret after site vs
  | .namedReturn site lhs rhs => fun env s ret _ =>
    series p d lhs env s ret fun destState dest =>
      series p d rhs env destState ret fun after vs =>
        save d.catalogue site dest vs after ret
  | .trapAt site why => fun _ _ _ _ => trap site why
  | _ => fun _ _ _ _ => malformed "outside product evaluation"
def series (p : Program) (d : Ports) : List Core.Expr → Task
  | [] => fun _ s _ more => more s []
  | x::xs => fun env s ret more =>
    evaluate p d x env s ret fun after first =>
      series p d xs env after ret fun final rest => more final (first ++ rest)
end

def frameAt (d : Ports) (n : Nat) (args : List Datum) : Option (Places × Env Object) := do
  let vs ← enter d n args
  let places ← placed d.inputs vs
  let xs ← unpack d.catalogue d.arguments vs
  guard (xs.length == d.arguments.length)
  return (places,(d.arguments.zip xs).map fun (a,x) => (slot (a.binder,d.callee.2) false n,x))

-- Freeze the result expressions before cleanup, then perform the
-- handoff only on normal return from the entire activation.
def body (p : Program) (u : UnitDef) : Body Datum := fun _ args n =>
  match frameAt u.ports n args,outputsAt u.ports n with
  | some (xs,env),some (slots,initial) =>
    let inputs := env.map fun (key,v) => (key,Operand.value v)
    .handle (evaluate p u.ports u.decl.body (slots ++ inputs) initial (publish u.ports) endBlock) fun
      | .ret site vs => deliver u.ports n xs site vs
      | other => .finish other
  | _,_ => malformed "unexpected call frame"

def project (p : Program) : Project Datum where
  pointerBytes := 8
  positive := by decide
  table key := (choose p key).map (body p)
  entry
    | .start .. => some (.bind (.call p.root p.root.1 []) fun out =>
        if out.isEmpty then skip else malformed "main returned values")
    | .invoke .. => none
  encode _ := []

def beginAt (p : Program) :=
  config (project p) (Authority.enter Literal.initial [])
    (.bind (.call p.root p.root.1 []) fun out =>
      if out.isEmpty then skip else malformed "main returned values") [] 0

theorem reached (p : Program) : Flow.Entry (project p).machine (beginAt p) :=
  ⟨[],[],Flow.emptyInput,rfl⟩

theorem sourceBody {p key run} (ok : (project p).table key = some run) :
    ∃ u ∈ p.units, u.ports.callee = key ∧ run = body p u ∧
      ∀ v ∈ p.units, v.ports.callee = key → v = u := by
  obtain ⟨u,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨mem,same,only⟩ := unique found
  exact ⟨u,mem,same,rfl,only⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
