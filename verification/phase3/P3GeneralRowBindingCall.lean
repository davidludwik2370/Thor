import P3GeneralRowBinding

/- Connect written arguments to a resolved row procedure's actual
   parameter declarations. The view is local to one ownership pair.
   The caller still has to check other demands and any intervening effects.
   In particular a checked path is not necessarily reachable for a given
   Boolean argument. No path is selected by reading the contract. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Binding
open PartC Control Linking Contracts.Rows
set_option autoImplicit false

def form (e : Environment) (name : String) : Option (Formal Ground) := do
  match Contracts.lookup e.storage name,e.flags.lookup name with
  | some x,none =>
    let ty := match x.shape with
      | .flat => header.source
      | .emptySlot => .pointer false header.source
      | .rows => .slice header.source
      | .list => .pointer false (.dynamic header.source)
    return ⟨name,x.binder,{type := ty}⟩
  | none,some atName => return ⟨name,atName,{type := .native "bool"}⟩
  | _,_ => none

variable {α : Type}

-- Use the same activation and substitution key as the rest of the
-- callee frame. Result binders are irrelevant to input placement.
def inputs (p : Procedure) (vars : List (String × Value)) (activation : Nat)
    (actuals : List (Actual α)) : Option (List (Local α)) := do
  let fs ← p.parameters.mapM (form p.env)
  guard ((fs.map Formal.binder).Nodup && fs.length == actuals.length)
  return (fs.zip actuals).map fun (f,v) =>
    ⟨f,General.slot (f.binder,vars) false activation,v⟩

theorem sameFrame {p : Procedure} {head : Head Ground} {actuals : List (Actual α)} {n args}
    (signature : p.parameters.mapM (form p.env) = some head.inputs)
    (accepted : inputs p head.key.2 n actuals = some args) :
    head.enter actuals n = some args := by
  unfold inputs at accepted
  rw [signature] at accepted
  simp [guard,failure,Option.bind_eq_some_iff] at accepted
  simp only [Head.enter,accepted.1.2,↓reduceIte]
  exact congrArg some accepted.2

def prepare (p : Procedure) (d : Contracts.Demand) (vars : List (String × Value))
    (activation : Nat) (h : Heap) (actuals : List (Actual α)) : Option Pair := do
  guard (d.clause.kind == .take && p.obligations.contains d)
  let dst ← d.destination
  let locals ← inputs p vars activation actuals
  let pair ← select locals d.input dst
  guard (ready h pair)
  return pair

theorem prepareIff {p d vars activation h} {actuals : List (Actual α)} {pair} :
    prepare p d vars activation h actuals = some pair ↔
      d.clause.kind = .take ∧ d ∈ p.obligations ∧
      ∃ dst locals, d.destination = some dst ∧ inputs p vars activation actuals = some locals ∧
        select locals d.input dst = some pair ∧ ready h pair := by
  simp [prepare,guard,failure,Option.bind_eq_some_iff,and_assoc]

-- Argument evaluation is the ordinary sequencing judgment. A binding
-- failure here leaves the projection open. It is not a runtime trap.
def enter (p : Procedure) (d : Contracts.Demand) (vars : List (String × Value))
    (activation : Nat) (h : Heap) (positions : List (List Nat))
    (parts : List (List (Actual α))) (extra : List (Nat × Actual α)) :=
  (Application.reorder positions parts p.parameters.length extra).bind
    (prepare p d vars activation h)

theorem written {project : Project (Actual α)}
    {args : List (List Nat × Term (Actual α))} {p d vars activation h n xs parts k j extra pair}
    (ran : Arguments project (args.map Prod.snd) h n xs parts k j)
    (valid : enter p d vars activation k (args.map Prod.fst) parts extra = some pair) :
    ∃ actuals, prepare p d vars activation k actuals = some pair ∧
      ∀ (resume : List (Actual α) → Term (Actual α)) ys r t l,
        Runs project (resume actuals) k j ys r t l →
        Runs project (Application.applyTo args p.parameters.length extra resume)
          h n (xs ++ ys) r t l := by
  obtain ⟨actuals,placed,matched⟩ := Option.bind_eq_some_iff.mp valid
  exact ⟨actuals,matched,fun _ _ _ _ _ kRun => Application.writtenOrder ran placed kRun⟩

-- The old transfer theorem took an independent binding table and the
-- old owner's release authority as hypotheses. Here both are derived.
theorem onExit {p x d vars n h} {actuals : List (Actual α)} {pair}
    (checked : Contracts.Rows.Checked p x d)
    (call : prepare p d vars n h actuals = some pair) :
    ∃ dst, d.destination = some dst ∧
      let supply := route [(dst.binder,pair.slot)] dst h pair.owner (x.actions d.input.binder)
      (d.active (outcome x) = false → supply = some (h,none)) ∧
      (∀ k q, supply = some (k,some q) →
        d.active (outcome x) = true ∧ q.atSlot = pair.slot.part.base ∧
        q.target = pair.owner.base ∧ q.bytes = pair.owner.size ∧
        ∃ ticket, pair.owner.owner = some ticket ∧ q.ticket = ticket + 1) := by
  obtain ⟨take,_,dst,_,target,_,_,readyNow⟩ := prepareIff.mp call
  have routed := fromExit checked take target (binds := [(dst.binder,pair.slot)])
    (s := pair.slot) (by simp) (conditions readyNow).1
  exact ⟨dst,target,routed.2⟩

end Production.Standard.General.Resolved.Core.Transfer.Binding
