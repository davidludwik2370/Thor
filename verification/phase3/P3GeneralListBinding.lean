import P3GeneralListDescriptor

/- Bind a single dynamic .owns destination using declaration identities.
   Reordering actuals cannot retarget a captured place to a callee local.
   Other (non-projected) arguments are opaque to this transfer. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
open PartC Control Contracts.Rows
set_option autoImplicit false

abbrev Operand (α : Type) := Binding.Actual (Sum Pointer α)

structure Pair where
  owner : Window
  place : Place
  deriving DecidableEq

variable {α : Type}

def writable (a : Binding.Local (Sum Pointer α)) : Bool :=
  match a.formal.param.type with
  | .pointer false (.dynamic (.slice (.native "int"))) =>
    a.formal.param.permission != .readOnly && a.formal.param.supplied.isNone
  | _ => false

def select (args : List (Binding.Local (Sum Pointer α))) (src dst : Contracts.Component) :
    Option Pair := do
  guard (src.shape == .flat && dst.shape == .list)
  let a ← Binding.find args src.binder
  let b ← Binding.find args dst.binder
  guard (Binding.classified a .flat && writable b)
  let .payload w := a.value | none
  let .other (.inl ptr) := b.value | none
  guard (ptr.writable && .backing ∉ ptr.place.2)
  return ⟨w,ptr.place⟩

theorem chosen {args : List (Binding.Local (Sum Pointer α))} {src dst pair}
    (ok : select args src dst = some pair) :
    src.binder ≠ dst.binder ∧ src.shape = .flat ∧ dst.shape = .list ∧
    .backing ∉ pair.place.2 ∧
    ∃ a ∈ args, ∃ b ∈ args, a.formal.binder = src.binder ∧ b.formal.binder = dst.binder ∧
      Binding.classified a .flat ∧ writable b ∧
      a.value = .payload pair.owner ∧ b.value = .other (.inl ⟨pair.place,true⟩) := by
  unfold select at ok
  obtain ⟨_,shapes,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,hb,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,types,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at shapes types
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ w input _ ptr dest
  obtain ⟨_,access,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at access
  cases ok
  obtain ⟨ma,ka,_⟩ := Binding.selectedActual ha
  obtain ⟨mb,kb,_⟩ := Binding.selectedActual hb
  refine ⟨?_,shapes.1,shapes.2,access.2,a,ma,b,mb,ka,kb,types.1,types.2,input,?_⟩
  · intro eq
    rw [eq,hb] at ha
    cases ha
    rw [input] at dest
    contradiction
  · rw [dest]
    simp [← access.1]

def prepare (p : Procedure) (d : Contracts.Demand) (vars : List (String × Value))
    (activation : Nat) (actuals : List (Operand α)) : Option Pair := do
  guard (d.clause.kind == .take && p.obligations.contains d)
  let dst ← d.destination
  let args ← Binding.inputs p vars activation actuals
  select args d.input dst

theorem prepared {p d vars n} {actuals : List (Operand α)} {pair}
    (ok : prepare p d vars n actuals = some pair) :
    d.clause.kind = .take ∧ d ∈ p.obligations ∧
    ∃ dst args, d.destination = some dst ∧ dst.shape = .list ∧
      Binding.inputs p vars n actuals = some args ∧ select args d.input dst = some pair := by
  unfold prepare at ok
  obtain ⟨_,take,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨dst,target,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨args,frame,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at take
  exact ⟨take.1,take.2,dst,args,target,(chosen ok).2.2.1,frame,ok⟩

def enter (p : Procedure) (d : Contracts.Demand) (vars : List (String × Value))
    (activation : Nat) (positions : List (List Nat))
    (parts : List (List (Operand α))) (extra : List (Nat × Operand α)) :=
  (Application.reorder positions parts p.parameters.length extra).bind
    (prepare p d vars activation)

theorem written {project : Project (Operand α)}
    {args : List (List Nat × Term (Operand α))} {p d vars activation h n xs parts k j extra pair}
    (ran : Arguments project (args.map Prod.snd) h n xs parts k j)
    (valid : enter p d vars activation (args.map Prod.fst) parts extra = some pair) :
    ∃ actuals, prepare p d vars activation actuals = some pair ∧
      ∀ (resume : List (Operand α) → Term (Operand α)) ys r t l,
        Runs project (resume actuals) k j ys r t l →
        Runs project (Application.applyTo args p.parameters.length extra resume)
          h n (xs ++ ys) r t l := by
  obtain ⟨actuals,placed,matched⟩ := Option.bind_eq_some_iff.mp valid
  exact ⟨actuals,matched,fun _ _ _ _ _ kRun => Application.writtenOrder ran placed kRun⟩

-- Consume the *actual* append trace of the selected exit. A false
-- result cannot be substituted for a successful append or vice versa.
theorem returned {p x d vars n} {actuals : List (Operand α)} {pair h cells s dst k}
    (checked : Contracts.Rows.Checked p x d)
    (call : prepare p d vars n actuals = some pair)
    (target : d.destination = some dst)
    (opened : read h cells pair.place = some s)
    (loaded : s.valid)
    (incoming : Incoming s.heap s.outer s.rows pair.owner)
    (ran : Sequence dst.binder pair.owner s (x.actions d.input.binder) k) :
    let after := put cells pair.place k
    (∀ other, other ≠ pair.place → after other = cells other) ∧
    read k.heap after pair.place = some k ∧
    (if d.active (outcome x) then Accepted s pair.owner k else
      k.heap = h ∧ after = cells ∧ Authority.CanEnd k.heap pair.owner) := by
  obtain ⟨take,_,dest,_,destEq,list,_,_⟩ := prepared call
  rw [target] at destEq
  cases destEq
  have result := checkedTransfer checked take target list loaded incoming ran
  refine ⟨(frame ..).2,?_,?_⟩
  · apply reread
    split at result
    · exact result.1
    · exact result.symm ▸ loaded
  · split at result
    · rename_i active
      simp [active,result]
    · rename_i inactive
      subst k
      simpa [inactive] using
        And.intro (unchanged opened).1 (And.intro (unchanged opened).2 incoming.full)

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
