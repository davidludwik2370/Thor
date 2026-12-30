import StorageLoans

namespace Practical.Storage.Call
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow History Agreement
open History.SourcePlace.Calls.Replay.Loans
set_option autoImplicit false

variable {m : Machine} {locate : Resolve m} {q k : Config m}
  {f : Agreement.Frame} {x : Argument} {d : Standard.Contracts.Demand}

theorem read_or_write (run : Segment locate q f.body k)
    (first : f.before = q.1) (last : f.after = k.1) (fresh : Fresh q.1)
    (simple : d.clause.test = none)
    (kind : d.clause.kind = .read ∨ d.clause.kind = .write)
    (verified : checkInputs f x (d.clause.kind == .write)) : requirement f x d := by
  have props := (provided run first last fresh verified).2
  refine ⟨fun p mem => (props p mem).1,?_,by simp [simple],?_⟩
  · rcases kind with eq|eq <;> simp [eq,Standard.Contracts.Kind.linear]
  rcases kind with eq|eq <;> rw [eq] at props ⊢ <;> exact fun p mem => (props p mem).2

local instance (s : Shared) (r : Ref) : Decidable (freeOfLoans s r) := by
  unfold freeOfLoans
  infer_instance

theorem unique_input (run : Segment locate q f.body k)
    (first : f.before = q.1) (last : f.after = k.1) (fresh : Fresh q.1)
    (simple : d.clause.test = none) (kind : d.clause.kind = .exclusive)
    (verified : checkInputs f x true) (aloneOK : isolated f.inputs x)
    (clear : decide (freeOfLoans f.before.shared x.path.allocation.base) = true) :
    requirement f x d := by
  have props := (provided run first last fresh verified).2
  have one := (exclusive aloneOK).2
  have root := (props x.path (List.mem_cons_self ..)).2
  refine ⟨fun p mem => (props p mem).1,fun _ => ⟨one.1,one.2.1⟩,by simp [simple],?_⟩
  rw [kind]
  exact ⟨root.1,root.2,of_decide_eq_true clear⟩

-- Match both directions. An empty or shortened list of observations
-- cannot erase one of the declared inputs. Reject any other demand here.
def checkDemand (f : Agreement.Frame) (d : Standard.Contracts.Demand) (x : Argument) : Bool :=
  x.component == d.input && d.clause.test.isNone &&
    match d.clause.kind with
    | .read => checkInputs f x false
    | .write => checkInputs f x true
    | .exclusive => checkInputs f x true && isolated f.inputs x &&
        decide (freeOfLoans f.before.shared x.path.allocation.base) &&
        (x.component.shape == .flat && x.rows.isEmpty &&
          f.body.all fun r => !competing x.path x.path true r)
    | _ => false

theorem uncontested (kind : d.clause.kind = .exclusive) (pass : checkDemand f d x) :
    x.rows = [] ∧ (∀ r ∈ f.body, ¬conflict x.path x.path true r) := by
  simp only [checkDemand,kind,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at pass
  refine ⟨pass.2.2.1.2,?_⟩
  intro r mem blocked
  have ok := pass.2.2.2 r mem
  simp [competingIff.mpr blocked] at ok

def coversInputs (f : Agreement.Frame) (ds : List Standard.Contracts.Demand) : Bool :=
  decide (f.inputs.map Argument.component).Nodup &&
  f.inputs.all (fun x => ds.any fun d => d.input == x.component) &&
  ds.all (fun d => f.inputs.any (checkDemand f d))

theorem checked_inputs {ds} (run : Segment locate q f.body k)
    (first : f.before = q.1) (last : f.after = k.1) (fresh : Fresh q.1)
    (pass : coversInputs f ds) :
    (f.inputs.map Argument.component).Nodup ∧
    (∀ arg ∈ f.inputs, ∃ demand ∈ ds, demand.input = arg.component) ∧
    (∀ demand ∈ ds, ∃ arg ∈ f.inputs,
      arg.component = demand.input ∧ requirement f arg demand) := by
  simp only [coversInputs,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    beq_iff_eq] at pass
  refine ⟨pass.1.1,pass.1.2,?_⟩
  intro demand mem
  obtain ⟨arg,inside,ok⟩ := pass.2 demand mem
  simp only [checkDemand,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨eq,simple⟩,valid⟩ := ok
  refine ⟨arg,inside,eq,?_⟩
  cases kind : demand.clause.kind <;> rw [kind] at valid <;> try contradiction
  case read =>
    apply read_or_write run first last fresh simple (.inl kind)
    rw [kind]
    exact valid
  case write =>
    apply read_or_write run first last fresh simple (.inr kind)
    rw [kind]
    exact valid
  case exclusive =>
    simp only [Bool.and_eq_true] at valid
    exact unique_input run first last fresh simple kind valid.1.1.1 valid.1.1.2 valid.1.2

-- Tie the conditional no-destination transfer to a guard from this
-- invocation and to the actual ticket in the pre-state. The positive
-- edge hands the successor to an output, the negative edge keeps it.
theorem guarded {a : AccessPath} {t test} (entry : active f.before a)
    (owner : endable f.before a.allocation) (token : a.allocation.owner = some t)
    (move : matchesGuard f.flag test →
      f.after = reissue f.before a.allocation.base t ∧
      (∃ r ∈ f.body, r.op = some (.transfer a.allocation)) ∧
      ∃ out ∈ f.outputs, out.2.allocation = successor a.allocation t)
    (keep : ¬matchesGuard f.flag test → f.after = f.before ∧ unchanged f.body a) :
    take f a none (matchesGuard f.flag test) ∧
    (matchesGuard f.flag test → ∀ old : AccessPath,
      sameAllocation old.allocation.base a.allocation.base → old.current f.before →
      ∀ i n, ¬old.read f.after i n) := by
  have grant := endableIff.mp owner
  have sent := handed grant token
  constructor
  · refine ⟨⟨entry.1,grant⟩,?_,?_⟩
    · intro neg
      obtain ⟨same,noCut⟩ := keep neg
      simp [unchanged,← Bool.not_eq_true,cutIff] at noCut
      exact ⟨noCut,same.symm ▸ entry⟩
    · intro pos
      obtain ⟨after,op,out,mem,eq⟩ := move pos
      refine .inr ⟨out,mem,?_⟩
      rw [eq]
      refine ⟨⟨rfl,rfl⟩,after.symm ▸ sent.1.1,?_,op⟩
      rw [after]
      obtain ⟨u,tid,held⟩ := grant.1.2.2.1
      cases tid.symm.trans token
      exact Lifetime.expired (root_eq grant.1) (entry.1.symm.trans
        (by rw [root_eq grant.1];exact held)) _
  · intro pos old same current
    rw [(move pos).1]
    exact (sent.2.2 old same current).2

end Practical.Storage.Call
