import P3GeneralListBinding
import P3GeneralJoint

/- Projection into the general contract judgment. The typed caller
   supplies the borrowed descriptor region and the existing argument
   paths. Never stamp an incoming argument again at a later heap.
   Here the only projected arguments are the list and one payload.
   The operation trace and location of the descriptor are independent
   of the abstract append path. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
open PartC Lifetime Agreement History
set_option autoImplicit false

def input (src : Contracts.Component) (a : AccessPath) : Argument := ⟨src,a,[],[],[]⟩
def dest (dst : Contracts.Component) (r : AccessPath) (s k : State) : Argument :=
  ⟨dst,r,[],s.rows,k.rows⟩

def project (src dst : Contracts.Component) (a r : AccessPath) (s k : State)
    (body later : List Row) (flag : Option Outcome) : Frame :=
  ⟨s.heap,k.heap,body,later,flag,[input src a,dest dst r s k],[]⟩

variable {s k : State} {a r : AccessPath} {src dst : Contracts.Component}
  {body later : List Row} {flag : Option Outcome}

theorem expired (current : a.current s.heap)
    (arg : Incoming s.heap s.outer s.rows a.allocation)
    (ok : Accepted s a.allocation k) : ¬a.current k.heap := by
  obtain ⟨t,owner,grown⟩ := ok.2.2.2.1
  obtain ⟨u,same,old⟩ := arg.full.1.2.2.1
  have latest := (ok.1.owned (Flow.successor a.allocation t) (by simp [grown])).1
  obtain ⟨v,other,now⟩ := latest.1.2.2.1
  have base : Production.origin a.allocation.base = a.allocation.base := by
    simp [Production.origin,← arg.full.1.1]
  change some (t+1) = some v at other
  change k.heap.shared.owners.lookup a.allocation.base = some v at now
  intro active
  unfold AccessPath.current at active current
  rw [base,old] at current
  rw [base,now,← current] at active
  have := Option.some.inj (owner.symm.trans same)
  have := Option.some.inj other
  have := Option.some.inj active
  omega

-- Distinct storage for the incoming payload and for the inline cell.
-- Position in the written argument list is irrelevant here.
theorem slotsClear
    (arg : Incoming s.heap s.outer s.rows a.allocation)
    (away : ¬sameAllocation r.allocation.base a.allocation.base) :
    slots (project src dst a r s k body later flag) (dest dst r s k) := by
  intro y mem different
  simp only [project,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨?_,by simp [input],?_⟩
    · intro path hit same
      obtain rfl := List.mem_singleton.mp hit
      exact away same |>.elim
    · intro w existsIn
      refine ⟨?_,by simp [input]⟩
      intro path hit
      obtain rfl := List.mem_singleton.mp hit
      exact arg.separate w existsIn
  · exact (different rfl).elim

theorem inventory (valid : s.valid)
    (outside : ∀ w ∈ s.rows, ¬sameAllocation r.allocation.base w.base) :
    stock s.heap (dest dst r s k) s.rows :=
  ⟨fun w hit => ⟨(valid.owned w hit).1.1,outside w hit⟩,valid.unique⟩

-- Physical premises about the caller's location and the independent
-- instruction history. No final row inventory, transfer ticket or
-- result of reading the old payload is supplied.
structure Region (r a : AccessPath) (s k : State) (body : List Row) (active : Bool) : Prop where
  mutable : r.allocation.mutable
  borrowed : r.allocation.owner = none
  size : 0 < r.allocation.size
  valid : r.current s.heap
  live : r.allocation.present s.heap.shared
  apart : ¬sameAllocation r.allocation.base a.allocation.base
  outside : ∀ w ∈ s.rows, ¬sameAllocation r.allocation.base w.base
  same : preserved r.allocation.base body
  current : r.current k.heap
  present : r.allocation.present k.heap.shared
  events : if active then ∃ e ∈ body, e.op = some (.transfer a.allocation)
    else preserved a.allocation.base body

theorem takeRule {active : Bool}
    (list : dst.shape = .list) (current : a.current s.heap)
    (valid : s.valid) (arg : Incoming s.heap s.outer s.rows a.allocation)
    (ok : if active then Accepted s a.allocation k else k = s)
    (place : Region r a s k body active) :
    Agreement.take (project src dst a r s k body later flag) a (some dst) (active = true) := by
  have after : k.valid := by
    split at ok
    · exact ok.1
    · exact ok.symm ▸ valid
  have outside : ∀ w ∈ k.rows, ¬sameAllocation r.allocation.base w.base := by
    split at ok
    · obtain ⟨t,_,grown⟩ := ok.2.2.2.1
      intro w hit
      rw [grown,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact place.outside w old
      · exact place.apart
    · rw [ok]
      exact place.outside
  refine ⟨⟨current,arg.full⟩,?_,dest dst r s k,by simp [project],rfl,
    place.mutable,place.valid,place.live,place.size,slotsClear arg place.apart,
    ⟨place.same,place.current,place.present⟩,inventory valid place.outside,
    inventory (k := k) (dst := dst) after outside,by simp [list],?_,?_⟩
  · intro no
    have same : k = s := by simpa [no] using ok
    subst k
    obtain ⟨v,found,len⟩ := arg.full.1.2.2.2
    have base : Production.origin a.allocation.base = a.allocation.base := by
      simp [Production.origin,← arg.full.1.1]
    exact ⟨by simpa [no,project] using place.events,current,v,by simpa [base,project] using found,
      by simp [arg.full.1.1,len]⟩
  · intro yes
    have hit : Accepted s a.allocation k := by simpa [yes] using ok
    obtain ⟨t,_,grown⟩ := hit.2.2.2.1
    have owner := (hit.1.owned (Flow.successor a.allocation t) (by simp [grown])).1.1
    exact ⟨Flow.successor a.allocation t,⟨⟨rfl,rfl⟩,owner,expired current arg hit,by simpa [yes,project] using place.events⟩,grown⟩
  · intro no
    have same : k = s := by simpa [no] using ok
    subst k
    rfl

theorem guardValue {d : Contracts.Demand} {x : Contracts.Rows.Path}
    (named : ∀ test, d.clause.test = some test → ∃ o, flag = some o ∧
      o.name = test.name ∧ x.value = some o.value) :
    Agreement.matchesGuard flag d.clause.test ↔ d.active (Contracts.Rows.outcome x) := by
  cases e : d.clause.test with
  | none => simp [Agreement.matchesGuard,Contracts.Demand.active,e]
  | some test =>
    obtain ⟨o,rfl,name,value⟩ := named test e
    simp [Agreement.matchesGuard,Contracts.Demand.active,e,Contracts.Rows.outcome,value,name]
    exact eq_comm

-- Use the actual descriptor location and the procedure's named result
-- for the generic demand. Extra inputs or other effects on the same
-- storage must be accounted for separately.
theorem fromCall {α : Type} {p x d vars n} {actuals : List (Operand α)} {cells}
    (checked : Contracts.Rows.Checked p x d)
    (call : prepare p d vars n actuals = some ⟨a.allocation,(r.localSlot,r.path)⟩)
    (target : d.destination = some dst)
    (opened : read s.heap cells (r.localSlot,r.path) = some s)
    (current : a.current s.heap) (valid : s.valid)
    (arg : Incoming s.heap s.outer s.rows a.allocation)
    (ran : Sequence dst.binder a.allocation s (x.actions d.input.binder) k)
    (place : Region r a s k body (d.active (Contracts.Rows.outcome x)))
    (named : ∀ test, d.clause.test = some test → ∃ o, flag = some o ∧
      o.name = test.name ∧ x.value = some o.value) :
    read k.heap (put cells (r.localSlot,r.path) k) (r.localSlot,r.path) = some k ∧
    requirement (project d.input dst a r s k body later flag) (input d.input a) d := by
  obtain ⟨takeKind,_,dest',_,dstEq,list,_,_⟩ := prepared call
  rw [target] at dstEq
  cases dstEq
  have result := checkedTransfer checked takeKind target list valid arg ran
  have law := takeRule (src := d.input) (later := later) (flag := flag)
    list current valid arg result place
  refine ⟨(returned checked call target opened valid arg ran).2.1,?_,?_,?_,?_⟩
  · intro b hit
    have hb : b = a := List.mem_singleton.mp hit
    subst b
    obtain ⟨v,found,len⟩ := arg.full.1.2.2.2
    have base : Production.origin a.allocation.base = a.allocation.base := by
      simp [Production.origin,← arg.full.1.1]
    exact ⟨current,v,by simpa [project,base] using found,by simp [arg.full.1.1,len]⟩
  · intro _
    refine ⟨?_,by simp [independent,parts,input]⟩
    intro y hit different u mu v mv same
    simp only [project,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with eq | eq
    · exact different (congrArg Argument.component eq)
    · subst y
      obtain rfl := List.mem_singleton.mp mu
      obtain rfl := List.mem_singleton.mp mv
      exact place.apart ⟨same.1.symm,same.2.symm⟩
  · intro test binds
    obtain ⟨o,identified,key,_⟩ := named test binds
    exact ⟨o,identified,key⟩
  · rw [← propext (guardValue (d := d) (x := x) named)] at law
    simp only [takeKind,target]
    exact law

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
