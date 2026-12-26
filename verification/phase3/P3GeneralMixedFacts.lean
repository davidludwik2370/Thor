import P3GeneralMixedCoverage

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

theorem settled {p n script r pos row keys tail site w}
    (hit : attempt p n script = some r) (paid : r.outstanding = [])
    (atStep : r.trace.events.drop pos = (row,keys)::tail) (charge : (site,w) ∈ keys) :
    Pure.Settlement.Fate (fun _ => False) (Production.origin w.base) (tail.map Prod.fst) :=
  Pure.Settlement.named (accounted hit).2 (by simp [paid]) atStep charge

-- The borrow is constructed from the captured slot. Even after
-- relocation of the parent or reissue of a child it is never silently
-- refreshed from the current cursor or heap.
theorem delivered {s : Suspended} {n call nextState}
    (entered : enter s n call = some nextState) :
    ∃ vs, nextState.current = .call call.target call.site vs ∧
      nextState.serial = n ∧ call.args.length = vs.length ∧
      ∀ (i : Nat) (u : Actual), call.args[i]? = some (.slice u) →
        ∃ value a b, vs[i]? = some value ∧ referent s.cursor s.views u.use.key [] = some a ∧
          location value = some b ∧ b.localSlot = a.localSlot ∧ b.lineage = a.lineage ∧
          b.epoch = a.epoch ∧ (∀ h, b.current h ↔ a.current h) ∧
          (if u.linear then b = a ∧ a.epoch.isSome ∧ a.allocation.owner = a.epoch
           else b.allocation = Core.Fixed.borrow a.allocation ∧ b.allocation.owner = none) := by
  obtain ⟨facts,seen,entered⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨vs,inputs,entered⟩ := Option.bind_eq_some_iff.mp entered
  cases entered
  obtain ⟨length,position⟩ := Origins.position inputs
  refine ⟨vs,rfl,rfl,length,?_⟩
  intro i u found
  have bound : i < vs.length := length ▸ (List.getElem?_eq_some_iff.mp found).choose
  have arg := position i
  rw [found,List.getElem?_eq_getElem bound] at arg
  obtain ⟨a,here,ok⟩ := Option.bind_eq_some_iff.mp
    (show (referent s.cursor s.views u.use.key []).bind (offer u) = some vs[i] from arg)
  obtain ⟨b,loc,held⟩ := offered ok
  exact ⟨_,a,b,List.getElem?_eq_getElem bound,here,loc,held⟩

theorem noRefresh {s : Suspended} {n call nextState}
    (entered : enter s n call = some nextState) {i : Nat} {u : Actual}
    (actual : call.args[i]? = some (.slice u)) {v : Snapshot} (held : s.views.lookup u.use.key = some (.row v))
    {t} (ticket : v.child.owner = some t) :
    ∃ vs x b, nextState.current = .call call.target call.site vs ∧ vs[i]? = some x ∧
      location x = some b ∧ b.lineage = [Origins.localAt v.parent] ∧
      b.epoch = some t ∧ ∀ h, ¬b.current (Flow.reissue h (Production.origin v.child.base) t) := by
  obtain ⟨vs,callAt,_,_,placed⟩ := delivered entered
  obtain ⟨x,a,b,found,atSlot,loc,_,through,tix,live,_⟩ := placed _ u actual
  obtain ⟨epoch,base,_,_,_,parent⟩ := snapshot held atSlot
  have stale := Lifetime.expired (old := a) (congrArg Production.origin base) (epoch.trans ticket)
  exact ⟨vs,x,_,callAt,found,loc,through.trans parent,tix.trans (epoch.trans ticket),
    fun h fresh => stale h ((live _).mp fresh)⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
