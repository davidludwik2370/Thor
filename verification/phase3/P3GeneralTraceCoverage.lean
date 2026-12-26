import P3GeneralTraceSource

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Agreement Agreement.Activation
set_option autoImplicit false

variable {pkg : Package} {fuel report} {sample : Sample}
    {zs : List (Point (project pkg))} {q : Config (project pkg)}
    {i : Nat} {e : Flow.Move (project pkg).machine}

-- The order of the frames is the order of entry, not the order
-- of return. Every visit contributes exactly its own measurement.
theorem indexed (ran : review pkg fuel = some report)
    (done : walk (project pkg) fuel (beginAt pkg) = some (zs,report.receipt.answer))
    (j : Nat) :
    ((calls pkg zs)[j]?.bind (measure pkg zs)) = report.frames[j]? ∧
    (calls pkg zs).length = report.frames.length := by
  obtain ⟨_,_,zs',recorded,agree⟩ := reviewed ran
  rw [done] at recorded
  cases recorded
  have point := congrArg (fun xs => xs[j]?) agree
  simp only [List.getElem?_map] at point
  refine ⟨?_,by simpa using congrArg List.length agree⟩
  cases left : (calls pkg zs)[j]? <;> cases right : report.frames[j]? <;>
    simp_all only [Option.map_none,Option.map_some,Option.bind_none,Option.bind_some,
      Option.some.injEq] <;> contradiction

theorem everyVisit (ran : review pkg fuel = some report)
    (done : walk (project pkg) fuel (beginAt pkg) = some (zs,report.receipt.answer))
    (point : zs[i]? = some (q,e)) {x}
    (entry : identify (p := project pkg) q = some x) :
    ∃ (j : Nat) (frame : Sample), (calls pkg zs)[j]? = some i ∧ report.frames[j]? = some frame ∧
      measure pkg zs i = some frame ∧ frame.site = x := by
  have mem : i ∈ calls pkg zs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp point).choose,?_⟩
    simp [point,entry]
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have exactPos := indexed ran done j
  have paired := exactPos.1
  rw [atIndex,Option.bind_some] at paired
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [exactPos.2] at lt
  rw [List.getElem?_eq_getElem lt] at paired
  refine ⟨j,_,atIndex,List.getElem?_eq_getElem lt,paired,?_⟩
  unfold measure at paired
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp point).choose,
    (List.getElem?_eq_some_iff.mp point).choose_spec] at paired
  obtain ⟨y,seen,rest⟩ := Option.bind_eq_some_iff.mp paired
  rw [entry] at seen
  cases seen
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  exact (congrArg Sample.site (Option.some.inj rest)).symm

-- These fields of Holds follow from execution, with no assumption
-- that the remaining contract clauses have already been established.
theorem witnessed (ran : review pkg fuel = some report)
    (inside : sample ∈ report.frames) :
    let f := sample.frame
    connected f.before f.body ∧ finish f.before f.body = f.after ∧
    connected f.after f.later ∧ authorized (f.body ++ f.later) ∧
    ∀ o, f.flag = some o → o.call = sample.site.id.call ∧
      o.activation = sample.site.id.serial ∧ o.result.life = .local sample.site.id.serial := by
  obtain ⟨_,_,q,t,last,xs,ys,run,same,i,suffix⟩ := observedCall ran inside
  obtain ⟨_,a,b,c,_⟩ := endpoints run.ran
  obtain ⟨_,_,_,_,_,_,_,all,_⟩ := historyOf (reviewed ran).1
  dsimp only
  rw [same]
  refine ⟨a,b,c,?_,fun o flag => issued flag⟩
  change authorized (xs ++ ys)
  rw [suffix]
  intro row mem
  obtain ⟨pair,paired,rfl⟩ := List.mem_map.mp mem
  exact all _ (List.mem_map_of_mem (List.mem_of_mem_drop paired))


-- This is a use of a contract obligation. Establishing it for all
-- executions is stronger than obtaining one frame or a summary.
theorem actualDemand (ran : review pkg fuel = some report)
    (inside : sample ∈ report.frames) {s}
    (declared : sample.unit.summary = some s)
    (validated : ∀ u ∈ pkg.units, ∀ terms, u.summary = some terms →
      checks (project pkg) (modules pkg) u.sig (procedure u) terms)
    {d} (requested : d ∈ s.demands) :
    ∃ x ∈ sample.frame.inputs, x.component = d.input ∧ requirement sample.frame x d := by
  obtain ⟨u,target,q,t,k,xs,ys,measurement,frame,_⟩ := observedCall ran inside
  have certified := validated _ u s declared sample.site target.symm q t k xs ys measurement.ran
  rw [frame]
  exact certified.2.inputs d requested

end Production.Standard.General.History.SourcePlace.Calls.Replay
