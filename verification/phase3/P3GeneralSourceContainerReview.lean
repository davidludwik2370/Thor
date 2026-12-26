import P3GeneralSourceContainerCalls
import P3RowEffects
import P3GeneralRowAgreement

namespace Production.Standard.General.Source.Raw.Check.Container
open PartC (Site)
open Sequence.Fold Reference.Surface.Ownership Contracts.Rows
set_option autoImplicit false

variable {s : Universe} {a : Catalog.Answers} {k : Site}
variable {r : Rule} {proc : Procedure}

-- The clauses, interface, parameters and block must belong to the same
-- source declaration. The block rule receives no promises as input.
theorem original (hit : read s a k = some r) :
    ∃ d tags, declared s a k = some d ∧ annotations d = some tags ∧
    Written.selected k tags = some (some r.clauses) ∧
    Types.signature s a k = some r.head ∧
    Incoming.Ports.Matches (Written.layouts s a) r.head r.api ∧
    Contracts.resolve r.api r.clauses = some r.summary := by
  unfold read at hit
  obtain ⟨d,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tags,attr,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨(_|cs),selected,hit⟩ := Option.bind_eq_some_iff.mp hit
  · contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨h,sig,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨i,matched,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,good,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨d,tags,found,attr,selected,sig,Written.matchesPorts matched _,good⟩

theorem projected (hit : project s a k = some proc) :
    ∃ r d xs, read s a k = some r ∧ declared s a k = some d ∧
      environment r = some proc.env ∧ proc.obligations = r.summary.demands ∧
      block d = some xs ∧ body (weight d) proc.env (lines xs) = some proc.code := by
  unfold project at hit
  obtain ⟨r,source,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,decl,hit⟩ := Option.bind_eq_some_iff.mp hit
  unfold compile at hit
  obtain ⟨env,localEnv,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨xs,nodes,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨code,steps,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨r,d,xs,source,decl,localEnv,rfl,nodes,steps⟩

-- The same Checked witness is consumed by the storage rules for
-- insertion, draining and consuming. A changed guard changes the
-- obligation on the path, never which branch the caller took.
theorem checked {paths x} (hit : project s a k = some proc)
    (ok : audit proc = some []) (run : exits proc = some paths) (present : x ∈ paths) :
    ∃ r, read s a k = some r ∧ ∀ d ∈ r.summary.demands, Contracts.Rows.Checked proc x d := by
  obtain ⟨rule,_,_,source,_,_,claims,_,_⟩ := projected hit
  exact ⟨rule,source,fun d h => ⟨ok,claims.symm ▸ h,paths,run,present⟩⟩

-- Filtering by the physical capacity cannot invent a path.
theorem selected {ps f c actual} (hit : prepare ps f c = .ok actual) :
    actual.paths = c.paths.filter (fits ps f c) := by
  unfold prepare at hit
  split at hit
  · contradiction
  · cases hit; rfl

-- The receiver's declared capacity constrains the same path that
-- determines ownership. Zero capacity and a full list both give zero.
theorem inlineOutcome {ps f c actual x atCall src target success n}
    (hit : prepare ps f c = .ok actual) (reach : x ∈ actual.paths)
    (op : Action.mk atCall src (.append target success) ∈ x.log)
    (limited : ps.params.lookup target = some n) :
    x ∈ c.paths ∧ ∃ u size, c.inputs.lookup target = some u ∧
      f.vars.lookup u.key = some (.list size n) ∧ size ≤ n ∧ success = decide (size < n) := by
  rw [selected hit] at reach
  obtain ⟨mem,same⟩ := List.mem_filter.mp reach
  have yes := List.all_eq_true.mp same _ op
  simp only [limited] at yes
  cases use : c.inputs.lookup target with
  | none => simp [use] at yes
  | some u =>
    cases cell : f.vars.lookup u.key with
    | none => simp [use,cell] at yes
    | some v =>
      cases v <;> simp [use,cell] at yes
      rename_i size cap
      obtain ⟨⟨rfl,ok⟩,b⟩ := yes
      exact ⟨mem,u,size,rfl,cell,ok,b⟩

theorem complete {p frames} (hit : inspect p = .ok frames) :
    (∀ f ∈ p.helpers, Contracts.Rows.audit f.2 = some []) ∧
    Batch.walkWith (step p.places) (select p.places) p.depth p.body {} = .ok frames ∧
    frames ≠ [] ∧ ∀ t ∈ frames, t.pending = [] := by
  unfold inspect at hit
  simp only [Bind.bind,Except.bind] at hit
  split at hit <;> try contradiction
  rename_i u done
  cases u
  split at hit <;> try contradiction
  rename_i xs ran
  by_cases ready : (!xs.isEmpty && xs.all (·.pending.isEmpty)) = true
  · simp [Contracts.require,ready] at hit
    cases hit
    refine ⟨Batch.allHelpers done,ran,?_⟩
    simpa [List.all_eq_true] using ready
  · simp [Contracts.require,ready,Contracts.outside] at hit

theorem fromFile {c name caps} (hit : helper s a c k = some ((name,proc),caps)) :
    project s a k = some proc ∧ ∃ e, resolve s a ⟨c,name,none,[]⟩ = some e ∧ e.site = k := by
  unfold helper at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨e,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,valid,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,made,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simp [guard] at valid
  exact ⟨made,e,found,valid.1⟩

-- Every projected helper (including an unused one) passed its body
-- check. An unrelated declaration cannot authorize a call by spelling.
theorem linked {dir p frames keys main name}
    (chosen : program s a dir = some p) (hit : inspect p = .ok frames)
    (entry : executable s a dir = some main) (all : active s a = some keys) :
    ((name,proc) ∈ p.helpers ↔ ∃ k ∈ keys, k ≠ main.1 ∧ ∃ caps,
      helper s a main.1 k = some ((name,proc),caps)) ∧
    ((name,proc) ∈ p.helpers → Contracts.Rows.audit proc = some [] ∧
      ∃ k ∈ keys, project s a k = some proc ∧
        ∃ e, resolve s a ⟨main.1,name,none,[]⟩ = some e ∧ e.site = k) := by
  suffices iff : (name,proc) ∈ p.helpers ↔ ∃ k ∈ keys, k ≠ main.1 ∧ ∃ caps,
      helper s a main.1 k = some ((name,proc),caps) by
    refine ⟨iff,fun inside => ?_⟩
    obtain ⟨key,mem,_,_,made⟩ := iff.mp inside
    exact ⟨(complete hit).1 _ inside,key,mem,fromFile made⟩
  unfold program at chosen
  rw [entry] at chosen
  obtain ⟨_,eq,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  cases eq
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,activeAt,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  cases Option.some.inj (all.symm.trans activeAt)
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  cases chosen
  constructor
  · intro inside
    obtain ⟨⟨⟨n,p⟩,caps⟩,mem,eq⟩ := List.mem_map.mp inside
    cases eq
    obtain ⟨k,filtered,made⟩ := List.mem_filterMap.mp mem
    obtain ⟨m,other⟩ := List.mem_filter.mp filtered
    exact ⟨k,m,by simpa using other,caps,made⟩
  · rintro ⟨k,m,other,caps,read⟩
    exact List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨k,List.mem_filter.mpr ⟨m,by simpa⟩,read⟩,rfl⟩

end Production.Standard.General.Source.Raw.Check.Container
