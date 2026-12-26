import P3AttrProofs

namespace Production.Standard.Attributes
open PartC Calls
set_option autoImplicit false

-- Later statements may forget a value, but never an already recorded
-- operation. This includes a branch which restores an earlier stack.
theorem retained (s : Analysis) (ks : List Step) (e : Effect) (before : e ∈ s.effects) :
    e ∈ (inspectSteps s ks).effects := by
  cases ks with
  | nil => exact before
  | cons k tail =>
    rw [inspectSteps]
    apply retained
    cases k with
    | required p ty residual body =>
      cases residual
      · exact before
      · exact retained s body e before
    | retained _ body | candidate _ _ _ _ body => exact retained s body e before
    | short skip rhs =>
      simp only [visit]
      split
      · exact before
      · exact retained {s with stack := s.stack.drop 1} rhs e before
    | branch p yes no =>
      simp only [visit]
      split
      · exact retained {s with stack := s.stack.drop 1} yes e before
      · exact retained {s with stack := s.stack.drop 1} no e before
      · exact List.mem_append_left _ before
    | loop _ _ _ | again _ _ _ =>
      simp only [visit]
      split <;> simp [before]
    | format action => cases action <;> simp [visit,Analysis.note,before]
    | _ => simp [visit,Analysis.note,Analysis.assign,before]
termination_by sizeOf ks

inductive Immediate : Step → Prop where
  | built (p : Site) (dest : Gather.Shape) : Immediate (.gather p (.seal dest))
  | produced (p : Site) (op : Series.Op) (alloc : op.allocates = true) : Immediate (.series p op)
  | formatted (p n manual) : Immediate (.format (.finish p n manual))
  | make (p slot count) : Immediate (.create p slot count)
  | release (p slot deferred) : Immediate (.free p slot deferred)

theorem direct {k : Step} (kind : Immediate k) (s : Analysis) (code : List Step)
    (hit : k ∈ code) : ∃ p, Effect.operation p ∈ (inspectSteps s code).effects := by
  induction code generalizing s with
  | nil => contradiction
  | cons h tail ih =>
    rw [inspectSteps]
    rcases List.mem_cons.mp hit with eq | inside
    · subst h
      cases kind with
      | built p dest =>
        exact ⟨p,retained _ _ _ (by simp [visit,Analysis.note])⟩
      | produced p op alloc =>
        exact ⟨p,retained _ _ _ (by simp [visit,Analysis.note,alloc])⟩
      | formatted p n manual =>
        exact ⟨p,retained _ _ _ (by simp [visit,Analysis.note])⟩
      | make p slot count =>
        exact ⟨created p slot tail,retained _ _ _ (by simp [visit,Analysis.note])⟩
      | release p slot delayed =>
        exact ⟨p,retained _ _ _ (by simp [visit,Analysis.note])⟩
    · exact ih _ inside

-- Use the actual selected function. Neither its position in the body
-- nor the path length from the root is a hypothesis.
theorem checkedBody {fs : Calls.Package} {n root g key loc f}
    (built : draw fs n [] [root] = some g) (ok : examine g root loc = some none)
    (actual : Via fs root key) (selected : fs.lookup key.1 = some f) :
    ∀ k ∈ f.code, ¬ Immediate k := by
  intro k hit kind
  obtain ⟨es,found,noneSeen⟩ := resolvedPath built ok actual
  unfold summarize at found
  rw [selected] at found
  simp only [bind,Option.bind_some,guard] at found
  split at found
  · let facts := (f.head.params.zip key.2).filterMap fun ((_,b),value) =>
      value.map fun v => (b.atName,v)
    obtain ⟨p,seen⟩ := direct kind {facts} f.code hit
    have eq : (inspectSteps {facts} f.code).effects.map (located f.tags) = es :=
      Option.some.inj found
    have mapped := List.mem_map_of_mem (f := located f.tags) seen
    rw [eq] at mapped
    exact noneSeen _ mapped
  · contradiction

private theorem calls {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (complete : xs.mapM f = some ys) {x : α} (member : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons first more ih =>
    rw [List.mapM_cons] at complete
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp complete
    obtain ⟨vs,many,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨v,List.mem_cons_self,one⟩
    · obtain ⟨y,hit,ok⟩ := ih many later
      exact ⟨y,List.mem_cons_of_mem _ hit,ok⟩

def entry (key : String) (f : Calls.Function) : Job :=
  (key,List.replicate f.head.params.length none)

-- No extra graph or acceptance hypothesis. Start from the actual
-- policy check and any selected specialization of an annotated body.
theorem accepted {ps : Policies} {fs : Calls.Package} {key : String} {f : Calls.Function}
    {a : Policy} (clean : allocationIssues ps fs = some [])
    (member : (key,f) ∈ fs) (marked : (f.head.decl,a) ∈ ps) (required : a.free.isSome) :
    ∃ g, draw fs (fs.length+1) [] [entry key f] = some g ∧
      examine g (entry key f) f.head.extent = some none := by
  have present : ps.any (·.2.free.isSome) = true :=
    List.any_eq_true.mpr ⟨_,marked,required⟩
  unfold allocationIssues at clean
  simp only [present,Bool.not_true,Bool.false_eq_true,↓reduceIte] at clean
  obtain ⟨findings,checked,eq⟩ := Option.bind_eq_some_iff.mp clean
  have empty : findings.flatten = [] := Option.some.inj eq
  obtain ⟨issues,here,judged⟩ := calls checked marked
  have absent : issues = [] := (List.flatten_eq_nil_iff.mp empty) issues here
  let targets := fs.filter (·.2.head.decl == f.head.decl)
  have belongs : (key,f) ∈ targets := List.mem_filter.mpr ⟨member,by simp⟩
  have live : targets.isEmpty = false := by
    cases h : targets with
    | nil => rw [h] at belongs; contradiction
    | cons => rfl
  obtain ⟨site,annotated⟩ := Option.isSome_iff_exists.mp required
  simp only [annotated,live,targets,Bool.false_eq_true,↓reduceIte] at judged
  obtain ⟨results,run,returned⟩ := Option.bind_eq_some_iff.mp judged
  have clear : results.filterMap id = [] := (Option.some.inj returned).trans absent
  obtain ⟨issue,found,called⟩ := calls run belongs
  obtain ⟨graph,drew,ok⟩ := Option.bind_eq_some_iff.mp called
  cases issue with
  | none => exact ⟨graph,drew,ok⟩
  | some c =>
    have hit : c ∈ results.filterMap id := List.mem_filterMap.mpr ⟨_,found,rfl⟩
    rw [clear] at hit
    contradiction

theorem noDirectHeapEffect {ps : Policies} {fs : Calls.Package} {key : String} {f callee : Calls.Function}
    {a : Policy} {target : Job} (clean : allocationIssues ps fs = some [])
    (member : (key,f) ∈ fs) (marked : (f.head.decl,a) ∈ ps) (required : a.free.isSome)
    (path : Via fs (entry key f) target) (selected : fs.lookup target.1 = some callee) :
    ∀ k ∈ callee.code, ¬ Immediate k := by
  obtain ⟨_,built,ok⟩ := accepted clean member marked required
  exact checkedBody built ok path selected

end Production.Standard.Attributes
