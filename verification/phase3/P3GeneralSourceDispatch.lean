import P3GeneralSourceJobs

/- There is one rule for calls to source bodies, including library
   procedures, specializations and selected callbacks. Derive it from
   the reviewed graph. Neither a name-based summary nor a test run
   supplies the semantics of a library call. -/
namespace Production.Standard.General.Source.Raw.Compile.Dispatch
open PartC (Callee)
open Check Equations Sequence.Fold Resolved.Core
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command} {a : Catalog.Answers}

-- Quantify over completed instance graphs, independently of the depth
-- chosen by the finite reader. All successful depths give the same
-- table of ordinary members with their concrete substitutions.
def Graph (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (ms : Members s cmd) : Prop :=
  ∃ base more, primary s a cmd = some base ∧
    Body.Generated a (seeds a base) more ∧
    (∀ x ∈ more, ∃ m ∈ base, m.key = x.1.head.key.1 ∧
      (m.code ≠ none → Types.receivesCallback x.1.head)) ∧
    covered a ms ∧ ms = base.map (extendMember more)

theorem exactGraph {ms : Members s cmd} :
    Graph s a cmd ms ↔ ∃ n, entriesAt s a cmd n = some ms := by
  simp only [entriesAt,populate,Bind.bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨base,more,read,⟨n,formed⟩,reg,good,rfl⟩
    refine ⟨n,base,read,_,⟨more,formed,(),?_,rfl⟩,(),by simp [guard,good],rfl⟩
    simpa [guard,List.all_eq_true,List.any_eq_true] using reg
  · rintro ⟨n,base,read,_,⟨more,formed,_,reg,rfl⟩,_,good,rfl⟩
    refine ⟨base,more,read,⟨n,formed⟩,?_,by simpa [guard] using good,rfl⟩
    simpa [guard,List.all_eq_true,List.any_eq_true] using reg

theorem uniqueGraph {xs ys : Members s cmd} (x : Graph s a cmd xs)
    (y : Graph s a cmd ys) : xs = ys := by
  obtain ⟨b,r,h,g,_,_,rfl⟩ := x
  obtain ⟨b',r',h',g',_,_,rfl⟩ := y
  cases Option.some.inj (h.symm.trans h')
  rw [Body.uniqueInstances g g']

def Original (a : Catalog.Answers) (r : Body.Routine s cmd) :=
  Body.routine s a cmd r.key.1 = some r ∨
    ∃ e, Body.specialized s a cmd e = some r ∧ e.head.key = r.key

theorem original {ms : Members s cmd} (graph : Graph s a cmd ms)
    {r} (mem : r ∈ allRows ms) : Original a r := by
  obtain ⟨base,more,read,⟨n,made⟩,_,_,rfl⟩ := graph
  rcases List.mem_append.mp mem with plain|poly
  · obtain ⟨m,inMs,code⟩ := List.mem_filterMap.mp plain
    obtain ⟨m',inside,rfl⟩ := List.mem_map.mp inMs
    have memberAt := (allPrimary read).2.2 m' inside
    obtain ⟨_,_,d,_,_,_,body⟩ := exactKey memberAt
    have source := body _ code
    left
    rw [Body.Routine.key,(Body.origin source).2.1]
    exact source
  · obtain ⟨⟨e,v⟩,inside,eq⟩ := List.mem_map.mp poly
    cases eq
    obtain ⟨m,inMs,here⟩ := List.mem_flatMap.mp inside
    obtain ⟨m',_,rfl⟩ := List.mem_map.mp inMs
    have source : Body.specialized s a cmd e = some v :=
      (Body.checked made (by simp [Body.genuine])).1 _ (List.mem_filter.mp here).1
    exact .inr ⟨e,source,by rw [Body.Routine.key,(Body.specializedOrigin source).1]⟩

theorem fixed {r : Body.Routine s cmd} (source : Original a r) (saved) :
    (r.attach saved).head = r.proc.head ∧ (r.attach saved).form = r.proc.form := by
  rcases source with ordinary|⟨e,made,_⟩
  · exact sameBody ordinary saved
  obtain ⟨h,_,_,_,_,_,_,_,_,_,_,_,all⟩ := Body.specializedOrigin made
  exact ⟨(all saved).1.trans h.symm,(all saved).2⟩

-- Comparing slots in the graph is equivalent to comparing the
-- declaration head itself, including all labels, modes and results.
theorem equalHead {e f : Direct} (yes : Body.agreesWith e f) :
    e.head = f.head ∧ e.selection = f.selection := by
  simp only [Body.agreesWith,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨⟨key,sel⟩,kind⟩,cc⟩,ps⟩,rs⟩ := yes
  have ip := congrArg (List.map fun (p : String × PartC.Site × Parameter Ground) =>
    Linking.Formal.mk p.1 p.2.1 p.2.2) ps
  have op := congrArg (List.map fun (p : Ground × Option (String × PartC.Site)) =>
    Result.mk p.1 p.2) rs
  simp [Body.inputs,Function.comp_def] at ip
  simp [Body.headerOutputs,Function.comp_def] at op
  refine ⟨?_,sel⟩
  change Linking.Head.mk e.head.key e.head.pureFn e.head.convention
    e.head.inputs e.head.outputs = f.head
  rw [key,kind,cc,ip,op]

private theorem requested {a : Catalog.Answers} {base : Members s cmd} {more : Body.Instances s cmd}
    {r} (caller : r ∈ allRows (base.map (extendMember more))) {e} (use : e ∈ r.required)
    (poly : e.selection.isSome) : e ∈ Body.requests (seeds a base) more := by
  refine List.mem_filter.mpr ⟨?_,poly⟩
  rcases List.mem_append.mp caller with plain|spec
  · obtain ⟨m,inside,code⟩ := List.mem_filterMap.mp plain
    obtain ⟨m',here,rfl⟩ := List.mem_map.mp inside
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r,List.mem_filterMap.mpr ⟨m',here,code⟩,use⟩))
  · obtain ⟨t,inside,rfl⟩ := List.mem_map.mp spec
    obtain ⟨m,here,has⟩ := List.mem_flatMap.mp inside
    obtain ⟨m',_,rfl⟩ := List.mem_map.mp here
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,(List.mem_filter.mp has).1,use⟩)

-- A later caller may have a different argument order from the first
-- caller that requested this instance. Neither the order nor the key
-- alone suffices to establish the signature.
theorem checkedSelection {ms : Members s cmd} (graph : Graph s a cmd ms)
    {e} (use : (∃ caller ∈ allRows ms, e ∈ caller.required) ∨
      ∃ m ∈ declaredNotes a ms, m.request = some e)
    (poly : e.selection.isSome) :
    ∃ r ∈ allRows ms, r.proc.head = e.head ∧
      ∃ f, Body.specialized s a cmd f = some r ∧ f.selection = e.selection := by
  obtain ⟨base,more,_,⟨n,made⟩,inserted,_,rfl⟩ := graph
  obtain ⟨formed,_,matchAll⟩ := Body.checked made (by simp [Body.genuine])
  have needed : e ∈ Body.requests (seeds a base) more := by
    rcases use with ⟨caller,inside,call⟩ | ⟨m,inside,hit⟩
    · exact requested inside call poly
    · have seen : m ∈ declaredNotes a base := by
        simpa only [declaredNotes,List.flatMap_map,Function.comp_def,extendMember] using inside
      exact List.mem_filter.mpr ⟨List.mem_append_left _
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨m,seen,hit⟩)),poly⟩
  obtain ⟨t,mem,pair⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp matchAll e needed)
  obtain ⟨m,here,eq,_⟩ := inserted _ mem
  have proof := formed _ mem
  obtain ⟨head,sel⟩ := equalHead pair
  refine ⟨t.2,?_,(Body.specializedOrigin proof).1.trans head.symm,t.1,proof,sel.symm⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨t,List.mem_flatMap.mpr
    ⟨extendMember more m,List.mem_map_of_mem here,List.mem_filter.mpr
      ⟨mem,beq_iff_eq.mpr eq.symm⟩⟩,rfl⟩)

theorem instantiated {ms : Members s cmd} (graph : Graph s a cmd ms)
    {caller} (inside : caller ∈ allRows ms) {e} (use : e ∈ caller.targets)
    (poly : e.selection.isSome) :
    ∃ r ∈ allRows ms, r.proc.head = e.head ∧
      ∃ f, Body.specialized s a cmd f = some r ∧ f.selection = e.selection :=
  checkedSelection graph (.inl ⟨caller,inside,Body.Routine.requiresCall use⟩) poly

def attached (saved : Saved) (r : Body.Routine s cmd) :=
  r.attach (receipts saved r.key)

-- Every substitution of earlier compile-time results leaves the
-- dispatch key, parameter slots and syntactic form unchanged.
theorem matchingAfter {rs : Body.Rows s cmd}
    (formed : ∀ r ∈ rs, Original a r) (saved : Saved) (k : Callee) :
    matching [rs.map (attached saved)] k = (Body.choices rs k).map (attached saved) := by
  simp only [matching,List.flatten_cons,List.flatten_nil,List.append_nil,List.filter_map,Body.choices]
  congr 1
  apply List.filter_congr
  intro r mem
  simp only [Function.comp_apply,attached,(fixed (formed r mem) _).1,Body.Routine.key]
  rfl

theorem permuted {ms xs : Members s cmd} (order : xs.Perm ms) :
    (allRows xs).Perm (allRows ms) :=
  (order.filterMap Member.code).append ((order.flatMap_right Member.more).map Prod.snd)

-- Local meaning for any selected call. Package ordering, callback
-- forwarding and staging do not require separate call semantics.
def Selected (a : Catalog.Answers) (rs : Body.Rows s cmd) (e : Direct) :=
  ∃ r, Original a r ∧ Body.choices rs e.head.key = [r] ∧
    (e.selection.isSome → r.proc.head = e.head) ∧
    ∀ saved,
      let d := attached saved r
      d.head = r.proc.head ∧ d.form = r.proc.form ∧
      ∀ args serial locals, d.head.enter args serial = some locals →
        (table rs saved e.head.key).map (fun f => f e.atCall args serial) =
          Equations.meaning cmd (d.rules e.atCall locals serial) d.form

theorem each {ms xs : Members s cmd}
    (graph : Graph s a cmd ms) (valid : Check.closed ms) (order : xs.Perm ms)
    {r} (caller : r ∈ allRows xs) {e} (use : e ∈ r.targets) :
    Selected a (allRows xs) e := by
  have perm := permuted order
  have formed : ∀ row ∈ allRows xs, Original a row :=
    fun _ mem => original graph (perm.mem_iff.mp mem)
  have used : e.head.key ∈ (allRows ms).flatMap Body.Routine.calls :=
    List.mem_flatMap.mpr ⟨r,perm.mem_iff.mp caller,List.mem_map_of_mem use⟩
  have size := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2
    e.head.key (List.mem_append_right _ used))
  have one : (Body.choices (allRows xs) e.head.key).length = 1 :=
    (perm.filter (fun (b : Body.Routine s cmd) => decide (b.key = e.head.key))).length_eq.trans size
  obtain ⟨row,key⟩ := List.length_eq_one_iff.mp one
  have source := formed row (List.mem_filter.mp (show row ∈ Body.choices (allRows xs) e.head.key
    by rw [key]; exact List.mem_cons_self)).1
  have generic : e.selection.isSome → row.proc.head = e.head := by
    intro chosen
    obtain ⟨other,inside,h,_⟩ := instantiated graph (perm.mem_iff.mp caller) use chosen
    have present : other ∈ Body.choices (allRows xs) e.head.key :=
      List.mem_filter.mpr ⟨perm.mem_iff.mpr inside,
        decide_eq_true (by rw [Body.Routine.key,h])⟩
    rw [key,List.mem_singleton] at present
    exact present ▸ h
  refine ⟨row,source,key,generic,fun saved =>
    ⟨(fixed source _).1,(fixed source _).2,fun args n locals hit => ?_⟩⟩
  have matched := matchingAfter formed saved e.head.key
  rw [key,List.map_cons,List.map_nil] at matched
  exact Equations.selected matched e.atCall hit

theorem prepared {i : Origins.Prepared} {main} {xs : Members s (Requests.project i.command)}
    (ok : Startup.prepare s i = some (main,xs)) :
    ∃ ds, Question.solve s = some ds ∧
      ∀ r ∈ allRows xs, ∀ e ∈ r.targets, Selected (Question.answers ds) (allRows xs) e := by
  obtain ⟨ds,ms,solved,_,read,order,_⟩ := Startup.checked ok
  have ready : review s i = .ready := by
    unfold Startup.prepare at ok
    cases h : review s i <;> rw [h] at ok <;> first | contradiction | rfl
  obtain ⟨ds',ms',answer,also,_,_,_,valid,_⟩ := Check.reviewed ready
  cases Option.some.inj (solved.symm.trans answer)
  cases Option.some.inj (read.symm.trans also)
  exact ⟨ds,solved,fun _ inside _ use =>
    each (exactGraph.mpr ⟨_,read⟩) valid (Startup.permutation order) inside use⟩

-- In particular the call equation above cannot hold merely because
-- entry into the procedure or the local equation is undefined.
theorem activation {rs : Body.Rows s cmd} {e} (edge : Selected a rs e)
    (generic : e.selection.isSome) (saved) (args : List Item) (n : Nat)
    (width : e.head.inputs.length = args.length) :
    ∃ r locals term, Body.choices rs e.head.key = [r] ∧ Original a r ∧
      e.head.enter args n = some locals ∧
      let d := attached saved r
      d.head = e.head ∧ d.form = r.proc.form ∧
      Equations.meaning cmd (d.rules e.atCall locals n) d.form = some term ∧
      (table rs saved e.head.key).map (fun f => f e.atCall args n) = some term := by
  obtain ⟨r,origin,one,choice,all⟩ := edge
  obtain ⟨same,form,body⟩ := all saved
  have head := same.trans (choice generic)
  let d := attached saved r
  have bound : ∃ locals, e.head.enter args n = some locals := by
    simp [Linking.Head.enter,width]
  obtain ⟨locals,entered⟩ := bound
  have hit : d.head.enter args n = some locals := by rw [show d.head = _ from head,entered]
  exact ⟨r,locals,_,one,origin,entered,head,form,d.called e.atCall hit,
    (body args n locals hit).trans (d.called e.atCall hit)⟩

end Production.Standard.General.Source.Raw.Compile.Dispatch
