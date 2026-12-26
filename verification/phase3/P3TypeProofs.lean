import P3PackageProofs
import P3CallProofs

/- Properties of the independent typed package judgment. All parameters
   here vary, including site, declarations, actual arguments and layout. -/
namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

-- An existing type binding can neither be shadowed nor forgotten by
-- unification, including when a later pair has a different variable.
theorem retains {vars pair next} (ok : unify vars pair = some next)
    {name ty} (bound : vars.lookup name = some ty) : next.lookup name = some ty := by
  rcases pair with ⟨expected,got⟩
  cases expected with
  | formal k =>
    cases h : vars.lookup k with
    | none =>
      have diff : name ≠ k := by intro eq; subst k; rw [h] at bound; contradiction
      simp [unify,h,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rfl⟩ := ok
      have ne : (name == k) = false := by simpa using diff
      simp [List.lookup,ne,bound]
    | some t =>
      simp [unify,h,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,rfl⟩ := ok
      exact bound
  | _ =>
    simp [unify,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact bound

theorem consistent {vars name got next} (ok : unify vars (.formal name,got) = some next) :
    next.lookup name = some got ∧ got.plain := by
  cases h : vars.lookup name with
  | none =>
    simp [unify,h,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,plain,rfl⟩ := ok
    exact ⟨by simp,plain⟩
  | some t =>
    simp [unify,h,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,plain,rfl,rfl⟩ := ok
    exact ⟨h,plain⟩

theorem retainedByAll {pairs : List (Ty × Ty)} {vars next name ty}
    (all : pairs.foldlM unify vars = some next)
    (bound : vars.lookup name = some ty) : next.lookup name = some ty := by
  induction pairs generalizing vars with
  | nil => cases all; exact bound
  | cons p more ih =>
    rw [List.foldlM_cons] at all
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp all
    exact ih rest (retains step bound)

-- Every occurrence of a type parameter is bound to that same actual
-- type in the final substitution, including non-adjacent repetitions.
theorem allBindings {pairs : List (Ty × Ty)} {vars next name ty}
    (all : pairs.foldlM unify vars = some next)
    (occurs : (.formal name,ty) ∈ pairs) : next.lookup name = some ty ∧ ty.plain := by
  induction pairs generalizing vars with
  | nil => contradiction
  | cons p more ih =>
    rw [List.foldlM_cons] at all
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp all
    rcases List.mem_cons.mp occurs with rfl | found
    · exact ⟨retainedByAll rest (consistent step).1,(consistent step).2⟩
    · exact ih rest found

theorem exactSpecialization {h args i} (ok : specialize h args = some i) :
    i.head.params.map (·.2.ty) = args ∧ i.actual = args ∧
    i.head.symbol = h.symbol ∧ i.head.body = h.body ∧
    h.result.mapM (replaceTy i.vars) = some i.head.result := by
  simp [specialize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,vars,_,ps,_,res,ret,_,_,⟨params,_⟩,rfl⟩ := ok
  exact ⟨params,rfl,rfl,rfl,ret⟩

theorem outputBindings {h args i} (ok : specialize h args = some i) :
    h.outputs.mapM (fun r => do pure {r with ty := ← replaceTy i.vars r.ty}) =
      some i.head.outputs ∧ ∀ r ∈ i.head.outputs, r.ty.plain := by
  simp [specialize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,mapped,⟨_,plain⟩,rfl⟩ := ok
  exact ⟨mapped,plain⟩

theorem parameterBinding {h args i k t} (ok : specialize h args = some i)
    (ordinary : h.dependent = none)
    (occurs : (.formal k,t) ∈ (h.params.map (·.2.ty)).zip args) :
    i.vars.lookup k = some t ∧ t.plain := by
  simp [specialize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,vars,substOK,ps,_,res,_,_,_,_,rfl⟩ := ok
  simp only [Header.bindTypes,ordinary] at substOK
  exact allBindings substOK occurs

theorem stored {bits field value result} (ok : insertField bits (field,value) = some result) :
    result.length = bits.length ∧
    ∃ v, encode value = some v ∧ v.ty = field.ty.name ∧ v.references = [] ∧
      (result.drop field.offset).take field.ty.width = v.bits ∧
      result.take field.offset = bits.take field.offset ∧
      result.drop (field.offset + field.ty.width) = bits.drop (field.offset + field.ty.width) := by
  simp [insertField,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨v,enc,⟨ty,width,refs,bound⟩,rfl⟩ := ok
  have before : (bits.take field.offset).length = field.offset := by
    rw [List.length_take]; omega
  refine ⟨?_,v,enc,ty,refs,?_,List.take_left' before,?_⟩
  · rw [List.length_append,before,List.length_append,width,List.length_drop]
    omega
  · rw [List.drop_left' before,List.take_left' width]
  · rw [← List.drop_drop,List.drop_left' before,List.drop_left' width]

end Production.Standard.Calls

namespace Production.Standard.Packages
open PartC Calls
set_option autoImplicit false

private theorem fromBatch {rs us batch}
    (ok : (us : List Use).mapM (fun u => do pure (u.key,← instantiate rs u)) =
      some batch) (item) (mem : item ∈ batch) :
    ∃ u ∈ us, item.1 = u.key ∧ instantiate rs u = some item.2 := by
  induction us generalizing batch with
  | nil => cases ok; contradiction
  | cons u us ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,f,⟨hf,rfl⟩,rest,hr,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨u,List.mem_cons_self,rfl,hf⟩
    · obtain ⟨v,hv,hk,inst⟩ := ih hr h
      exact ⟨v,List.mem_cons_of_mem _ hv,hk,inst⟩

-- Every addition to the closed call graph comes from a type-correct
-- specialization of a declared recipe, including nested default bodies.
theorem origin {rs n fs us result}
    (ok : closure rs n fs us = some result) (item) (mem : item ∈ result) :
    item ∈ fs ∨ ∃ u : Use, item.1 = u.key ∧ instantiate rs u = some item.2 := by
  induction n generalizing fs us with
  | zero =>
    cases us with
    | nil => cases ok; exact .inl mem
    | cons => contradiction
  | succ n ih =>
    cases us with
    | nil => cases ok; exact .inl mem
    | cons a rest =>
      rw [closure] at ok <;> try simp
      obtain ⟨batch,built,step⟩ := Option.bind_eq_some_iff.mp ok
      rcases ih step with inside | later
      · rcases List.mem_append.mp inside with root | added
        · exact .inl root
        · obtain ⟨u,_,key,inst⟩ := fromBatch built item added
          exact .inr ⟨u,key,inst⟩
      · exact .inr later

theorem installed {pages paths prog} (ok : elaborate pages paths = some prog) :
    (prog.code.map Prod.fst).Nodup ∧
    (∀ u ∈ requestsOf prog.code, ∃ f, prog.code.lookup u.key = some f ∧
      f.head.symbol = u.symbol ∧ f.head.params.map (·.2.ty) = u.args) ∧
    (∀ item ∈ prog.templates, ∃ member ∈ prog.code, member.2.head.symbol = item.1) := by
  simp [elaborate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,_,_,r,_,rs,_,roots,_,fs,_,distinct,compiled,_,present,rfl⟩ := ok
  refine ⟨distinct,?_,?_⟩
  · intro u hu
    have seen := present u hu
    cases hit : fs.lookup u.key with
    | none => simp [hit] at seen
    | some f =>
      refine ⟨f,rfl,?_⟩
      simpa [hit] using seen
  · rintro ⟨k,r⟩ h
    obtain ⟨inside,ok⟩ := List.mem_filter.mp h
    obtain ⟨name,f,hf,sym⟩ := compiled k r inside (by simpa using ok)
    exact ⟨(name,f),hf,sym⟩

-- Once a generic call has evaluated its actuals, the selected
-- function receives exactly those values in parameter order.
theorem specializedCall {pages paths prog} (ok : elaborate pages paths = some prog)
    (u : Use) (inside : u ∈ requestsOf prog.code)
    (s : State) (todo pending outer) (args rest : List Datum)
    (arity : args.length = u.args.length)
    (ready : s.frame.stack = args.reverse ++ rest) :
    ∃ g, prog.code.lookup u.key = some g ∧ g.head.symbol = u.symbol ∧
      g.head.params.map (·.2.ty) = u.args ∧
      advance s (.call u.atCall u.key u.args.length) todo pending outer prog.code =
        some (.advance u.atCall none ⟨activate g args,
          {s.frame with stack := rest,scopes := ⟨todo,pending⟩::outer}::s.saved⟩) := by
  obtain ⟨g,hit,sym,ps⟩ := (installed ok).2.1 u inside
  refine ⟨g,hit,sym,ps,?_⟩
  have size : g.head.params.length = args.length := by
    simpa [arity] using congrArg List.length ps
  rw [← arity]
  exact dispatch hit s u.atCall todo pending outer args rest size ready

end Production.Standard.Packages
