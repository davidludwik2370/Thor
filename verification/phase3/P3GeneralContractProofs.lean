import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface.Ownership
open PartC Resolved.Core
set_option autoImplicit false

theorem exactTarget {c site key count op}
    (hit : call c site key count = some op) :
    ∃ id, c.targets.lookup key = some id ∧ op = .call site id count := by
  unfold call at hit
  obtain ⟨id,found,h⟩ := Option.bind_eq_some_iff.mp hit
  cases h
  exact ⟨id,found,rfl⟩

-- Source formation and target-specific parameter transport preserve the
-- annotation, including an unused procedure that has no runtime calls.
theorem preservedHeader {c r h platform result}
    (read : sourceHeader c r = some h)
    (linked : Header.transported h platform = some result) :
    result.contract = r.contract ∧ result.head.key = h.head.key := by
  unfold sourceHeader at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  unfold Header.transported at linked
  obtain ⟨_,_,linked⟩ := Option.bind_eq_some_iff.mp linked
  cases linked
  exact ⟨rfl,rfl⟩

-- An explicit clause is resolved against this body's parameters and
-- named result. An inferred summary cannot stand in for that resolution.
theorem explicitBody {names} {h : Header} {d spec a}
    (attr : h.contract = some a)
    (hit : projectBody names h d = some spec) :
    ∃ s, spec.contract = some (permissions spec.func.head s) ∧ spec.attributeAt = a.site ∧
      shape h d = some spec.func.head ∧
      Contracts.resolve (Contracts.interface spec.func.head ((flag d).map Prod.fst)) a.terms = some s ∧
      effects ⟨names,(flag d).map Prod.snd,d.head.key,[]⟩ spec.func.head.extent d.body =
        some spec.func.code := by
  unfold projectBody at hit
  obtain ⟨head,bound,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨code,body,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp only [attr] at rest
  obtain ⟨s,parsed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨s,rfl,rfl,bound,parsed,body⟩

theorem everyBody {hs ds} (need : required hs = true) (hit : accepts hs ds = true) :
    ∃ env, link hs ds = some env ∧
      ∀ pair ∈ env, Contracts.verify env pair.2 = .ok () := by
  cases h : link hs ds with
  | none => simp [accepts,need,h] at hit
  | some env =>
    refine ⟨env,rfl,?_⟩
    have all : env.all (verifies env ·.2) = true := by simpa [accepts,need,h] using hit
    intro pair mem
    have check := List.all_eq_true.mp all pair mem
    unfold verifies at check
    cases e : Contracts.verify env pair.2 with
    | error _ => simp [e] at check
    | ok x => rfl

theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    {x : α} (ok : xs.mapM f = some ys) (member : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vs,more,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨v,List.mem_cons_self,read⟩
    obtain ⟨y,found,same⟩ := ih more mem
    exact ⟨y,List.mem_cons_of_mem _ found,same⟩

-- Every actual declaration instance reaches the final effect table.
-- Inference may attach a missing summary but cannot change its code,
-- replace its key or overwrite a source promise.
theorem retained {hs ds env d} (ok : link hs ds = some env) (member : d ∈ ds.flatten) :
    let names := ds.flatten.zipIdx.map fun (f,i) => (f.head.key,toString i)
    ∃ key h f out, names.lookup d.head.key = some key ∧
      hs.find? (fun row => row.2.head.key.1 == d.head.key.1) = some h ∧
      projectBody names h.2 d = some f ∧ (key,out) ∈ env ∧ out.func = f.func ∧
      (f.contract.isSome → out = f) := by
  unfold link at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,projected,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pair,has,got⟩ := mapped projected member
  obtain ⟨key,lookup,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨h,found,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨f,code,got⟩ := Option.bind_eq_some_iff.mp got
  cases got
  obtain ⟨y,mem,produced⟩ := mapped ok has
  cases base : anchored f with
  | true =>
    simp only [base,↓reduceIte] at produced
    cases produced
    exact ⟨key,h,f,f,lookup,found,code,mem,rfl,fun _ => rfl⟩
  | false =>
    simp only [base,Bool.false_eq_true,↓reduceIte] at produced
    obtain ⟨extra,_,produced⟩ := Option.bind_eq_some_iff.mp produced
    cases flag : extra.contract with
    | none => simp [flag] at produced
    | some s =>
      simp [flag] at produced
      subst y
      refine ⟨key,h,f,_,lookup,found,code,mem,rfl,?_⟩
      intro marked
      simp [anchored,marked] at base

-- Recover the actual package and its guards from successful elaboration.
theorem admitted {host input ds root}
    (ok : elaborate host input = some (ds,root)) :
    ∃ raw hs, table host input = some raw ∧ callingConvention host.host raw = some hs ∧
      files hs = some ds ∧ policies hs ds = true ∧ Helpers.check ds = true ∧
      (required hs = true →
        if Batch.selected hs then Batch.accepts hs ds = true else
        ∃ env, link hs ds = some env ∧ ∀ pair ∈ env, Contracts.verify env pair.2 = .ok ()) := by
  unfold elaborate at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,rawHit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨hs,conv,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨code,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,policy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,check,ok⟩ := Option.bind_eq_some_iff.mp ok
  have hit : valid hs code = true := by
    cases eq : valid hs code with
    | true => rfl
    | false => simp [guard,eq] at check
  simp [guard,failure] at policy
  cases ok
  refine ⟨raw,hs,rawHit,conv,found,policy.1,policy.2,?_⟩
  intro need
  cases sel : Batch.selected hs with
  | false => exact everyBody need (by simpa [valid,sel] using hit)
  | true => simpa [valid,sel,need] using hit

end Production.Standard.General.Reference.Surface.Ownership
