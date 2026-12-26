import ThorTypedBridge

/- Equality of two stuck executions would be too weak. On typed inputs
   neither the source nor its lowering can report a malformed operation.
   This is a shape theorem. In particular it gives no permission to use
   an invalid index in an unchecked build. -/
namespace ThorTyped
namespace Results

def conforms (out expected : TypeOf) : Result → Prop
  | .normal v => v.ty = expected
  | .returned v => v.ty = out
  | .stopped _ f => f ≠ .malformed
  | .diverges _ => True

def Has (out expected : TypeOf) (op : Action) :=
  ∀ s, conforms out expected (op s).result

variable {o a b : TypeOf} {c : Config} {i : Input} {h : Interface}

theorem chain {x : Action} {k : Value → Action}
    (hx : Has o a x) (hk : ∀ v, v.ty = a → Has o b (k v)) : Has o b (bind x k) := by
  intro s
  specialize hx s
  unfold bind
  generalize x s = pair at *
  obtain ⟨r,t⟩ := pair
  cases r <;> first | exact hx | exact hk _ hx t

theorem value (v : Value) (e : v.ty = a) : Has o a (pureValue v) := fun _ => e

theorem param (allowed : accepts c h i = true) (k : Key) (found : h.lookup k = some a) :
    ∃ v, i.args.lookup k = some v ∧ v.ty = a ∧
      ∀ buf n, v = .slice buf → h.extent k = some n → buf.size = n := by
  unfold Interface.lookup at found
  unfold Interface.extent
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at allowed
  generalize h.params = ps at *
  generalize i.args = vs at *
  induction ps generalizing vs with
  | nil => simp at found
  | cons s ps ih =>
    cases vs with
    | nil => simp at allowed
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.all_cons,
        Bool.and_eq_true] at allowed
      rcases allowed with ⟨len,good,rest⟩
      rcases v with ⟨key,val⟩
      simp only [argument,Bool.and_eq_true,beq_iff_eq] at good
      obtain ⟨⟨rfl,ty⟩,ok⟩ := good
      by_cases same : s.key = k
      · simp [same] at found
        rw [← found,ty]
        refine ⟨val,by simp [same],rfl,?_⟩
        intro buf n isView sz
        subst val
        simp [same] at sz
        simp [sz] at ok
        exact ok.1.2.symm
      · simp only [List.find?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same,
          beq_eq_false_iff_ne.mpr (Ne.symm same)] at found ⊢
        exact ih found vs ⟨len,rest⟩

theorem imported (p : Site) (k : Key) (x : Value) (hx : x.ty = .int) :
    Has o .int (invoke c i p k x) := by
  cases x <;> simp [Value.ty] at hx
  intro s
  simp only [invoke]
  split <;> simp [conforms,Value.ty]

theorem cell (c : Config) (p : Site) (w : Bool) (v : ThorSemantics.View)
    (perm : w = true → v.writable = true) (n : Int) :
    Has o (if w then .place else .int) (Source.atIndex c p w (.slice v) (.num n)) := by
  intro s
  rw [← indexOp]
  rw [Odin.address]
  dsimp only [access,ThorSemantics.bind,ThorTranslation.nativeLocation]
  by_cases live : s.memory.heap.alive v.header.root = true
  · have can : (w && !v.writable) = false := by
      cases w <;> simp_all
    simp only [live,can,Bool.not_true,Bool.false_eq_true,ite_false]
    generalize Odin.adjust c.fromEnd v.size n = j
    by_cases badIndex : ThorTranslation.outside v.size j ∨ j.toNat ≥ v.size
    · cases c.checked <;> simp only [ite_eq_left badIndex] <;> simp [conforms]
    · rw [ite_eq_right badIndex]
      by_cases valid : v.base + j.toNat < (ThorSemantics.contents s.memory v.header).length
      · rw [ite_eq_left valid]
        cases w
        · cases read : (ThorSemantics.contents s.memory v.header)[v.base+j.toNat]? <;>
            simp [fetch,ThorSemantics.bind,ThorEvaluation.loadCell,ThorSemantics.done,
              read,conforms,Value.ty]
        · simp [fetch,ThorSemantics.done,conforms,Value.ty]
      · simp [valid,conforms]
  · simp [live,conforms]

theorem view (c : Config) (p : Site) (v : ThorSemantics.View) {l r : Value}
    (lo : l.ty = .int ∨ l.ty = .absent) (hi : r.ty = .int ∨ r.ty = .absent) :
    Has o (.view v.writable) (Source.subview c p (.slice v) l r) := by
  have load (x : Value) (d : Int) (ok : x.ty = .int ∨ x.ty = .absent) :
      ∃ n, Odin.loadBound d x = some n := by
    cases x <;> simp_all [Value.ty,Odin.loadBound]
  obtain ⟨x,hx⟩ := load l 0 lo
  obtain ⟨y,hy⟩ := load r v.size hi
  intro s
  rw [← sectionOp]
  simp only [Odin.sectionAt,hx,hy,access,ThorSemantics.bind,ThorTranslation.nativeSlice]
  generalize Odin.adjust c.fromEnd v.size x = u
  generalize Odin.adjust c.fromEnd v.size y = z
  by_cases badSlice : ThorTranslation.outside v.size u ∨
      ThorTranslation.outside v.size z ∨ z.toNat < u.toNat
  · rw [ite_eq_left badSlice]
    cases c.checked <;> simp [ThorSemantics.stop,conforms]
  · rw [ite_eq_right badSlice]
    rfl

theorem word {x : Value} (eq : x.ty = .int) : ∃ n, x = .num n := by
  cases x <;> simp_all [Value.ty]

theorem buffer {x : Value} {w : Bool} (eq : x.ty = .view w) :
    ∃ v, x = .slice v ∧ v.writable = w := by
  cases x <;> simp_all [Value.ty]

theorem choices (allowed : accepts c h i = true) (v : Value) (hv : v.ty = .int)
    (fallback : Nat) (alts : List Source.Alternative) (ok : alts.all (Source.legal c h) = true) :
    Has o .int (Source.first c i v fallback alts) := by
  induction alts with
  | nil => exact value _ rfl
  | cons a rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have arg : Has o .int (argumentValue i a.bound) := by
      have key : h.lookup a.bound = some .int := by
        simp only [Source.legal,Bool.and_eq_true,beq_iff_eq] at ok
        exact ok.1.1.2
      obtain ⟨x,hx,tx,_⟩ := param allowed a.bound key
      rw [argumentValue,hx]
      exact value _ tx
    rw [Source.first]
    apply chain (a := .int)
    · cases a.transform with
      | none => exact arg
      | some pair => exact chain arg (imported _ _)
    · intro b hb
      obtain ⟨n,rfl⟩ := word hb
      obtain ⟨m,rfl⟩ := word hv
      specialize ih ok.2
      simp only
      split
      · exact value _ rfl
      · exact ih

theorem guarded (p : Prop) [Decidable p] : (∃ v, (guard p : Option Unit) = some v) ↔ p := by
  by_cases h : p <;> simp [guard,h]

theorem source (allowed : accepts c h i = true) (e : Source.Expr)
    (ty : Source.infer c h e = some a) : Has h.result a (Source.eval c i e) := by
  induction e generalizing a with
  | integer n =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    exact value _ rfl
  | flag b | missing =>
    simp [Source.infer] at ty
    subst a
    exact value _ rfl
  | use k =>
    obtain ⟨v,hv,tv,_⟩ := param allowed k ty
    rw [Source.eval,argumentValue,hv]
    exact value _ tv
  | neg x ih =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    apply chain (ih ty)
    intro v hv
    obtain ⟨n,rfl⟩ := word hv
    exact value _ rfl
  | call p k x ih =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    exact chain (ih ty.2) (imported p k)
  | selection x alts other ih =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    exact chain (ih ty.1.1) (fun v hv => choices allowed v hv other alts (List.all_eq_true.mpr ty.1.2))
  | interval closed inv x l r ih il ir =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    apply chain (ih ty.1)
    intro v hv
    apply chain (il ty.2.1)
    intro y hy
    apply chain (ir ty.2.2)
    intro z hz
    obtain ⟨_,rfl⟩ := word hv
    obtain ⟨_,rfl⟩ := word hy
    obtain ⟨_,rfl⟩ := word hz
    exact value _ rfl
  | check p x ih =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    rw [Source.eval]
    split
    · apply chain (ih ty.2)
      intro v hv
      cases v <;> simp [Value.ty] at hv
      rename_i b
      cases b
      · exact fun _ => by simp [failAt,conforms]
      · exact value _ rfl
    · exact value _ rfl
  | early x ih =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    exact chain (ih ty) (fun _ hv _ => hv)
  | set p d x id ix =>
    simp [Source.infer] at ty
    obtain ⟨ty,rfl⟩ := ty
    apply chain (id ty.1.2)
    intro v hv
    apply chain (ix ty.2)
    intro n hn
    obtain ⟨_,rfl⟩ := word hn
    cases v <;> simp [Value.ty] at hv
    intro s
    simp only [store]
    split <;> simp [conforms,Value.ty]
  | choose b x y ib ix iy =>
    simp [Source.infer,Option.bind_eq_some_iff,guarded] at ty
    apply chain (ib ty.1)
    intro v hv
    cases v <;> simp [Value.ty] at hv
    rename_i flag
    cases flag
    · exact iy ty.2.2.2
    · exact ix ty.2.1
  | seq x y ix iy =>
    simp [Source.infer,Option.bind_eq_some_iff,guarded] at ty
    exact chain (ix ty.1) (fun _ _ => iy ty.2.1)
  | fixed p addr k n x =>
    simp [Source.infer,Option.bind_eq_some_iff] at ty
    obtain ⟨kind,eq,rest⟩ := ty
    cases kind <;> simp [Option.bind_eq_some_iff,guarded] at rest
    obtain ⟨⟨_,len⟩,_,perm,rfl⟩ := rest
    obtain ⟨v,get,tv,size⟩ := param allowed k eq
    obtain ⟨buf,rfl,rfl⟩ := buffer tv
    have same := size buf n rfl len
    rw [Source.eval,argumentValue,get]
    -- The extent belongs to this particular argument, not just to its type.
    change Has _ _ (Source.fixedAccess c p addr n x (.slice buf))
    rw [Source.fixedAccess,ite_eq_left same]
    apply cell
    intro on
    simp [on] at perm
    exact perm.1
  | index p addr a x ia ix =>
    simp [Source.infer,Option.bind_eq_some_iff] at ty
    obtain ⟨kind,eq,rest⟩ := ty
    cases kind <;> simp [Option.bind_eq_some_iff,guarded] at rest
    obtain ⟨⟨_,idx⟩,perm,rfl⟩ := rest
    apply chain (ia eq)
    intro v hv
    apply chain (ix idx)
    intro z hz
    obtain ⟨buf,rfl,rfl⟩ := buffer hv
    obtain ⟨n,rfl⟩ := word hz
    apply cell
    intro same
    simp [same] at perm
    exact perm.1
  | slice p a l r ia il ir =>
    simp [Source.infer,Option.bind_eq_some_iff] at ty
    obtain ⟨kind,eq,rest⟩ := ty
    cases kind <;> simp [Option.bind_eq_some_iff,guarded] at rest
    obtain ⟨_,el,_,er,⟨⟨_,lo⟩,hi⟩,rfl⟩ := rest
    apply chain (ia eq)
    intro v hv
    apply chain (il el)
    intro u hu
    apply chain (ir er)
    intro z hz
    obtain ⟨buf,rfl,rfl⟩ := buffer hv
    apply view c p buf
    · rwa [hu]
    · rwa [hz]

-- A typed execution cannot get stuck in an internal pattern match.
-- This covers both normal and nonlocal returns, including under a trap
-- or an infinite computation elsewhere in the syntax tree.
theorem both (s : Source.Program) (ok : Source.valid c s = true)
    (allowed : accepts c s.api i = true) :
    conforms s.api.result s.api.result (Source.run c s i).result ∧
    conforms s.api.result s.api.result (Odin.run c (target c s) i).result := by
  simp only [Source.valid,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [Odin.run,target,execution,Source.run,and_self]
  exact source allowed s.body ok.2 _

end Results
end ThorTyped
