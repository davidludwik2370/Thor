import P3Instances

namespace Production.Standard.Calls.Dependent
open PartC
set_option autoImplicit false

-- A successful dependency has an earlier callback parameter. Its
-- specialized inputs are *exactly* those named by the type witness.
theorem ports {d : ResultDefault} {env vars ty}
    (ok : d.select env vars = some ty) :
    ∃ f a port, env.lookup d.callback = some f ∧
      replaceTy vars f.ty = some (.callback a) ∧ a.bound ∧
      d.inputs.mapM (fun name => do replaceTy vars (← env.lookup name).ty) =
        some (a.inputs.map Port.type) ∧
      a.result = some port ∧ ty = port.type ∧ ty.plain := by
  unfold ResultDefault.select at ok
  obtain ⟨f,hf,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,ht,tail⟩ := Option.bind_eq_some_iff.mp next
  cases t <;> try contradiction
  rename_i a
  simp [guard,Option.bind_eq_some_iff] at tail
  obtain ⟨bound,actual,args,rfl,port,ret,⟨plain,_⟩,rfl⟩ := tail
  exact ⟨f,a,port,hf,ht,bound,args,ret,rfl,plain⟩

-- The extra name records a type only. It cannot shadow a value or an
-- existing type and it adds no runtime parameter, even in recursion.
theorem resolved {h : Header} {d actual i}
    (dep : h.dependent = some d) (ok : specialize h actual = some i) :
    ∃ vars ty,
      ((h.params.map (·.2.ty)).zip actual).foldlM h.infer [] = some vars ∧
      vars.lookup d.name = none ∧ h.params.lookup d.name = none ∧
      d.select h.params vars = some ty ∧ i.vars = (d.name,ty)::vars ∧
      i.head.params.map (·.2.ty) = actual ∧ i.head.dependent = none ∧
      i.head.body = h.body ∧ i.head.symbol = h.symbol := by
  simp [specialize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,vars,hv,ps,_,res,_,_,_,⟨params,_⟩,rfl⟩ := ok
  simp [Header.bindTypes,dep,guard,Option.bind_eq_some_iff] at hv
  obtain ⟨earlier,built,⟨fresh,notValue⟩,t,selected,rfl⟩ := hv
  refine ⟨earlier,t,built,by simpa using fresh,?_,selected,rfl,params,rfl,rfl,rfl⟩
  simp
  rintro a b occurs rfl
  exact notValue b occurs

theorem erased (p : Site) (e : Expr) :
    ResultDefault.confirm p none e = e ∧ ResultDefault.confirm p e.ty e = e := by
  simp [ResultDefault.confirm]

theorem conflict {p : Site} {e : Expr} {t : Ty} (wrong : some t ≠ e.ty) :
    (ResultDefault.confirm p (some t) e).code =
      .push (.invalid ⟨"check","call-type",p,[]⟩)::.discard::e.code := by
  simp [ResultDefault.confirm,wrong]

-- No query code is added to the invocation. Side effects of runtime
-- arguments are preserved, including their order and multiplicity.
theorem runtime {c : Check} {key h d p args types i}
    (lookup : c.globals.lookup key = some h) (dep : h.dependent = some d)
    (effects : !c.here.pureFn || h.pureFn)
    (actual : List.mapM Expr.ty args = some types)
    (chosen : specialize h types = some i) :
    application c key p args = some (propose p h.pureFn i.head.result
      (callCode args (.generic p h.symbol types))) := by
  simp at effects
  simp [application,lookup,effects,Header.poly,dep,actual,chosen,guard]

end Production.Standard.Calls.Dependent
