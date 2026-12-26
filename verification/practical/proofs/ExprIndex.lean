import ThorIndexDelivery

namespace Practical.Expr
open ThorIndex ThorSemantics ThorIndexDelivery ThorIndexOdin
set_option autoImplicit false

def checked (v : View) (i : Int) : Work Int := fun s =>
  if -(v.size:Int) ≤ i ∧ i < v.size then
    .value ((contents s v.header)[v.base+(offset v.size i).toNat]?.getD 0) s
  else .abrupt .trap s

theorem cell {v : View} {s : World} (ok : Valid v s) (i : Int) :
    lift (targetRead v i) s = checked v i s := by
  obtain ⟨alive,_,fit⟩ := ok
  rw [element]
  simp only [lift,sourceRead,ThorSemantics.bind,locate,alive,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,Bool.false_and,checked,ThorEvaluation.loadCell]
  by_cases range : 0 ≤ offset v.size i ∧ offset v.size i < v.size
  · have valid := (element_range v.size i).mp range
    have inside : v.base+(offset v.size i).toNat < (contents s v.header).length := by omega
    simp [inside,range,valid]
  · simp [range,mt (element_range v.size i).mpr range]

-- The header is the one obtained before the bound. The live heap and
-- the contents are observed after the bound and all of its effects.
theorem read_after_bound {a : Work View} {bound : Source} {v i s k final}
    (base : a s = .value v k) (index : source bound k = .value i final)
    (valid : Valid v final) :
    target (translate (.index a bound)) s = checked v i final ∧
    source (.index a bound) s = checked v i final := by
  rw [compose]
  have step : source (.index a bound) s = checked v i final := by
    simp only [source, after,base,index]
    rw [← element]
    exact cell valid i
  exact ⟨step,step⟩

def store (id : Nat) (v : Int) : Work Unit := lift (assign id .integer (.num v))

theorem declaration {src packet salt path file record}
    (accepted : accepts src packet salt path file record = true)
    (f : ThorEvaluation.Calls) (id : Nat) :
    ∃ s t out u, ThorIndexBytes.returned src = some t ∧ record.files = [(file,out)] ∧
      readFile src s salt path out = some u ∧
      after (execute f u) (store id) =
        after (lift (ThorEvaluation.evaluate .checked f t)) (store id) ∧
      ∀ start post value, ThorEvaluation.evaluate .checked f t start = (.ok value,post) →
        after (execute f u) (store id) start =
          .value () {post with vars := (id,.num value)::post.vars} := by
  obtain ⟨s,t,_,ok,_,_⟩ := ThorIndexDelivery.accepted accepted
  obtain ⟨out,u,files,_,_,_,srcEq,_,parsed,eq⟩ := observed ok f (store id)
  refine ⟨s,t,out,u,srcEq,files,parsed,eq,?_⟩
  intro start post value eval
  rw [eq]
  simp [after,lift,eval,store,assign,Scalar.ty]

theorem different {src packet salt path file record other}
    (accepted : accepts src packet salt path file record = true)
    (diff : record ≠ other) :
    accepts src packet salt path file other = false := by
  obtain ⟨s,t,_,one,_,_⟩ := ThorIndexDelivery.accepted accepted
  obtain ⟨p,rfl⟩ := ThorIndexDelivery.unique.mp one
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨s',t',_,two,_,_⟩ := ThorIndexDelivery.accepted hit
  obtain ⟨q,rfl⟩ := ThorIndexDelivery.unique.mp two
  have same := Option.some.inj (p.parsed.symm.trans q.parsed)
  subst s'
  exact diff rfl

end Practical.Expr
