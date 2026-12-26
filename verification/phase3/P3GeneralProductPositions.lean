import P3GeneralProductEvidence

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- Projection can forget scalar fields, but never invent a reference,
-- change the owner of a field or use the value at a different index.
theorem exactPlace {xs vs ps c a} (ok : placed xs vs = some ps) :
    (c,a) ∈ ps ↔ ∃ i : Nat, ∃ x v, xs[i]? = some x ∧ vs[i]? = some v ∧
      x.column.slice ∧ x.label = c ∧ location v = some a := by
  unfold placed at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨all,each,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  obtain ⟨len,indices⟩ := Origins.position each
  constructor
  · intro mem
    obtain ⟨z,inside,same⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,atZ⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨⟨x,v⟩,atPair,read⟩ := Option.bind_eq_some_iff.mp ((indices i).trans atZ)
    obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp atPair
    change z = some (c,a) at same
    subst z
    refine ⟨i,x,v,left,right,?_⟩
    cases h : x.column.slice <;> simp [h] at read
    obtain ⟨b,here,same⟩ := Option.bind_eq_some_iff.mp read
    cases same
    exact ⟨rfl,rfl,here⟩
  · rintro ⟨i,x,v,left,right,slice,rfl,loc⟩
    have eq := indices i
    rw [show (xs.zip vs)[i]? = some (x,v) from
      List.getElem?_zip_eq_some.mpr ⟨left,right⟩,Option.bind_some] at eq
    exact List.mem_filterMap.mpr ⟨some (x.label,a),
      List.mem_of_getElem? (by simpa [slice,loc] using eq.symm : all[i]? = some (some (x.label,a))),rfl⟩

theorem copiedField {name xs vs actual} (ok : bindAtoms name xs vs = some actual)
    {i : Nat} {x v a} (column : xs[i]? = some x) (original : vs[i]? = some v)
    (ref : location v = some a) :
    ∃ fresh b, actual[i]? = some fresh ∧ location fresh = some b ∧
      b.localSlot = subslot name x ∧ b.epoch = a.epoch ∧ b.lineage = a.localSlot::a.lineage ∧
      b.allocation.base = a.allocation.base ∧ b.allocation.size = a.allocation.size ∧
      b.allocation.owner = a.allocation.owner ∧ (∀ h, b.current h ↔ a.current h) := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rw [List.getElem?_map,show (xs.zip vs)[i]? = some (x,v) from
    List.getElem?_zip_eq_some.mpr ⟨column,original⟩]
  cases v <;> try contradiction
  cases ref
  refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h
  rfl


-- Operand packs compose by concatenation of their values. Running
-- an adjacent pack uses precisely the continuation of the first.
theorem seriesAppend (p : Program) (d : Ports) (xs ys : List Core.Expr)
    (env : Env Operand) (s : Cells) (ret : Returning) (more : Next) :
    series p d (xs ++ ys) env s ret more =
      series p d xs env s ret (fun mid left =>
        series p d ys env mid ret fun final right => more final (left ++ right)) := by
  induction xs generalizing s more with
  | nil => simp [series]
  | cons x xs ih =>
    simp only [List.cons_append,series]
    apply congrArg (evaluate p d x env s ret)
    funext mid first
    rw [ih]
    simp only [List.append_assoc]

theorem returnPack (p : Program) (d : Ports) (site : Site) (xs : List Core.Expr)
    (env : Env Operand) (s : Cells) (ret : Returning) (more : Next) :
    evaluate p d (.ret site xs) env s ret more =
      series p d xs env s ret (fun after vs => ret after site vs) := by
  rw [evaluate]

end Production.Standard.General.History.SourcePlace.Calls.Products
