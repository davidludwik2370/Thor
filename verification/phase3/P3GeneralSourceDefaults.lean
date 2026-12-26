import P3GeneralSourceDirect

namespace Production.Standard.General.Source.Raw.Direct
open PartC (Site)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

private theorem pairs {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a xs ih =>
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,first,bs,more,rfl⟩ := ok
    obtain ⟨len,all⟩ := ih more
    simp [len,all,first,eq_comm]

-- A fill exists exactly at an omitted port. Fetch it at the declared
-- binder, before selecting an activation environment at the call.
theorem defaults {s a u bs t ns c} (ok : select s a u bs t ns = some c) :
    ∃ fills, Types.describe s a c.head.key.1 = some (c.head,fills) ∧
      ∀ i x, (i,x) ∈ c.omitted ↔
        i ∉ c.slots.flatten ∧ ∃ f, (f,i) ∈ c.head.inputs.zipIdx ∧ (Rest.defaults c.head fills).lookup f.binder = some x := by
  simp only [select,route,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,d,_,⟨h,ds⟩,read,_,_,_,_,actuals,_,_,len,args,grouped,_,_,frame,_,_,width,
    extra,filled,rfl⟩ := ok
  have source : Types.signature s a d.site = some h := by rw [Types.signature,read]; rfl
  have equal : frame.args.length = actuals.length := by simpa [guard] using width
  have widths : actuals.length = ns.length := by simpa [guard] using len
  have size := (pairs grouped).1
  have sizes : (frame.args.map Written.positions).length ≤ (args.map Prod.fst).length := by
    simp only [List.length_map,equal,← size,List.length_zip,widths,Nat.min_self,Nat.le_refl]
  refine ⟨ds,?_,?_⟩
  · rw [show h.key = (d.site,[]) from (Types.sourceHead source).1]
    exact read
  · intro i x
    simp only [slots,List.map_snd_zip sizes,← List.flatMap_def,(pairs filled).2,
      List.mem_filter,Prod.exists,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq]
    simp [and_assoc,and_comm]
    exact ⟨fun ⟨f,x,y,z⟩ => ⟨⟨f,y,x⟩,z⟩,fun ⟨⟨f,x,y⟩,z⟩ => ⟨f,y,x,z⟩⟩

end Production.Standard.General.Source.Raw.Direct
