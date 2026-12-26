import P3GeneralSerialize

/- Once a fresh reservation exists for each serialized owner, derive
   the complete read-back properties from the actual caller stores. -/
namespace Production.Standard.General.Staging.Publication.Serial
open PartC Standard.Graph Safety
set_option autoImplicit false

theorem lookup {α : Type} {xs : List (Ref × α)} {r : Ref} {x : α} (inList : (r,x) ∈ xs) :
    ∃ y, xs.lookup r = some y := by
  exact Option.isSome_iff_exists.mp
    (List.lookup_isSome_iff.mpr ⟨_,inList,beq_iff_eq.mpr rfl⟩)

theorem absent {α : Type} {xs : List (Ref × α)} {r : Ref} {n : Nat}
    (old : r.generation < n) (new : ∀ e ∈ xs, n ≤ e.1.generation) :
    xs.lookup r = none := by
  cases found : xs.lookup r with
  | none => rfl
  | some v => exact (Nat.not_le_of_lt old (new _ (visible found))).elim

variable {last src h k : Heap} {root : Value} {ds : Ledger}
  {vs : List Value} {cs : Cells} {m : Moved}

theorem readBack (cap : Captured src ⟨root,cs⟩) (closed : Closed cs m)
    (sep : Separate m h.next k.next) {r v}
    (atCell : (r,v) ∈ rewriteCells m cs) :
    (rewriteCells m cs).lookup r = some v := by
  obtain ⟨y,read⟩ := lookup atCell
  have mem := visible read
  obtain ⟨⟨a,x⟩,one,e1⟩ := List.mem_map.mp atCell
  obtain ⟨⟨b,z⟩,two,e2⟩ := List.mem_map.mp mem
  have eq : moved m a = moved m b :=
    (congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm
  obtain rfl := (sep.alias
    (closed.member (List.mem_map_of_mem (f := Prod.fst) one))
    (closed.member (List.mem_map_of_mem (f := Prod.fst) two))).mp eq
  have same : some x = some z := (cap.stored _ one).symm.trans (cap.stored _ two)
  cases same
  cases e1.symm.trans e2
  exact read

theorem restored (out : Output last src vs root ds)
    (image : cells src ds = some cs)
    (domain : ∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs)
    (once : (m.map Prod.fst).Nodup)
    (fresh : Separate m h.next k.next)
    (frame : unchanged h k ⟨root,cs⟩ m) :
    Materialized src h k ⟨root,cs⟩ m (rewriteValue m root) := by
  obtain ⟨nodup,cap⟩ : (keys cs).Nodup ∧ Captured src ⟨root,cs⟩ := by
    obtain ⟨seen,ok,_,nd,hits⟩ := serialized out
    have eq := Option.some.inj (ok.symm.trans image)
    subst seen
    exact ⟨nd,hits⟩
  obtain ⟨known,covered⟩ := edges out image
  have closed := covered m domain
  refine ⟨cap,⟨closed,fresh,⟨nodup,once⟩,known,rfl,?_,?_,?_⟩,frame⟩
  all_goals obtain ⟨_,_,_,ticket,stores⟩ := frame
  · rintro ⟨r,v⟩ mem
    simp only [stores,List.lookup_append,readBack cap closed fresh mem]
    rfl
  · rintro ⟨old,new⟩ mem
    have hit : (new,ticket new) ∈ m.map (fun e => (e.2,ticket e.2)) :=
      List.mem_map.mpr ⟨_,mem,rfl⟩
    obtain ⟨v,got⟩ := lookup hit
    exact ⟨v,by simp [stores,List.lookup_append,got]⟩
  · intro r old
    have objects : (rewriteCells m cs).lookup r = none := by
      apply absent old
      intro e mem
      obtain ⟨⟨a,x⟩,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,has,g,_⟩ := address
        (closed.member (List.mem_map_of_mem (f := Prod.fst) hit))
      change h.next ≤ (moved m a).generation
      rw [← g]
      exact (fresh.range _ has).1
    have receipts : (m.map (fun e => (e.2,ticket e.2))).lookup r = none := by
      apply absent old
      intro e mem
      obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
      exact (fresh.range _ hit).1
    simp [stores,List.lookup_append,objects,receipts]

end Production.Standard.General.Staging.Publication.Serial
