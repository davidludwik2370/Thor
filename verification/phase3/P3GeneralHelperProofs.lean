import P3GeneralContractProofs

namespace Production.Standard.General.Resolved.Core.Helpers
open PartC Control
set_option autoImplicit false

-- Mapping declarations to runtime closures cannot collapse duplicate
-- declarations before resolution. One selected closure means precisely
-- one declaration at the original key, including its type arguments.
theorem identity {files : Files} {root}
    (ok : connected files root) {x y : Decl}
    (xs : x ∈ files.flatten) (ys : y ∈ files.flatten)
    (keys : x.head.key = y.head.key) : x = y := by
  have req : x.head.key ∈ required files root :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,xs,List.mem_cons_self⟩)
  obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok _ req)
  have unique := congrArg List.length (Linking.unique.mp hit)
  unfold Linking.candidates graph at unique
  rw [← List.map_flatten,List.filter_map,List.length_map] at unique
  have one : (files.flatten.filter (fun z => decide (z.head.key = x.head.key))).length = 1 :=
    unique
  obtain ⟨w,single⟩ := List.length_eq_one_iff.mp one
  have both (z : Decl) (m : z ∈ files.flatten) (k : z.head.key = x.head.key) : z = w := by
    apply List.eq_of_mem_singleton
    rw [← single]
    exact List.mem_filter.mpr ⟨m,decide_eq_true k⟩
  exact (both x xs rfl).trans (both y ys keys.symm).symm

def Sealed (ds : List Decl) : Prop :=
  ∀ d ∈ ds, (d.head.pureFn || qualifies d) = true ∧
    ∀ k ∈ refs d.body, edge ds d k

theorem fixedPoint (fuel : Nat) (ds : List Decl) (enough : ds.length < fuel) :
    (closed fuel ds).Sublist ds ∧ Sealed (closed fuel ds) := by
  induction fuel generalizing ds with
  | zero => omega
  | succ n ih =>
    have sub : (keep ds).Sublist ds := List.filter_sublist
    rw [closed]
    dsimp only
    split
    · rename_i same
      have eq : (keep ds).length = ds.length := (eq_of_beq same).symm
      refine ⟨List.Sublist.refl _,?_⟩
      intro d mem
      unfold keep at eq
      have valid := List.length_filter_eq_length_iff.mp eq d mem
      simp only [Bool.and_eq_true] at valid
      exact ⟨valid.1,List.all_eq_true.mp valid.2⟩
    · rename_i changed
      have drop : ds.length ≠ (keep ds).length := fun h => changed (beq_iff_eq.mpr h)
      have lt := sub.length_le
      obtain ⟨part,ok⟩ := ih (keep ds) (by omega)
      exact ⟨part.trans sub,ok⟩

-- Even the fast path has to give an actual closed subgraph.
theorem certificate {files : Files} {root} (links : connected files root) (checked : check files) :
    ∃ kept, List.Sublist kept files.flatten ∧ Sealed kept ∧
      ∀ d ∈ files.flatten, d.head.pureFn → d ∈ kept := by
  let roots := files.flatten.filter (·.head.pureFn)
  unfold check at checked
  dsimp only at checked
  split at checked
  · rename_i only
    refine ⟨roots,List.filter_sublist,?_,fun d m p => List.mem_filter.mpr ⟨m,p⟩⟩
    intro d m
    have p : d.head.pureFn := (List.mem_filter.mp m).2
    exact ⟨by simp [p],List.all_eq_true.mp (List.all_eq_true.mp only d m)⟩
  · obtain ⟨sub,ok⟩ := fixedPoint (files.flatten.length+1) files.flatten (by omega)
    refine ⟨_,sub,ok,?_⟩
    intro d m p
    obtain ⟨other,mem,same⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp checked d (List.mem_filter.mpr ⟨m,p⟩))
    exact identity links (sub.subset mem) m (eq_of_beq same) ▸ mem

inductive Reach (files : Files) : Decl → Prop where
  | entry {d} : d ∈ files.flatten → d.head.pureFn → Reach files d
  | next {d child} : Reach files d → child ∈ files.flatten →
      child.head.key ∈ refs d.body → Reach files child

theorem contained {files : Files} {root} (links : connected files root)
    {kept} (sub : List.Sublist kept files.flatten) (cert : Sealed kept)
    (starts : ∀ d ∈ files.flatten, d.head.pureFn → d ∈ kept)
    {d} (path : Reach files d) : d ∈ kept := by
  induction path with
  | entry m p => exact starts _ m p
  | @next d child _ m call prior =>
    obtain ⟨other,mem,edgeOK⟩ := List.any_eq_true.mp ((cert d prior).2 _ call)
    simp only [Bool.and_eq_true] at edgeOK
    have same := eq_of_beq edgeOK.1
    exact identity links (sub.subset mem) m same ▸ mem

-- Every length of retained call chain, including cycles. No statement
-- about termination or about all possible sources having a derivation.
theorem everyHelper {files : Files} {root} (links : connected files root)
    (checked : check files) {d} (path : Reach files d) (ordinary : d.head.pureFn = false) :
    qualifies d := by
  obtain ⟨kept,sub,cert,starts⟩ := certificate links checked
  have inside := contained links sub cert starts path
  simpa [ordinary] using (cert d inside).1

-- Connect the closure invariant to the actual reader. The caller
-- supplies no separate purity certificate or choice of helper graph.
open Production.Standard.General.Reference in
theorem sourceHelpers {api required host input m}
    (ok : Surface.project api required host input = some m)
    {d} (path : Reach m.files d) (ordinary : d.head.pureFn = false) :
    qualifies d := by
  have links := m.ready
  simp only [formed,Bool.and_eq_true] at links
  apply everyHelper links.1.1 _ path ordinary
  unfold Surface.project at ok
  obtain ⟨⟨ds,root⟩,found,prepared⟩ := Option.bind_eq_some_iff.mp ok
  rw [(preparedProgram prepared).1]
  obtain ⟨_,_,_,_,_,_,helpers,_⟩ := Surface.Ownership.admitted found
  exact helpers

theorem cellAddress (p : Site) (t : Calls.Ty) (w : Window) :
    primitive p .address [.cell t w] =
      (match w.project 0 w.size true with
       | some part => values [.pointer t part]
       | none => malformed "address of a protected place") := rfl

theorem borrowedAddress {w v : Window} (ok : w.project 0 w.size true = some v)
    (p : Site) (t : Calls.Ty) :
    primitive p .address [.cell t w] = values [.pointer t v] ∧
    primitive p .dereference [.pointer t v] = values [.cell t v] ∧
    v.base = w.base ∧ v.size = w.size ∧ v.owner = none ∧ w.mutable := by
  refine ⟨by rw [cellAddress,ok],rfl,?_⟩
  unfold Window.project at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,rfl,h.2 rfl⟩
  · contradiction

theorem protectedAddress (p : Site) (t : Calls.Ty) (w : Window) (ro : w.mutable = false) :
    primitive p .address [.cell t w] = malformed "address of a protected place" := by
  simp [cellAddress,Window.project,ro]

theorem scopedCharge (x : Delivery.Report) :
    (Delivery.prim .scopedOwner x).value.plain = x.value.constructed ∧
    (Delivery.prim .scopedOwner x).value.scheduled ∧
    (Delivery.prim .scopedOwner x).value.constructed = false := ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Resolved.Core.Helpers
