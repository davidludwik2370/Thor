import P3GeneralJudgment

/- T22 publication is stricter than a graph copy. The pure call must
   separate repeated owners before serialization. For an allocated result,
   a memo hit must reconstruct that very tree in a fresh caller heap. -/
namespace Production.Standard.General.Staging.Publication
open PartC Standard.Graph Safety
set_option autoImplicit false

variable {src h k : Heap} {v : Image} {m : Moved} {out : Value}

-- The cells in the image are exactly the cells reachable from the
-- delivered root in the source heap. Paths count occurrences, including
-- the reference position in a value, rather than just element addresses.
structure Captured (src : Heap) (v : Image) : Prop where
  stored : ∀ e ∈ v.cells, src.shared.objects.lookup (Production.origin e.1) = some e.2
  used : ∀ a ∈ keys v.cells, ∃ p, At src [v.value] p a
  whole : ∀ p a, At src [v.value] p a → Production.origin a = a
  tree : ∀ p q a b, At src [v.value] p a → At src [v.value] q b →
    Production.origin a = Production.origin b → p = q

-- This is the same tree condition as a checked pure return. No second
-- choice of a potentially different set of result edges is allowed.
theorem fromDelivery {last vs deliveries}
    (pay : Inventory last vs ⟨src, deliveries, [v.value]⟩)
    (bases : ∀ d ∈ deliveries, Production.origin d.published.base = d.published.base)
    (contents : ∀ e ∈ v.cells, src.shared.objects.lookup (Production.origin e.1) = some e.2)
    (needed : ∀ a ∈ keys v.cells, ∃ p, At src [v.value] p a) :
    Captured src v := by
  refine ⟨contents,needed,?_,pay.unique⟩
  intro p a edge
  obtain ⟨d,mem,rfl,_⟩ := pay.target _ _ edge
  exact bases d mem

variable (cap : Captured src v) (r : Rebuild v h k m out)
include cap r

theorem cell {a} (inside : a ∈ keys v.cells) :
    ∃ x, src.shared.objects.lookup (Production.origin a) = some x ∧
      k.shared.objects.lookup (Production.origin (moved m a)) = some (rewriteValue m x) ∧
      (a,x) ∈ v.cells := by
  obtain ⟨⟨b,x⟩,mem,eq⟩ := List.mem_map.mp inside
  change b = a at eq
  subst b
  have got := r.entries (moved m a,rewriteValue m x)
    (List.mem_map_of_mem (f := fun e => (moved m e.1,rewriteValue m e.2)) mem)
  have base : Production.origin (moved m a) = moved m a := by
    have off := (address (r.closed.member inside)).choose_spec.2.2
    have zero := congrArg Ref.offset (r.closed.base a inside)
    change 0 = a.offset at zero
    generalize moved m a = b at off ⊢
    cases b
    simp only [Production.origin,Ref.mk.injEq,true_and]
    exact zero.trans off.symm
  exact ⟨x,cap.stored _ mem,by rw [base]; exact got,mem⟩

theorem forward {p a} (edge : At src [v.value] p a) :
    a ∈ keys v.cells ∧ At k [out] p (moved m a) := by
  induction edge with
  | @root i x j off a get ref =>
    have same : x = v.value := by simpa using List.mem_of_getElem? get
    subst x
    have known := r.known _ (List.mem_of_getElem? ref)
    rw [show Production.origin a = a from cap.whole _ _ (.root get ref)] at known
    refine ⟨known,.root (i := i) (v := out) (off := off) ?_ ?_⟩
    · cases i <;> simp_all
    · rw [r.root]
      simp [rewriteValue,ref]
  | @child p a x j off b prev got ref ih =>
    obtain ⟨y,read,stored,mem⟩ := cell cap r ih.1
    cases got.symm.trans read
    have known := r.closed.edge mem (List.mem_of_getElem? ref)
    rw [cap.whole _ _ (.child prev got ref)] at known
    exact ⟨known,.child (off := off) ih.2 stored (by simp [rewriteValue,ref])⟩

omit cap r in
theorem backEdge {x : Value} {j off : Nat} {b : Ref}
    (ref : (rewriteValue m x).references[j]? = some (off,b)) :
    ∃ a, x.references[j]? = some (off,a) ∧ b = moved m a := by
  simp only [rewriteValue,List.getElem?_map] at ref
  cases e : x.references[j]? with
  | none => simp [e] at ref
  | some pair =>
    rcases pair with ⟨i,a⟩
    simp [e] at ref
    exact ⟨a,by rw [ref.1],ref.2.symm⟩

theorem backward {p b} (edge : At k [out] p b) :
    ∃ a, At src [v.value] p a ∧ b = moved m a := by
  induction edge with
  | @root i x j off b get ref =>
    have same : x = out := by simpa using List.mem_of_getElem? get
    subst x
    rw [r.root] at ref
    obtain ⟨a,one,eq⟩ := backEdge ref
    exact ⟨a,.root (v := v.value) (by cases i <;> simp_all) one,eq⟩
  | @child p a x j off b _ got ref ih =>
    obtain ⟨old,prev,rfl⟩ := ih
    obtain ⟨y,read,stored,_⟩ := cell cap r (forward cap r prev).1
    cases Option.some.inj (got.symm.trans stored)
    obtain ⟨a,one,eq⟩ := backEdge ref
    exact ⟨a,.child prev read one,eq⟩

theorem separate {p q a b} (left : At k [out] p a) (right : At k [out] q b)
    (alias : Production.origin a = Production.origin b) : p = q := by
  obtain ⟨i,one,rfl⟩ := backward cap r left
  obtain ⟨j,two,rfl⟩ := backward cap r right
  obtain ⟨x,hx,gx,_⟩ := address (r.closed.member (forward cap r one).1)
  obtain ⟨y,hy,gy,_⟩ := address (r.closed.member (forward cap r two).1)
  exact cap.tree _ _ _ _ one two
    (r.fresh.reverse _ hx _ hy (gx.trans ((congrArg Ref.generation alias).trans gy.symm)))

theorem owns {p b} (edge : At k [out] p b) :
    h.next ≤ b.generation ∧ b.generation < k.next ∧ b.offset = 0 ∧
      ∃ ticket, k.shared.owners.lookup b = some ticket := by
  obtain ⟨a,one,rfl⟩ := backward cap r edge
  obtain ⟨x,read,same⟩ := Option.bind_eq_some_iff.mp
    (r.closed.member (forward cap r one).1)
  have mem : (Production.origin a,x) ∈ m := visible read
  obtain ⟨lo,hi,base⟩ := r.fresh.range _ mem
  have zero : 0 = a.offset := congrArg Ref.offset (cap.whole _ _ one)
  have eq : x = moved m a := by
    change x.offset = 0 at base
    change some {x with offset := a.offset} = some (moved m a) at same
    rw [← zero,← base] at same
    exact Option.some.inj same
  rw [← eq]
  exact ⟨lo,hi,base,r.owned _ mem⟩

-- No unlisted allocation or unrelated caller edits during this
-- reconstruction. The list order is that of the serialized cells.
omit cap r in
def unchanged (h k : Heap) (v : Image) (m : Moved) :=
  Fresh h ∧ Fresh k ∧ k.next = h.next + m.length ∧ ∃ ticket : Ref → Nat,
  k.shared = { h.shared with
    objects := rewriteCells m v.cells ++ h.shared.objects
    owners := (m.map (fun e => (e.2,ticket e.2))) ++ h.shared.owners }

structure Materialized (src h k : Heap) (v : Image) (m : Moved) (out : Value) : Prop where
  image : Captured src v
  movedCells : Rebuild v h k m out
  frame : unchanged h k v m

omit cap r in
theorem owner (ok : Materialized src h k v m out) {p b}
    (edge : At k [out] p b) :
    ∃ w : Window, w.base = b ∧ w.owns k.shared ∧ h.next ≤ b.generation := by
  obtain ⟨lo,_,zero,t,receipt⟩ := owns ok.image ok.movedCells edge
  obtain ⟨a,one,rfl⟩ := backward ok.image ok.movedCells edge
  obtain ⟨x,_,read,_⟩ := cell ok.image ok.movedCells (forward ok.image ok.movedCells one).1
  have eq : Production.origin (moved m a) = moved m a := by
    generalize moved m a = y at zero ⊢
    cases y
    simp_all only [Production.origin]
  rw [eq] at read
  exact ⟨⟨_,x.bits.length,true,some t⟩,rfl,
    ⟨zero,rfl,⟨t,rfl,receipt⟩,_,read,rfl⟩,lo⟩

omit cap r in
theorem repeatUse {u y n}
    (one : Materialized src h k v m out) (two : Materialized src k u v n y)
    {p q a b} (left : At k [out] p a) (right : At u [y] q b) : ¬sameAllocation a b := by
  have hi := (owns one.image one.movedCells left).2.1
  have lo := (owns two.image two.movedCells right).1
  exact fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le hi lo) eq.2

end Production.Standard.General.Staging.Publication
