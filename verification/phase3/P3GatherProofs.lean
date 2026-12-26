import P3GatherRuntime

namespace Production.Standard.Calls.Gather
open PartC
set_option autoImplicit false

section Generic
variable {K V : Type} [DecidableEq K] {dest : Shape}

theorem ordered (seq : keyed dest = false) (prior items : List (K × V)) :
    (appendRows dest prior items).reverse = prior.reverse ++ items := by
  induction items generalizing prior with
  | nil => simp [appendRows]
  | cons x xs ih =>
    change (appendRows dest (put dest prior x) xs).reverse = _
    simpa [put,seq] using ih (put dest prior x)

theorem merge (prior first second : List (K × V)) :
    appendRows dest prior (first ++ second) =
      appendRows dest (appendRows dest prior first) second := by
  simp [appendRows]

theorem noDuplicates (table : keyed dest) {prior : List (K × V)}
    (unique : prior.Pairwise (fun a b => a.1 ≠ b.1)) (items : List (K × V)) :
    (appendRows dest prior items).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction items generalizing prior with
  | nil => exact unique
  | cons x xs ih =>
    apply ih (prior := put dest prior x)
    simp only [put,table,ite_true,List.pairwise_cons]
    refine ⟨?_,unique.filter _⟩
    exact fun _ h => Ne.symm (of_decide_eq_true (List.mem_filter.mp h).2)

theorem retainsOther (x k : K) (ne : k ≠ x) (xs : List (K × V)) :
    (xs.filter (fun kv => decide (kv.1 ≠ x))).lookup k = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨y,b⟩ := a
    by_cases same : y = x
    · subst y
      rw [List.filter_cons_of_neg (by simp),ih]
      simp [List.lookup,beq_eq_false_iff_ne.mpr ne]
    · rw [List.filter_cons_of_pos (by simp [same])]
      simp only [List.lookup,ih]

def latest (key : K) (first : Option V) : List (K × V) → Option V
  | [] => first
  | (k,v)::tail => latest key (if key = k then some v else first) tail

theorem lookupLast (table : keyed dest) (prior items : List (K × V)) (k : K) :
    (appendRows dest prior items).lookup k = latest k (prior.lookup k) items := by
  induction items generalizing prior with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨x,v⟩ := a
    change (appendRows dest (put dest prior (x,v)) rest).lookup k = _
    rw [ih,latest]
    by_cases eq : k = x
    · subst x
      simp [put]
    · simp only [put,table,ite_true,List.lookup,beq_eq_false_iff_ne.mpr eq,retainsOther x k eq,ite_eq_right eq]

end Generic

theorem mapEntry (p : Site) (key value : Word) (stack : List Datum) (rev : Rows)
    {α : Type} (resume : List Datum → α) (write : Rows → List Datum → α) :
    perform p (.insert (some .pairs)) (some (.batch rev)) (.number value::.number key::stack)
        resume write =
      some (.advance none none (write (put (some .pairs) rev (key,value)) stack)) := by rfl

theorem lookupReads {α : Type} (p : Site) (w : Window) (key : Word)
    (stack : List Datum) (resume : List Datum → α) (write : Rows → List Datum → α)
    (nonempty : w.size ≠ 0) (whole : w.size % 16 = 0) :
    perform p (.query .pairs false) none (.number key::.view w::stack) resume write =
      some (.load p w 0 w.size "map[int]int" fun raw =>
        resume (search ((rows (some .pairs) raw).lookup key) false :: stack)) := by
  simp [perform,readAll,width,whole,nonempty,guard]
  <;> rfl

end Production.Standard.Calls.Gather
