import P3GeneralTree

namespace Production.Standard.General.Resolved
open PartC Control
set_option autoImplicit false
variable {α op : Type} {o : Operations α op} {p : Project α} {visit : Nat → Term α}

-- A specification in visit order. Each step starts with exactly the
-- preceding heap and next fresh identity. The output mentions no
-- accumulator, builder implementation or machine step budget.
inductive Rows (p : Project α) (o : Operations α op) (visit : Nat → Term α) :
    Nat → Nat → Heap → Nat → List Effect → List α → Heap → Nat → Prop where
  | done (i h n) : Rows p o visit 0 i h n [] [] h n
  | next {count i h n xs b v k j ys tail u l}
      (first : Runs p (visit i) h n xs (.normal [b,v]) k j)
      (rest : Rows p o visit count (i+1) k j ys tail u l) :
      Rows p o visit (count+1) i h n (xs ++ ys)
        (if o.truth [b] then v::tail else tail) u l

theorem Rows.collected {count i h n xs items k j site dest rev ys result t l}
    (rows : Rows p o visit count i h n xs items k j)
    (finish : Runs p (o.finishRows site dest (rev.reverse ++ items)) k j ys result t l) :
    Runs p (gatherRows o site dest visit count i rev) h n (xs ++ ys) result t l := by
  induction rows generalizing rev with
  | done => simpa [gatherRows] using finish
  | @next count i h n left b v k j right tail u m first rest ih =>
    rw [gatherRows,List.append_assoc]
    apply bind first
    apply ih
    cases hit : o.truth [b] <;> simpa [hit] using finish

theorem abortedRow {count i h n xs result k j site dest rev}
    (stop : Runs p (visit i) h n xs result k j)
    (early : ∀ vs, result ≠ .normal vs) :
    Runs p (gatherRows o site dest visit (count+1) i rev) h n xs result k j := by
  rw [gatherRows]
  exact escape stop early _

end Production.Standard.General.Resolved
