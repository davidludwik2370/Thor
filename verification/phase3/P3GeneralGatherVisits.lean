import P3GeneralGatherContent

/- An interface between the logical contents of a comprehension and
   its ordinary control terms. No syntax recognizers, bounds on the
   number of iterations or restrictions on the producer's subterms.
   The observation of a buffer is separate from its address. -/
namespace Production.Standard.General.Gather
open PartC Control
set_option autoImplicit false

variable {α : Type} {c : Columns} {dst : Target c}

-- These are projections of operands in the ambient language. The
-- reader may fail to decode a value. Such a failure supplies no rule.
-- Use the heap immediately after producing the value for a spread.
structure Reading (α : Type) (c : Columns) where
  element : (t : Layout) → α → Option (Element t)
  contents : Heap → α → Option (List (Row c))

def direct (decode : (t : Layout) → α → Option (Element t)) :
    (cols : Columns) → List α → Option (Row cols)
  | .single t,[x] => decode t x
  | .pair k v,[x,y] => do return (← decode k x, ← decode v y)
  | _,_ => none

inductive Contribution (repr : Reading α c) (dst : Target c) (h : Heap) :
    Option (Origin c) → List α → List (Row c) → Prop where
  | one {pack x} (item : direct repr.element c pack = some x) :
      Contribution repr dst h none pack [copied c x]
  | spread {src x contents batch}
      (observed : repr.contents h x = some contents)
      (legal : Spreads dst src contents batch) :
      Contribution repr dst h (some src) [x] batch

theorem pairOrder {k v : Layout} {repr : Reading α (.pair k v)}
    {p : Project α} {key value h n xs a g i ys b t l x y}
    (first : Runs p key h n xs (.normal [a]) g i)
    (second : Runs p value g i ys (.normal [b]) t l)
    (left : repr.element k a = some x) (right : repr.element v b = some y) :
    Runs p (Iteration.pair key value) h n (xs ++ ys) (.normal [a,b]) t l ∧
    Contribution repr .map t none [a,b] [(x.copy,y.copy)] := by
  refine ⟨Iteration.orderedPair first second,?_⟩
  have image : direct repr.element (.pair k v) [a,b] = some (x,y) := by
    change ((repr.element k a).bind fun u => (repr.element v b).bind fun z =>
      some (u,z)) = some (x,y)
    rw [left,right]
    rfl
  exact Contribution.one (dst := .map) image

-- For a single visit the native comparison sees the current storage.
-- A map or set may have been rehashed. Physical order is immaterial,
-- but every occurrence, key representative and value must be present.
def represents (dst : Target c) (before after : List (Row c)) : Prop :=
  if Calls.Gather.keyed (outputShape dst) then after.Perm before else after = before

def Holds (repr : Reading α c) (dst : Target c) (h : Heap) (buf : α)
    (rows : List (Row c)) : Prop :=
  ∃ seen, repr.contents h buf = some seen ∧ represents dst rows seen

theorem heldLength {repr : Reading α c} {h buf rows actual}
    (good : Holds repr dst h buf rows) (observed : repr.contents h buf = some actual) :
    actual.length = rows.length := by
  obtain ⟨_,eq,m⟩ := good
  cases Option.some.inj (eq.symm.trans observed)
  unfold represents at m
  split at m
  · exact m.length_eq
  · rw [m]

-- Each read starts in the previous subterm's final state. Only a
-- passing filter may produce a contribution. Failed guards preserve
-- their effects, including mutations of future input elements.
inductive Keep (p : Project α) (b : Iteration.Builder α) :
    Option (Term α) → Heap → Nat → List Effect → Heap → Nat → Prop where
  | all (h n) : Keep p b none h n [] h n
  | pass {op h n effects flags g i}
      (ran : Runs p op h n effects (.normal flags) g i)
      (yes : b.test flags = true) :
      Keep p b (some op) h n effects g i

def conditioned (b : Iteration.Builder α) (question : Option (Term α)) (yes no : Term α) :=
  match question with | none => yes | some t => branch b.test t yes no

theorem filtered {p : Project α} {b : Iteration.Builder α}
    {question h n xs g i ys r k j yes no}
    (keep : Keep p b question h n xs g i)
    (body : Runs p yes g i ys r k j) :
    Runs p (conditioned b question yes no)
      h n (xs ++ ys) r k j := by
  cases keep with
  | all => exact body
  | pass ran hit =>
    apply selected ran
    simpa only [hit,↓reduceIte] using body

-- A realization is checked against the before/after storage and the
-- values the producer actually delivered. This also covers repeated
-- equal keys. No choice of test for keys depends on the predicted answer.
structure View (α : Type) {c : Columns} (dst : Target c) where
  repr : Reading α c
  source : Option (Origin c)
  same : Heap → Compare dst

inductive Visits (p : Project α) (b : Iteration.Builder α) (d : View α dst) :
    List (Iteration.Row α) → Heap → Nat → α → List (Row c) → List Effect →
    α → List (Row c) → Heap → Nat → Prop where
  | done {h n buf rows xs result ok k j}
      (start : Holds d.repr dst h buf rows)
      (closing : Runs p (b.complete buf) h n xs (.normal [result,ok]) k j)
      (yes : b.test [ok] = true)
      (contents : Holds d.repr dst k result rows) :
      Visits p b d [] h n buf rows xs result rows k j
  | skip {row : Iteration.Row α} {tail h n buf rows xs input g i test ys flags k j zs v out t l}
      (get : Runs p row.fetch h n xs (.normal input) g i)
      (asked : row.filter input = some test)
      (guarded : Runs p test g i ys (.normal flags) k j)
      (no : b.test flags = false)
      (rest : Visits p b d tail k j buf rows zs v out t l) :
      Visits p b d (row::tail) h n buf rows (xs ++ (ys ++ zs)) v out t l
  | take {row : Iteration.Row α} {tail h n buf rows xs input g i ys k j zs values mid m
        batch ws more ok s q ts v out t l}
      (get : Runs p row.fetch h n xs (.normal input) g i)
      (pass : Keep p b (row.filter input) g i ys k j)
      (produced : Runs p (row.produce input) k j zs (.normal values) mid m)
      (valid : Contribution d.repr dst mid d.source values batch)
      (prior : Holds d.repr dst mid buf rows)
      (written : Runs p (b.insert buf values) mid m ws (.normal [more,ok]) s q)
      (yes : b.test [ok] = true)
      (saved : Holds d.repr dst s more (emit dst (d.same mid) rows batch))
      (rest : Visits p b d tail s q more (emit dst (d.same mid) rows batch) ts v out t l) :
      Visits p b d (row::tail) h n buf rows (xs ++ (ys ++ (zs ++ (ws ++ ts)))) v out t l

theorem success {p : Project α} {b : Iteration.Builder α} {d : View α dst}
    {steps h n buf rows trace result final k j}
    (ok : Visits p b d steps h n buf rows trace result final k j) (site : Site) :
    Runs p (Iteration.build b site steps buf) h n trace (.normal [result]) k j ∧
      Holds d.repr dst k result final := by
  induction ok with
  | @done _ _ _ _ trace _ _ _ _ start closing yes contents =>
    refine ⟨?_,contents⟩
    rw [Iteration.build,Iteration.checked,← List.append_nil trace]
    apply bind closing
    simp only [yes,↓reduceIte]
    exact finish _ _ _
  | skip get asked guarded no _ ih =>
    exact ⟨Iteration.skipped get asked guarded no ih.1,ih.2⟩
  | take get pass produced valid prior written yes saved _ ih =>
    refine ⟨?_,ih.2⟩
    rw [Iteration.build]
    apply bind get
    change Runs _ (conditioned b _ _ _) _ _ _ _ _ _
    apply filtered pass
    apply bind produced
    unfold Iteration.checked
    apply bind written
    simpa only [yes,↓reduceIte] using ih.1

-- Bind the source outside the scope of the iterator variables. This
-- rule permits an arbitrary source expression and any number of calls.
def construction (b : Iteration.Builder α) (site : Site) (source : Term α)
    (rows : List α → List (Iteration.Row α)) (empty : α) : Term α :=
  .bind source fun inputs => Iteration.build b site (rows inputs) empty

theorem fromSource {p : Project α} {b : Iteration.Builder α} {d : View α dst}
    {source h n xs inputs g i buf ys result final k j}
    (site : Site) (rows : List α → List (Iteration.Row α))
    (once : Runs p source h n xs (.normal inputs) g i)
    (empty : Holds d.repr dst g buf [])
    (rowsRun : Visits p b d (rows inputs) g i buf [] ys result final k j) :
    Runs p (construction b site source rows buf) h n (xs ++ ys) (.normal [result]) k j ∧
      Holds d.repr dst k result final ∧ Holds d.repr dst g buf [] :=
  ⟨bind once (success rowsRun site).1,(success rowsRun site).2,empty⟩

end Production.Standard.General.Gather
