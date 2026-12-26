import P3GeneralSourceGatherRun
import P3GeneralSourceBindings

namespace Production.Standard.General.Source.Raw.Collection
open Body Resolved.Core Control
open ThorFrontParse (Tree)
set_option autoImplicit false

-- The order can change, but the entry is indivisible. Decode both
-- columns before projecting away a blank or omitted binding.
def entries {cols : Gather.Columns} (repr : Gather.Reading Item cols)
    (origin : Gather.Origin cols) (h : Heap) (ty : Ground) (base : Item)
    (stored : List (List Item)) : Prop :=
  ty = input origin ∧ ∃ rows, repr.contents h base = some rows ∧
    stored.map (Gather.direct repr.element cols) = rows.map some

variable {c : Context}

theorem allEntries {cols : Gather.Columns} {repr : Gather.Reading Item cols}
    {origin : Gather.Origin cols} {h base stored order steps} {d : Extra c}
    (native : entries repr origin h d.ty base stored)
    (seen : enumerated d stored order steps) :
    ∃ rows, repr.contents h base = some rows ∧ order.length = rows.length ∧
      (order.map (Gather.direct repr.element cols)).Perm (rows.map some) := by
  obtain ⟨_,rows,actual,pairs⟩ := native
  have perm : order.Perm stored := by
    have choice := seen.1
    split at choice
    · exact choice
    · rw [choice]
  have len := congrArg List.length pairs
  simp only [List.length_map] at len
  refine ⟨rows,actual,perm.length_eq.trans len,?_⟩
  rw [← pairs]
  exact perm.map _

-- A prior collection may have been rehashed. Use its exact
-- representative multiset all the way to the next source loop.
theorem fromTable {cols : Gather.Columns} {repr : Gather.Reading Item cols}
    {origin : Gather.Origin cols} {dst : Gather.Target cols}
    {h base stored order steps rows} {d : Extra c}
    (holds : Gather.Holds repr dst h base rows)
    (native : entries repr origin h d.ty base stored)
    (seen : enumerated d stored order steps) :
    (order.map (Gather.direct repr.element cols)).Perm (rows.map some) := by
  obtain ⟨actual,eq,content⟩ := holds
  obtain ⟨actual',eq',_,perm⟩ := allEntries native seen
  cases Option.some.inj (eq'.symm.trans eq)
  apply perm.trans
  unfold Gather.represents at content
  split at content
  · exact content.map _
  · rw [content]

-- A fixed annotation supplies element context to an eligible constant.
-- Only its filtered, flattened cardinality can justify that annotation.
structure Binding (c : Context) where
  plan : Construction c
  written : Option Ground

def binding (c : Context) (env : Lexical) (decl : Tree) : Option (Binding c) := do
  guard ((header decl).kind == "Declaration")
  let [name] ← localNames c.unit decl | none
  guard (name.name != "_")
  let [rhs] ← group decl "values" | none
  let ty ← ((header decl).wire.roles.lookup "type").mapM fun _ => ascribed c env decl
  let ct := !variableGroup decl
  let hint ← match ct,ty with
    | true,some (.fixed _ e) => pure (some (.slice e))
    | true,some _ => none
    | _,_ => pure ty
  return ⟨← operands c env (Opt.ungroup rhs) ct hint,ty⟩

def Binding.answer (a : Binding c) (n : Nat) : Option Ground := do
  let actual := a.plan.answer.type n
  guard (a.written.all (· == actual))
  return actual

-- A rule for the result of a successful construction. Constant
-- eligibility and the surrounding storage/cleanup judgment are separate.
theorem bound {cols : Gather.Columns} {dst : Gather.Target cols}
    {env p b} {view : Gather.View Item dst} {nativeItems init h n xs value rows k j}
    {a : Binding c} {ty}
    (ok : Completed a.plan env p b view nativeItems init h n xs value rows k j)
    (accepted : a.answer rows.length = some ty) :
    ty = Gather.output rows.length dst ∧ Gather.Holds view.repr dst k value rows ∧
    a.written.all (· == ty) = true := by
  have result := completed ok
  simp only [Binding.answer,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
  obtain ⟨_,yes,rfl⟩ := accepted
  refine ⟨result.1,result.2.1,?_⟩
  simpa [guard] using yes

end Production.Standard.General.Source.Raw.Collection
