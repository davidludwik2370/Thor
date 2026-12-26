import P3GeneralNestedProofs
import P3RowTrace

/- Relate the general reader's live nested-slice representation to
   the abstract row contract. No caller-supplied list of owners. The
   boundary reads the current headers in order, keeping the permission
   and generation of each one. This is the fully owned case only. -/
namespace Production.Standard.General.Resolved.Core.Nested
open PartC Control Contracts.Rows
set_option autoImplicit false

def headerAt (raw : Value) (off i : Nat) :=
  decode 0 true (bytesAt 8 raw (off + i*16) 16 "slice-header")

def owners (h : Heap) (outer : Window) : Option (List Window) := do
  guard (outer.size % 16 == 0)
  let (block,off) ← readable h outer 0 outer.size
  let rows ← (List.range (outer.size/16)).mapM (headerAt block off)
  guard ((outer::rows).all (Flow.endable h))
  guard ((outer::rows).Pairwise (fun a b => ¬sameAllocation a.base b.base))
  return rows

-- The relation is positional. A dropped, duplicated, reordered or
-- undecodable entry cannot qualify as a successful extraction.
def paired {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | [],[] => True
  | x::xs,y::ys => r x y ∧ paired r xs ys
  | _,_ => False

private theorem enumerate {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ paired (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [paired]
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases h : f x with
    | none => cases ys <;> simp [paired,h]
    | some y =>
      cases ys with
      | nil => cases t : xs.mapM f <;> simp [paired]
      | cons z zs =>
        simp only [paired,h,← ih]
        cases xs.mapM f <;> simp

def ExactRows (h : Heap) (outer : Window) (rows : List Window) : Prop :=
  outer.size % 16 = 0 ∧
  ∃ block off, readable h outer 0 outer.size = some (block,off) ∧
    paired (fun i w => headerAt block off i = some w)
      (List.range (outer.size/16)) rows

theorem ownersIff {h outer rows} :
    owners h outer = some rows ↔
      ExactRows h outer rows ∧ Contracts.Rows.Table h outer rows := by
  constructor
  · intro ok
    unfold owners at ok
    obtain ⟨_,aligned,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨block,off⟩,read,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨xs,headers,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,live,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,apart,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    simp [guard,failure] at aligned live apart
    refine ⟨⟨aligned,block,off,read,(enumerate _ _ _).mp headers⟩,?_⟩
    exact ⟨Flow.endableIff.mp live.1,fun w m => Flow.endableIff.mp (live.2 w m),by simpa using apart⟩
  · rintro ⟨⟨aligned,block,off,read,headers⟩,ready,elements,separate⟩
    have exactRows := (enumerate _ _ _).mpr headers
    unfold owners
    have live : (outer::rows).all (Flow.endable h) := by
      simp only [List.all_cons,Bool.and_eq_true,List.all_eq_true,Flow.endableIff]
      exact ⟨ready,elements⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,aligned],?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(block,off),read,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨rows,exactRows,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp only [guard,live,ite_true]; rfl,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(),by simp only [guard,ite_eq_left separate]; rfl,rfl⟩

-- Given a checked path, the actual table determines every release
-- in its source-located cleanup trace, including the empty traversal.
theorem checkedDrain {h outer rows p s d}
    (seen : owners h outer = some rows) (body : Contracts.Rows.Checked p s d)
    (kind : d.clause.kind = .drain) (absent : d.destination = none) :
    let final := applyTable h outer rows (s.actions d.input.binder)
    Contracts.Containers.Drain d h outer rows final ∧
    Contracts.Containers.Releases h
      ((cleanupPlan s d.input.binder outer rows).map Prod.snd) final := by
  have ready := (ownersIff.mp seen).2
  exact ⟨Contracts.Rows.drain body ready kind absent,
    checkedPlan body ready (.inl kind) absent⟩

-- An alias may have an arbitrary offset and may escape the caller.
-- The postcondition singles out all and only the retired generations.
theorem drainAliases {h outer rows p s d}
    (seen : owners h outer = some rows) (body : Contracts.Rows.Checked p s d)
    (kind : d.clause.kind = .drain) (absent : d.destination = none) :
    let final := applyTable h outer rows (s.actions d.input.binder)
    (cleanupPlan s d.input.binder outer rows).map Prod.snd = rows ∧
      Authority.CanEnd final outer ∧
      ∀ r, live final.shared r ↔ live h.shared r ∧
        ∀ row ∈ rows, ¬sameAllocation row.base r := by
  obtain ⟨post,steps⟩ := checkedDrain seen body kind absent
  have ordered : (cleanupPlan s d.input.binder outer rows).map Prod.snd = rows := by
    have agreed := body.agrees
    simp [correct,kind,absent] at agreed
    rw [projection,agreed.2]
    simp [Contracts.Rows.payload]
  rw [ordered] at steps
  exact ⟨ordered,Contracts.Containers.unaffected steps outer post.2.2.1 post.2.2.2.1,
    Contracts.Containers.remaining steps⟩

end Production.Standard.General.Resolved.Core.Nested
