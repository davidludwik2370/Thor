import P3RowPaths

/- Replay one resolved formal's events at an arbitrary call. Replay
   depends on the actions, never on a clause, its polarity or the
   return value. Separate arguments require separate storage. -/
namespace Production.Standard.Contracts.Rows
open PartC Containers Authority
set_option autoImplicit false

-- An append returning zero has no storage effect. There may be
-- arbitrarily many failed attempts. Do not infer success from a
-- caller's result variable or mint a second owner on a retry.
def delivered (events : List Event) : Bool := events.any fun
  | .put _ => true
  | .append _ b => b
  | _ => false

theorem pushDelivered {dst events b} (h : pushResult dst events = some b) :
    delivered events = b := by
  induction events with
  | nil => simpa [pushResult,delivered] using h
  | cons e es ih =>
    cases e with
    | append d done =>
      cases done
      · have hit : pushResult dst es = some b := by
          by_cases same : d = dst
          · simpa [pushResult,guard,same] using h
          · simp [pushResult,guard,same] at h; contradiction
        exact ih hit
      · rw [pushResult] at h
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
        simp only [↓reduceIte] at rest
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
        have btrue : true = b := Option.some.inj eq
        simp [delivered,← btrue]
    | _ => contradiction

theorem receipt {dst events b} (h : moved dst events = some b) : delivered events = b := by
  unfold moved at h
  split at h
  · exact pushDelivered h
  · split at h
    · rename_i empty
      simp at empty h
      simp [delivered,empty,← h]
    · split at h
      · rename_i hit
        simp at hit h
        simp [delivered,hit,← h]
      · contradiction
  · contradiction

def applyInsert (h : Heap) (w : Window) (dst : Destination) (actions : List Event) :
    Option (Heap × Destination) := do
  if delivered actions then
    let ticket ← w.owner
    return (reissue h w.base ticket,{dst with items := dst.items ++ [successor w ticket]})
  return (h,dst)

structure Checked (p : Procedure) (s : Path) (d : Demand) : Prop where
  body : audit p = some []
  declared : d ∈ p.obligations
  reached : ∃ paths, exits p = some paths ∧ s ∈ paths

theorem Checked.agrees {p s d} (ok : Checked p s d) : correct d s := by
  obtain ⟨_,ran,hit⟩ := ok.reached
  exact eachExit ok.body ran ok.declared hit

theorem insert {p s d h w} {dst : Destination} (ok : Checked p s d)
    (take : d.clause.kind = .take) (target : d.destination = some dst.path)
    (whole : CanEnd h w) (room : delivered (s.actions d.input.binder) → dst.room)
    (separate : ∀ row ∈ dst.items, ¬sameAllocation row.base w.base) :
    ∃ k after, applyInsert h w dst (s.actions d.input.binder) = some (k,after) ∧
      Insert d (outcome s) h w dst k after := by
  have sent : moved dst.path (s.actions d.input.binder) = some (d.active (outcome s)) := by
    simpa [correct,take,target] using ok.agrees
  have yes := receipt sent
  cases b : d.active (outcome s) with
  | false =>
    exact ⟨h,dst,by simp [applyInsert,yes,b],.kept take target whole b separate⟩
  | true =>
    obtain ⟨ticket,owned,_⟩ := whole.1.2.2.1
    refine ⟨_,_,?_,.moved take target whole b (room (yes.trans b)) ticket owned separate⟩
    simp [applyInsert,yes,b,owned]

def dropRows (h : Heap) (rows : List Window) :=
  rows.foldl (fun k row => retire k row.base) h

def applyTable (h : Heap) (outer : Window) (rows : List Window) (actions : List Event) :=
  actions.foldl (fun k event => match event with
    | .rows => dropRows k rows
    | .outer => retire k outer.base
    | _ => k) h

structure Table (h : Heap) (outer : Window) (rows : List Window) : Prop where
  ready : CanEnd h outer
  elements : ∀ w ∈ rows, CanEnd h w
  separate : (outer::rows).Pairwise (fun a b => ¬sameAllocation a.base b.base)

theorem released {h rows k} (r : Releases h rows k) : k = dropRows h rows := by
  induction r with
  | nil => rfl
  | next _ _ ih => exact ih

theorem Table.traversal {h outer rows} (t : Table h outer rows)
    {d : Demand} (clean : d.clause.kind = .drain) (shape : d.input.shape = .rows) :
    Drain d h outer rows (dropRows h rows) := by
  obtain ⟨apart,each⟩ := List.pairwise_cons.mp t.separate
  obtain ⟨k,trace⟩ := canDrain t.elements each
  exact ⟨clean,shape,t.ready,fun w m same => apart w m ⟨same.1.symm,same.2.symm⟩,
    rows,List.Perm.refl _,released trace ▸ trace⟩

theorem drain {p s d h outer rows} (ok : Checked p s d) (t : Table h outer rows)
    (clean : d.clause.kind = .drain) (absent : d.destination = none) :
    Drain d h outer rows (applyTable h outer rows (s.actions d.input.binder)) := by
  have good := ok.agrees
  simp [correct,clean,absent] at good
  rw [good.2]
  exact t.traversal clean good.1

theorem consume {p s d h outer rows} (ok : Checked p s d) (t : Table h outer rows)
    (all : d.clause.kind = .consume) (absent : d.destination = none) :
    Consume d (outcome s) h outer rows (applyTable h outer rows (s.actions d.input.binder)) := by
  have good := ok.agrees
  simp [correct,all,absent] at good
  rw [good.2]
  cases b : d.active (outcome s) with
  | false => exact .kept all good.1 b t.ready t.elements t.separate
  | true => exact .finished all good.1 b (t.traversal rfl good.1)

end Production.Standard.Contracts.Rows
