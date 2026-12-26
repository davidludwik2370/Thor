import P3RowEffects

/- Expand an audited traversal into individual release instructions.
   Preserve the source location for each iteration. The surrounding
   machine chooses the continuation and is free to keep old aliases. -/
namespace Production.Standard.Contracts.Rows
open PartC Authority Containers Vetting
set_option autoImplicit false

def cleanupPlan (s : Path) (binder : Site) (outer : Window) (rows : List Window) :=
  (s.log.filter (·.root == binder)).flatMap fun a => match a.event with
    | .rows => rows.map (a.site,·)
    | .outer => [(a.site,outer)]
    | _ => []

def payload (outer : Window) (rows : List Window) (e : Event) : List Window :=
  match e with
  | .rows => rows
  | .outer => [outer]
  | _ => []

theorem projection (s binder outer rows) :
    (cleanupPlan s binder outer rows).map Prod.snd =
      (s.actions binder).flatMap (payload outer rows) := by
  unfold cleanupPlan Path.actions
  generalize s.log.filter _ = acts
  induction acts with
  | nil => rfl
  | cons a acts ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,ih]
    cases a.event <;> simp [payload,Function.comp_def]

theorem checkedPlan {p s d h outer rows} (ok : Checked p s d) (t : Table h outer rows)
    (kind : d.clause.kind = .drain ∨ d.clause.kind = .consume)
    (absent : d.destination = none) :
    Releases h ((cleanupPlan s d.input.binder outer rows).map Prod.snd)
      (applyTable h outer rows (s.actions d.input.binder)) := by
  rw [projection]
  have good := ok.agrees
  obtain ⟨k,ran⟩ := canDrain t.elements (List.pairwise_cons.mp t.separate).2
  have all : Releases h rows (dropRows h rows) := released ran ▸ ran
  rcases kind with hd | hc
  · simp [correct,hd,absent] at good
    rw [good.2]
    simpa [payload,applyTable] using all
  · simp [correct,hc,absent] at good
    rw [good.2]
    cases b : d.active (outcome s) with
    | false => exact .nil _
    | true =>
      have outerOK := unaffected all outer t.ready (fun v m same =>
        (List.pairwise_cons.mp t.separate).1 v m ⟨same.1.symm,same.2.symm⟩)
      suffices compose : ∀ {u v ws}, Releases u ws v → CanEnd v outer →
          Releases u (ws ++ [outer]) (retire v outer.base) by
        simpa [payload,applyTable] using compose all outerOK
      intro u v ws path ready
      induction path with
      | nil => exact .next ready (.nil _)
      | next valid _ ih => exact .next valid (ih ready)

-- A call site can supply any actual continuation, including the outer
-- delete or a read. Matching instructions does not assume their legality.
inductive Segment (m : Flow.Machine) : m.Control → List (Site × Window) → m.Control → Prop
  | empty (x) : Segment m x [] x
  | next {x y z a w rest} (n : Nat) (emit : m.next x n = .release a w y)
      (tail : Segment m y rest z) : Segment m x ((a,w)::rest) z

theorem reachAfter {m x jobs y} (code : Segment m x jobs y) {h trace k}
    (entry : Vetting.Reach (Flow.memory m) (h,x) trace)
    (can : Releases h (jobs.map Prod.snd) k) :
    Vetting.Reach (Flow.memory m) (k,y) (trace ++ jobs.map Prod.fst) := by
  induction code generalizing h trace with
  | empty => cases can; simpa
  | @next x y z a w rest n emit tail ih =>
    cases can with
    | next ready run =>
      have one : Vetting.Reach (Flow.memory m) (retire h w.base,y) (trace ++ [a]) := by
        refine .next (site := some a) (op := some (.release w)) entry
          ⟨⟨some a,some (.release w),none,retire h w.base,y⟩,⟨n,?_⟩,rfl,rfl,rfl⟩ ?_
        · simp only [emit,Flow.perform]
        · rintro _ eq; cases eq; exact ready
      simpa using ih one run

theorem cannotRead {h w i n} (dead : ¬live h.shared w.base) :
    ¬legal h (.read w i n) := by
  rintro ⟨v,found⟩
  unfold readable at found
  obtain ⟨value,entry,_⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨left,right,parts,_⟩ := List.lookup_eq_some_iff.mp entry
  apply dead
  refine ⟨(origin w.base,value),?_,rfl,rfl⟩
  rw [parts]; simp

theorem caller {m x y p s d h outer rows trace aliasRow root}
    (ok : Checked p s d) (t : Table h outer rows)
    (kind : d.clause.kind = .drain) (absent : d.destination = none)
    (code : Segment m x (cleanupPlan s d.input.binder outer rows) y)
    (entry : Vetting.Reach (Flow.memory m) (h,x) trace)
    (member : root ∈ rows) (same : sameAllocation root.base aliasRow.base)
    {choice loc i n ty after} (use : m.next y choice = .load loc aliasRow i n ty after) :
    let k := applyTable h outer rows (s.actions d.input.binder)
    CanEnd k outer ∧ Vetting.Failure (Flow.memory m)
      ((trace ++ (cleanupPlan s d.input.binder outer rows).map Prod.fst) ++ [loc]) := by
  have run := checkedPlan ok t (.inl kind) absent
  have reached := reachAfter code entry run
  have done := drain ok t kind absent
  have dead := (drained done).2 root member _ same
  refine ⟨canReleaseOuter done,?_⟩
  let k := applyTable h outer rows (s.actions d.input.binder)
  let v := match readable k aliasRow i n with
    | some (cell,j) => bytesAt m.pointerBytes cell j n ty
    | none => ⟨ty,[],[]⟩
  let move : Flow.Move m := ⟨some loc,some (.read aliasRow i n),none,k,after v⟩
  refine ⟨_,_,loc,.read aliasRow i n,move.after,_,reached,⟨move,⟨choice,?_⟩,rfl,rfl,rfl⟩,
    True.intro,cannotRead dead,rfl,List.Sublist.refl _⟩
  simp only [use,Flow.perform]; rfl

end Production.Standard.Contracts.Rows
