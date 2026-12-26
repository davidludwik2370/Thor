import ThorPermitStorage

/- Flatten resolved field paths to distinct formal identities. Compute all
   siblings from the same call, including rows and captures. Compare the
   effects on EACH normal exit to the declared interface. -/
namespace ThorPermitContract
open ThorRegions (Heap Ref Valid header header_exact)
open ThorContracts
set_option maxHeartbeats 2400000

structure Line where
  formal : Nat
  ref : Ref
  owner : Bool
  perm : Permission
  touches : List (Nat × Bool)
  finish : End

def Line.path (x : Line) : Path := ⟨x.touches,none,x.finish⟩

structure Env where
  loans : List (Ref × Bool) := []
  workers : List VetWorkers.Job := []
  -- One identity per writable, empty destination (including append positions).
  empty : List Nat := []

def input (e : Env) (xs : List Line) (x : Line) : Input :=
  ⟨x.ref,x.owner,(xs.filter (fun y => y.formal != x.formal)).map Line.ref,e.loans,e.workers⟩

inductive Return where
  | view (origins : List Nat)
  | owned
  deriving DecidableEq

structure Interface where
  inputs : List (Nat × Permission)
  destinations : List (Nat × Nat × Option Bool)
  outputs : List Return
  hasStatus : Bool
  deriving DecidableEq

def required (args : List (Nat × Permission)) :=
  args.filterMap fun (i,p) => match p with
    | .take g (some d) => some (i,d,g)
    | _ => none

def guarded : Permission → Bool
  | .consume g | .take g _ => g.isSome
  | _ => false

def Interface.valid (a : Interface) : Bool :=
  decide (a.inputs.map Prod.fst).Nodup &&
  decide (required a.inputs = a.destinations) &&
  decide (a.destinations.map fun d => d.2.1).Nodup &&
  (a.hasStatus || !a.inputs.any (fun p => guarded p.2)) &&
  a.outputs.all fun o => match o with
    | .owned => true
    | .view ids => !ids.isEmpty && ids.all fun i => a.inputs.any fun y => y.1 == i

-- Returns and formal paths are in declaration order. An owned output
-- either comes from a handoff (new epoch), or a fresh callee root.
structure Result where
  kind : Return
  ref : Ref

structure Exit where
  status : Bool
  args : List Line
  results : List Result

def moved (v : Ref) := { v with epoch := v.epoch + 1 }
def transfers (xs : List Line) := xs.filterMap fun x =>
  if x.finish = .result then some (moved x.ref) else none

def owned (rs : List Result) := rs.filterMap fun y =>
  if y.kind = .owned then some y.ref else none

def stores (xs : List Line) := xs.filterMap fun x => match x.finish with
  | .store d => some d
  | _ => none

def supplies (xs : List Line) (fresh : List Ref) (y : Result) : Bool :=
  match y.kind with
  | .owned => decide (y.ref ∈ transfers xs ∨ y.ref ∈ fresh)
  | .view ids => xs.any fun x => decide (x.formal ∈ ids ∧ x.finish = .retain) &&
      contained x.ref y.ref

def conforms (a : Interface) (z : Exit) :=
  a.valid && decide (z.args.map (fun x => (x.formal,x.perm)) = a.inputs) &&
    decide (z.results.map Result.kind = a.outputs)

def admit (h : Heap) (e : Env) (a : Interface) (fresh : List Ref) (z : Exit) :=
  conforms a z &&
  z.args.all (fun x => check h (input e z.args x) x.perm z.status x.path) &&
  (stores z.args).all (fun d => decide (d ∈ e.empty)) &&
  decide (stores z.args).Nodup &&
  decide ((owned z.results).map Ref.slot).Nodup &&
  z.results.all (supplies z.args fresh) &&
  (transfers z.args).all (fun v => decide (v ∈ owned z.results)) &&
  fresh.all (fun v => z.args.all fun x => v.slot != x.ref.slot)

theorem checked {h e a fresh z} (ok : admit h e a fresh z) {x} (mem : x ∈ z.args) :
    check h (input e z.args x) x.perm z.status x.path := by
  simp only [admit,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.1.1.1.1.1.1.2 x mem

theorem unique {α β : Type} {f : α → β} {xs : List α} {x y}
    (nd : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,my,eq.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,mx,eq⟩)).elim
    · exact ih nd.2 mx my

theorem arguments {a z} (ok : conforms a z) : (z.args.map Line.formal).Nodup := by
  simp only [conforms,Interface.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have nd := ok.1.1.1.1.1.1
  rw [← ok.1.2,List.map_map] at nd
  exact nd

theorem distinct {h e a fresh z} (ok : admit h e a fresh z) {x y}
    (mem : x ∈ z.args) (other : y ∈ z.args) (neq : x ≠ y) (linear : x.perm.linear) :
    y.ref.slot ≠ x.ref.slot := by
  have conf : conforms a z := by
    simp only [admit,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1.1.1
  have diff : y.formal ≠ x.formal :=
    fun eq => neq (unique (arguments conf) mem other eq.symm)
  have permit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (checked ok mem)).1).1).1
  apply no_sibling permit linear y.ref
  exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨other,bne_iff_ne.mpr diff⟩,rfl⟩

def commit (h : Heap) (args : List Line) : Heap := fun i =>
  match args.find? (fun x => x.ref.slot == i) with
  | none => h i
  | some x => after h i x.finish i

theorem linear {h e a fresh z} (ok : admit h e a fresh z) {x} (mem : x ∈ z.args)
    (changed : x.finish ≠ .retain) : x.perm.linear := by
  have path := checked ok mem
  simp only [check,Bool.and_eq_true,Line.path] at path
  have ending := path.1.1.2
  cases p : x.perm <;> simp [p,matchesEnd,changed,Permission.linear] at ending ⊢

theorem simultaneous {h e a fresh z} (ok : admit h e a fresh z) {x} (mem : x ∈ z.args) :
    commit h z.args x.ref.slot = after h x.ref.slot x.finish x.ref.slot := by
  unfold commit
  cases found : z.args.find? (fun y => y.ref.slot == x.ref.slot) with
  | none =>
    have bad := List.find?_eq_none.mp found x mem
    simp at bad
  | some y =>
    have other := List.mem_of_find?_eq_some found
    have eq : y.ref.slot = x.ref.slot := by simpa using List.find?_some found
    by_cases same : x = y
    · subst y; rfl
    have left : x.finish = .retain :=
      Decidable.byContradiction fun ne => distinct ok mem other same (linear ok mem ne) eq
    have right : y.finish = .retain :=
      Decidable.byContradiction fun ne => distinct ok other mem (Ne.symm same) (linear ok other ne) eq.symm
    simp [left,right]

theorem erasedCall {h e a fresh z} (ok : admit h e a fresh z) {x} (mem : x ∈ z.args) :
    erased h x.ref x.path =
      some (x.touches.map (fun iw => (x.ref.slot,x.ref.base+iw.1)),after h x.ref.slot x.finish) ∧
    (Valid (commit h z.args) x.ref ↔ x.finish = .retain) ∧
    (x.finish = .result ∨ (∃ d, x.finish = .store d) → Valid (commit h z.args) (moved x.ref)) := by
  have path := checked ok mem
  refine ⟨(erase path).1,?_⟩
  simp only [check,permits,input,Bool.and_eq_true,header_exact] at path
  have before := path.1.1.1.1.1.1.1.1
  simp only [Valid,moved,simultaneous ok mem]
  cases x.finish <;> simp [after,ThorRegions.retire,ThorRegions.replace,before.1,before.2.1,
    before.2.2.1,before.2.2.2.1,before.2.2.2.2.1] <;> exact before.2.2.2.2.2

theorem views {h e a fresh z} (ok : admit h e a fresh z) {y} (mem : y ∈ z.results)
    {ids} (view : y.kind = .view ids) :
    Valid (commit h z.args) y.ref ∧
      ∃ x ∈ z.args, x.formal ∈ ids ∧ x.finish = .retain ∧ contained x.ref y.ref := by
  have actual := ok
  simp only [admit,Bool.and_eq_true,List.all_eq_true] at actual
  have suppliesView := actual.1.1.2 y mem
  simp only [supplies,view,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at suppliesView
  obtain ⟨x,hx,⟨named,keep⟩,within⟩ := suppliesView
  exact ⟨returned_view ((erasedCall ok hx).2.1.mpr keep) within,x,hx,named,keep,within⟩

theorem outputs {h e a fresh z} (ok : admit h e a fresh z) :
    ((owned z.results).map Ref.slot).Nodup ∧
    (stores z.args).Nodup ∧ (∀ d ∈ stores z.args, d ∈ e.empty) ∧
    (∀ v ∈ transfers z.args, v ∈ owned z.results) ∧
    ∀ v ∈ owned z.results, v ∈ fresh ∨ (v ∈ transfers z.args ∧ Valid (commit h z.args) v) := by
  have actual := ok
  simp only [admit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at actual
  obtain ⟨⟨⟨⟨⟨⟨_,slots⟩,nd⟩,nd'⟩,sources⟩,delivered⟩,_⟩ := actual
  refine ⟨nd',nd,slots,delivered,?_⟩
  intro v mem
  obtain ⟨y,hy,prod⟩ := List.mem_filterMap.mp mem
  split at prod <;> try contradiction
  rename_i eq
  cases prod
  have source := sources y hy
  simp only [supplies,eq,decide_eq_true_eq] at source
  rcases source with movedHere | allocated
  · refine Or.inr ⟨movedHere,?_⟩
    obtain ⟨x,hx,returned⟩ := List.mem_filterMap.mp movedHere
    split at returned <;> try contradiction
    rename_i transfer
    rw [← Option.some.inj returned]
    exact (erasedCall ok hx).2.2 (Or.inl transfer)
  · exact Or.inl allocated

-- A drained outer table keeps its header. Each row is a distinct
-- whole-owner obligation, including rows not named in the source.
def drain (outer : Line) (rows : List Line) :=
  (outer.formal,Permission.write) :: rows.map (fun row => (row.formal,.consume none))

theorem drained {h e a fresh z} (ok : admit h e a fresh z) {outer rows}
    (shape : z.args = outer :: rows) (decl : a.inputs = drain outer rows) :
    Valid (commit h z.args) outer.ref ∧
    ∀ row ∈ rows, row.finish = .release ∧ ¬ Valid (commit h z.args) row.ref := by
  have args := ok
  simp only [admit,conforms,Bool.and_eq_true,decide_eq_true_eq] at args
  have aligned := args.1.1.1.1.1.1.1.1.2
  simp only [shape,decl,drain,List.map_cons,List.cons.injEq,Prod.mk.injEq,
    List.map_inj_left] at aligned
  have outerMem : outer ∈ z.args := by simp [shape]
  have outerOk := checked ok outerMem
  simp only [check,Line.path,aligned.1.2,matchesEnd,Bool.and_eq_true] at outerOk
  refine ⟨(erasedCall ok outerMem).2.1.mpr (of_decide_eq_true outerOk.1.1.2),?_⟩
  intro row hr
  have rowMem : row ∈ z.args := by simp [shape,hr]
  have rowOk := checked ok rowMem
  have perm := (aligned.2 row hr).2
  have done : row.finish = .release := by
    change row.perm = .consume none at perm
    simp only [check,Line.path,perm,matchesEnd,active,ite_true,Bool.and_eq_true,
      decide_eq_true_eq] at rowOk
    exact rowOk.1.1.2
  exact ⟨done,by rw [(erasedCall ok rowMem).2.1,done]; simp⟩

end ThorPermitContract
