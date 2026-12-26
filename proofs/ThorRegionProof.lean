import ThorRegionCode

/- An observation can stop before a loop guard. It cannot invent a
   return or trigger cleanup. Every non-suspended outcome is stable
   forever. We compare infinite executions by all finite observations. -/
namespace ThorRegionProof
open ThorRegionExit ThorRegionCode
open ThorRegionLoops (condition follow stopped resume loop guardAt visit casesFrom)
open ThorCompositionPilot (World)
open ThorRegionSwitch (Eval)
variable {E F : Type}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def settled : Exit → Bool
  | .pending _ => false
  | _ => true

def Ext (x y : Result) : Prop := settled x.exit = true → y = x
def Later (a b : Run) : Prop := ∀ w, Ext (a w) (b w)

theorem exactResult (x) : Ext x x := fun _ => rfl
theorem identical (a) : Later a a := fun _ => exactResult _

theorem sequential {x y a b} (first : Ext x y) (rest : Later a b) :
    Ext (thenRun x a) (thenRun y b) := by
  unfold thenRun
  split
  · rename_i h
    rw [first (by rw [h]; rfl),h]
    exact rest _
  · intro h; rw [first h]; simp_all

theorem after {x y a b} (first : Ext x y) (rest : Later a b) :
    Ext (protect x a) (protect y b) := by
  by_cases ready : clean x.exit = true
  · have ok : settled x.exit = true := by cases h : x.exit <;> simp_all [clean,settled]
    rw [first ok]
    simp only [protect,ready,ite_true]
    intro h
    have later : settled (a x.world).exit = true := by
      cases r : (a x.world).exit <;> simp_all [settled]
    rw [rest _ later]
  · intro h
    rw [protect,ite_eq_right ready] at h
    rw [first h]
    simp [protect,ready]

theorem doneLabel {x y} (h : Ext x y) (label) :
    Ext (stopped label x) (stopped label y) := by
  intro done
  have ok : settled x.exit = true := by
    cases e : x.exit <;> simp_all [settled,stopped]
  rw [h ok]

-- Every continuation here can run only after a completed subcomputation.
theorem branches {a b d e} (yes : Later a b) (no : Later d e) (env p out) :
    Ext (condition false env p out a d) (condition false env p out b e) := by
  cases out with
  | leave | diverge => exact exactResult _
  | ok u xs =>
    simp only [condition,bindOut]
    split
    · exact yes _
    · split
      · exact no _
      · exact exactResult _

theorem falls {x y a b} (h : Ext x y) (tail : Later a b) (label) :
    Ext (follow label x a) (follow label y b) := by
  by_cases ok : settled x.exit = true
  · rw [h ok]
    unfold follow
    split
    · split
      · exact tail _
      · exact exactResult _
    · exact exactResult _
  · intro bad
    cases e : x.exit <;> simp_all [settled,follow,stopped]

theorem through {a b : Nat → Run} (h : ∀ i, Later (a i) (b i)) (p label n i) :
    Later (casesFrom p label a n i) (casesFrom p label b n i) := by
  induction n generalizing i with
  | zero => exact identical _
  | succ n ih => exact fun w => falls (h i w) (ih _) _

open ThorRegionSwitch (scan alternatives fallback choose)
theorem predicate {a b d e} (yes : Later a b) (no : Later d e)
    (env) (ev : Eval E) (v t) :
    Later (ThorRegionSwitch.test false env ev v t a d)
      (ThorRegionSwitch.test false env ev v t b e) := by
  intro w
  unfold ThorRegionSwitch.test
  cases ev t.rhs w with
  | leave | diverge => exact exactResult _
  | ok u args =>
    simp only [bindOut]
    cases (ThorExpressionOps.engine World false env.cfg.word env.lib).run t.op (v::args) u with
    | leave | diverge => exact exactResult _
    | ok z xs =>
      simp only
      split
      · exact yes _
      · exact no _

theorem row {a b d e} (yes : Later a b) (no : Later d e)
    (env) (ev : Eval E) (v tests) :
    Later (alternatives env ev v a d tests) (alternatives env ev v b e tests) := by
  induction tests with
  | nil => exact no
  | cons x xs ih => exact predicate yes ih _ _ _ _

theorem first {a b : Nat → Run} (h : ∀ i, Later (a i) (b i))
    (env) (ev : Eval E) (v miss rows i d) :
    Later (scan env ev v a miss rows i d) (scan env ev v b miss rows i d) := by
  induction rows generalizing i d with
  | nil => cases d; exact identical _; exact h _
  | cons ys rows ih =>
    cases ys with
    | nil => exact ih _ _
    | cons => exact row (h _) (ih _ _) _ _ _ _

theorem selected {a b : Nat → Run} (h : ∀ i, Later (a i) (b i))
    (env) (ev : Eval E) (p x rows miss) :
    Later (choose env ev p x rows a miss) (choose env ev p x rows b miss) := by
  intro w
  unfold choose
  cases ev x w with
  | leave | diverge => exact exactResult _
  | ok u xs =>
    simp only [bindOut]
    split
    · exact first h _ _ _ _ _ _ _ _
    · exact exactResult _

theorem routed {x y a b} (h : Ext x y) (rest : Later a b) (id) :
    Ext (resume id x a) (resume id y b) := by
  by_cases ok : settled x.exit = true
  · rw [h ok]
    unfold resume
    split
    · exact rest _
    · split
      · exact rest _
      · exact exactResult _
    · exact exactResult _
  · intro bad
    cases e : x.exit <;> simp_all [settled,resume,stopped]

theorem iterations {body body' post post' : Run}
    (hb : Later body body') (hp : Later post post')
    (env l) (ev : Eval E) (test n extra i) :
    Later (loop env l (guardAt env l.site ev test) body post n i)
      (loop env l (guardAt env l.site ev test) body' post' (n+extra) i) := by
  induction n generalizing i with
  | zero => intro w h; contradiction
  | succ n ih =>
    rw [Nat.succ_add,loop,loop]
    intro w
    refine branches ?_ (identical pass) _ _ _
    intro u
    refine routed (sequential (exactResult _) hb) ?_ _
    exact fun z => sequential (hp z) (ih _)

theorem afterAt {x y : Result} {a b : ThorTyped.Site → Run}
    (h : Ext x y) (cl : ∀ p, Later (a p) (b p)) (p) :
    Ext (protect x (a (trigger p x.exit))) (protect y (b (trigger p y.exit))) := by
  by_cases ready : settled x.exit = true
  · rw [h ready]
    exact after (exactResult x) (cl _)
  · intro done
    cases e : x.exit <;> simp_all [settled,protect,clean]

theorem more (env) (ev : Eval E) (s n extra) :
    Later (source env ev n s) (source env ev (n+extra) s) := by
  induction s with
  | skip | exec => exact identical _
  | seq a b ia ib => exact fun w => sequential (ia w) ib
  | deferred f rest cl ih => exact fun w => after (ih w) cl
  | located p f rest cl ih => exact fun w => afterAt (ih w) cl _
  | block label body ih => exact fun w => doneLabel (ih w) _
  | branch p x a b ia ib => exact fun w => branches ia ib _ _ _
  | switch p id x rows miss arm ih =>
    exact selected (fun _ => through ih _ _ _ _) _ _ _ _ _ _
  | loop l test body post ib ip => exact iterations ib ip _ _ _ _ _ _ _

theorem finalized {x y} (h : Ext x y) (rs) :
    Ext (finish rs x) (finish rs y) := by
  intro done
  have ok : settled x.exit = true := by
    cases e : x.exit <;> simp_all [settled,finish]
  rw [h ok]

abbrev History := Nat → Result
-- A divergent primitive may settle the observation without completing
-- execution. A settled observation is unique, even in that case.
def Settles (obs : History) (r : Result) := settled r.exit = true ∧ ∃ n, obs n = r
def Completes (obs : History) (r : Result) := Settles obs r ∧ r.exit ≠ .diverged
def Infinite (obs : History) := ∀ n, settled (obs n).exit = false
def Diverges (obs : History) := Infinite obs ∨ ∃ n, (obs n).exit = .diverged
def Stable (obs : History) := ∀ n k, Ext (obs n) (obs (n+k))

theorem unique {obs : History} (h : Stable obs) {x y}
    (hx : Settles obs x) (hy : Settles obs y) : x = y := by
  obtain ⟨sx,n,rfl⟩ := hx
  obtain ⟨sy,m,rfl⟩ := hy
  rw [← h n m sx,Nat.add_comm,h m n sy]

theorem exclusive {obs : History} {r} (forever : Infinite obs) :
    ¬ Settles obs r := by
  rintro ⟨done,i,rfl⟩
  rw [forever i] at done
  contradiction

theorem dichotomy {obs : History} (h : Stable obs) :
    Infinite obs ∨ ∃ r, Settles obs r ∧ ∀ u, Settles obs u → r = u := by
  by_cases runs : Infinite obs
  · exact .inl runs
  · unfold Infinite at runs
    simp at runs
    obtain ⟨n,s⟩ := runs
    have done : Settles obs (obs n) := ⟨s,n,rfl⟩
    exact .inr ⟨_,done,fun _ => unique h done⟩

theorem disjoint {obs : History} (h : Stable obs) {r}
    (runs : Diverges obs) (done : Completes obs r) : False := by
  rcases runs with forever | ⟨m,spins⟩
  · exact exclusive forever done.1
  · have s : Settles obs (obs m) := ⟨by rw [spins]; rfl,m,rfl⟩
    exact done.2 (congrArg Result.exit (unique h done.1 s) |>.trans spins)

theorem outcome {obs : History} (h : Stable obs) :
    Diverges obs ↔ ¬ ∃ r, Completes obs r := by
  constructor
  · rintro runs ⟨r,done⟩
    exact disjoint h runs done
  · intro never
    rcases dichotomy h with runs | ⟨r,done,_⟩
    · exact .inl runs
    · by_cases spin : r.exit = .diverged
      · obtain ⟨_,m,rfl⟩ := done
        exact .inr ⟨m,spin⟩
      · exact False.elim (never ⟨r,done,spin⟩)

def observe (env : Env) (ev : Eval E) (s : Stmt E) (w : World) : History :=
  fun n => finish env.results (source env ev n s w)

def delivered (env : Env) (run : Eval F) (code : Code F) (w : World) : History :=
  fun n => finish env.results (execute env run n code [] w)

theorem stable (env) (ev : Eval E) (s w) : Stable (observe env ev s w) :=
  fun n k => finalized (more env ev s n k w) _

theorem allDepths {ev : Eval E} {run : Eval F} {g : E → F} (h : Linked ev run g)
    (env s w) : delivered env run (lower g s) w = observe env ev s w :=
  funext fun n => full h env n s w

theorem complete {ev : Eval E} {run : Eval F} {g : E → F} (h : Linked ev run g)
    (env s w) :
    let dst := delivered env run (lower g s) w
    let src := observe env ev s w
    Stable dst ∧ (∀ r, Completes dst r ↔ Completes src r) ∧
      (Diverges dst ↔ Diverges src) ∧ (Infinite dst ↔ Infinite src) := by
  dsimp only
  rw [allDepths h]
  exact ⟨stable env ev s w,fun _ => Iff.rfl,Iff.rfl,Iff.rfl⟩

-- Any validated local rewrite can replace a subregion in the emitted
-- program. Equality at an empty boundary suffices even under live defers.
theorem ambient (env) (run : Eval F) (n) (code : Code F) (fs w) :
    execute env run n code fs w = drain fs (execute env run n code [] w) := by
  induction code generalizing fs w with
  | chain a b ia ib =>
    simp only [execute]
    cases (execute env run n a [] w).exit <;> simp only [drain,ib fs]
  | push f rest ih ir =>
    simp only [execute]
    rw [ir (_::fs),ir [_],unwind,unwind]
    rfl
  | onExit => simp only [execute,ThorRegionExit.located,drain]
  | _ => simp only [execute,drain]

def Same (env) (run : Eval F) (a b : Code F) :=
  ∀ n, execute env run n a [] = execute env run n b []

-- The relation permits simultaneous substitutions, including in the
-- body and the post of the same loop or in multiple arms of a switch.
inductive Rewrites (env : Env) (run : Eval F) : Code F → Code F → Prop where
  | checked {a b} (h : Same env run a b) : Rewrites env run a b
  | chain {a a' b b'} : Rewrites env run a a' → Rewrites env run b b' →
      Rewrites env run (.chain a b) (.chain a' b')
  | push {f f' a a'} : Rewrites env run f f' → Rewrites env run a a' →
      Rewrites env run (.push f a) (.push f' a')
  | onExit (p) {f f' : ThorTyped.Site → Code F} {a a'} :
      (∀ site, Rewrites env run (f site) (f' site)) → Rewrites env run a a' →
      Rewrites env run (.onExit p f a) (.onExit p f' a')
  | boundary (i) {a a'} : Rewrites env run a a' →
      Rewrites env run (.boundary i a) (.boundary i a')
  | split (p x) {a a' b b'} : Rewrites env run a a' → Rewrites env run b b' →
      Rewrites env run (.split p x a b) (.split p x a' b')
  | dispatch (p i x t m) {a a' : Nat → Code F} :
      (∀ j, Rewrites env run (a j) (a' j)) →
      Rewrites env run (.dispatch p i x t m a) (.dispatch p i x t m a')
  | cycle (l test) {a a' b b'} : Rewrites env run a a' → Rewrites env run b b' →
      Rewrites env run (.cycle l test a b) (.cycle l test a' b')

theorem replace {env} {run : Eval F} {a b : Code F} (r : Rewrites env run a b) (n fs) :
    execute env run n a fs = execute env run n b fs := by
  induction r generalizing fs with
  | checked h =>
    funext w
    rw [ambient,ambient env run n _ fs w, h n]
  | chain _ _ ia ib => simp only [execute,ia,ib]
  | push _ _ ih ir => simp only [execute,ih,ir]
  | onExit _ _ _ ih ir => simp only [execute,ih,ir]
  | boundary _ _ ih => simp only [execute,ih]
  | split _ _ _ _ ia ib => simp only [execute,ia,ib]
  | dispatch _ _ _ _ _ _ ih => simp only [execute,ih]
  | cycle _ _ _ _ ia ib => simp only [execute,ia,ib]

theorem contextual {ev : Eval E} {run : Eval F} {g : E → F}
    (h : Linked ev run g) {env s code}
    (r : Rewrites env run (lower g s) code) (w) :
    delivered env run code w = observe env ev s w := by
  rw [← allDepths h]
  funext n
  simp only [delivered,replace r]

end ThorRegionProof
