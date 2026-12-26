import ThorInvokeOrder

/- Independent extension of the two observation indices. In particular
   a suspended call in an expression is not a normal scope exit. -/
namespace ThorInvokeControl
open ThorInvokeOrder ThorRegionExit
open ThorRegionSwitch (Eval scan alternatives fallback choose)
open ThorRegionLoops (condition follow stopped resume loop guardAt visit casesFrom)
open ThorRegionCode (Stmt source)
open ThorCompositionPilot (World)
variable {E : Type} {a b : Eval E}
set_option maxHeartbeats 1600000

theorem seq {x y f g} (h : Ext x y) (k : Later f g) :
    Ext (thenRun x f) (thenRun y g) := by
  rcases h with rfl | wait
  · unfold thenRun
    split
    · exact k _
    · exact equal _
  · right
    unfold thenRun
    split
    · rename_i done; rw [done] at wait; contradiction
    · exact wait

theorem quiet {x} (h : Waiting x) : clean x = false := by
  cases x <;> simp_all [Waiting,clean]

theorem protectedAt {x y : Result} {f g : Exit → Run}
    (h : Ext x y) (k : ∀ e, Later (f e) (g e)) :
    Ext (protect x (f x.exit)) (protect y (g y.exit)) := by
  rcases h with rfl | wait
  · simp only [protect]
    split
    · rcases k x.exit x.world with same | paused
      · rw [same]; exact equal _
      · right
        split
        · rename_i normal; rw [normal] at paused; contradiction
        · exact paused
    · exact equal _
  · right
    rw [protect]
    simp only [quiet wait,Bool.false_eq_true,ite_false]
    exact wait

theorem block {x y} (h : Ext x y) (i) : Ext (stopped i x) (stopped i y) := by
  rcases h with rfl | wait
  · exact equal _
  · right
    unfold stopped
    split
    · rename_i z; rw [z] at wait; contradiction
    · exact wait

theorem arms {x y f g} (h : Ext x y) (k : Later f g) (i) :
    Ext (follow i x f) (follow i y g) := by
  rcases h with rfl | wait
  · unfold follow
    split
    · split
      · exact k _
      · exact equal _
    · exact equal _
  · right
    unfold follow
    split
    · rename_i z; rw [z] at wait; contradiction
    · unfold stopped
      split
      · rename_i z; rw [z] at wait; contradiction
      · exact wait

theorem armList {f g : Nat → Run} (h : ∀ i, Later (f i) (g i)) (p label n i) :
    Later (casesFrom p label f n i) (casesFrom p label g n i) := by
  induction n generalizing i with
  | zero => exact identical _
  | succ n ih => exact fun w => arms (h i w) (ih _) _

theorem row (h : Step a b) {f g d e} (yes : Later f g) (no : Later d e)
    (env v tests) : Later (alternatives env a v f d tests) (alternatives env b v g e tests) := by
  induction tests with
  | nil => exact no
  | cons t ts ih =>
    intro w
    simp only [alternatives,ThorRegionSwitch.test]
    apply binds (h _ w)
    intro args u
    apply binds (same _)
    intro xs
    split
    · exact yes
    · exact ih

theorem rows (h : Step a b) {f g : Nat → Run} (hit : ∀ i, Later (f i) (g i))
    (env v miss rs i d) :
    Later (scan env a v f miss rs i d) (scan env b v g miss rs i d) := by
  induction rs generalizing i d with
  | nil => cases d; exact identical _; exact hit _
  | cons r rs ih =>
    cases r with
    | nil => exact ih _ _
    | cons => exact row h (hit _) (ih _ _) _ _ _

theorem selected (h : Step a b) {f g : Nat → Run} (hit : ∀ i, Later (f i) (g i))
    (env p x rs miss) :
    Later (choose env a p x rs f miss) (choose env b p x rs g miss) := by
  intro w
  unfold choose
  apply binds (h x w)
  intro xs u
  split
  · exact rows h hit _ _ _ _ _ _ _
  · exact equal _

theorem choice (h : Step a b) (env p ds x) :
    Later (ThorRegionSwitch.assign env a p ds x) (ThorRegionSwitch.assign env b p ds x) := by
  intro w
  unfold ThorRegionSwitch.assign
  rcases addresses h ds w with eq | ⟨u,stop⟩
  · rw [eq]
    cases ThorAssignments.collect b ds w with
    | ok =>
      simp only
      apply selected h
      intro i
      cases x.value i with
      | none => exact identical _
      | some y => exact fun u => binds (h y u) (fun _ => identical _) _
    | _ => exact equal _
  · rw [stop]; exact .inr trivial

theorem action (h : Step a b) (env x) :
    Later (ThorRegionCode.atom env a x) (ThorRegionCode.atom env b x) := by
  cases x with
  | assign s => exact fun w => binds (assignment h _ _ w) (fun _ => identical _) _
  | update op d x => exact fun w => binds (compound h _ _ _ _ _ w) (fun _ => identical _) _
  | choice => exact choice h _ _ _ _
  | effect x | give _ x => exact fun w => binds (h x w) (fun _ => identical _) _
  | _ => exact identical _

theorem guarded {x y f g d e} (h : Grow x y) (yes : Later f g) (no : Later d e) (env p) :
    Ext (condition false env p x f d) (condition false env p y g e) := by
  apply binds h
  intro xs
  split
  · exact yes
  · split
    · exact no
    · exact identical _

theorem resumed {x y f g} (h : Ext x y) (k : Later f g) (i) :
    Ext (resume i x f) (resume i y g) := by
  rcases h with rfl | wait
  · unfold resume
    split
    · exact k _
    · split
      · exact k _
      · exact equal _
    · exact equal _
  · unfold resume
    split
    · rename_i z; rw [z] at wait; contradiction
    · rename_i z; rw [z] at wait; contradiction
    · right
      unfold stopped
      split
      · rename_i z; rw [z] at wait; contradiction
      · exact wait

theorem iterations (h : Step a b) {f g d e} (body : Later f g) (post : Later d e)
    (env l test n extra i) :
    Later (loop env l (guardAt env l.site a test) f d n i)
          (loop env l (guardAt env l.site b test) g e (n+extra) i) := by
  induction n generalizing i with
  | zero => exact fun _ => .inr trivial
  | succ n ih =>
    rw [Nat.succ_add,loop,loop]
    intro w
    refine guarded (h _ _) ?_ (identical _) _ _
    intro u
    refine resumed (seq (equal _) body) ?_ _
    exact fun z => seq (post z) (ih _)

theorem regions (h : Step a b) (env) (s : Stmt E) (n extra) :
    Later (source env a n s) (source env b (n+extra) s) := by
  induction s with
  | skip => exact identical _
  | exec => exact action h _ _
  | seq _ _ ia ib => exact fun w => seq (ia w) ib
  | deferred f rest cl ih =>
    exact fun w => protectedAt (f := fun _ => source env a n f)
      (g := fun _ => source env b (n+extra) f) (ih w) (fun _ => cl)
  | located p f rest cl ih =>
    exact fun w => protectedAt (f := fun e => source env a n (f (trigger p e)))
      (g := fun e => source env b (n+extra) (f (trigger p e))) (ih w) (fun _ => cl _)
  | block label body ih => exact fun w => block (ih w) _
  | branch p x _ _ ia ib => exact fun w => guarded (h x w) ia ib _ _
  | switch p id x rs miss arm ih =>
    exact selected h (fun _ => armList ih _ _ _ _) _ _ _ _ _
  | loop l test body post ib ip => exact iterations h ib ip _ _ _ _ _ _

end ThorInvokeControl
