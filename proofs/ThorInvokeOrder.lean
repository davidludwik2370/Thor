import ThorInvokeProgram

/- A deeper observation may replace a suspension but cannot change a
   delivered value, an actual fault, or a divergent primitive. Keep these
   facts valid through every place a call can be nested in 8.3 and 8.4. -/
namespace ThorInvokeOrder
open ThorCompositionPilot (World)
open ThorExpressions (Engine Out Source Pack evaluate next)
open ThorRegionExit (Result Run Exit Env bindOut)
open ThorRegionSwitch (Eval)
open ThorAssignments (collect)
variable {I E A : Type}
set_option maxHeartbeats 1800000

def Grow (x y : ThorLocalEmission.Result World A) : Prop :=
  x = y ∨ ∃ w, x = .leave 4 w

def EngineStep (a b : Engine World I) := ∀ i xs w, Grow (a.run i xs w) (b.run i xs w)
def Step (a b : Eval E) := ∀ i w, Grow (a i w) (b i w)

def Waiting : Exit → Prop
  | .pending _ | .abort 4 => True
  | _ => False

def Ext (x y : Result) : Prop := x = y ∨ Waiting x.exit
def Later (a b : Run) := ∀ w, Ext (a w) (b w)

theorem same (x : ThorLocalEmission.Result World A) : Grow x x := .inl rfl
theorem equal (x) : Ext x x := .inl rfl
theorem identical (f) : Later f f := fun _ => equal _

theorem chain {x y : Out World} {a b : World → Pack → Out World}
    (h : Grow x y) (rest : ∀ w vs, Grow (a w vs) (b w vs)) :
    Grow (next x a) (next y b) := by
  rcases h with rfl | ⟨u,rfl⟩
  · cases x with
    | ok => exact rest _ _
    | _ => exact same _
  · exact .inr ⟨u,rfl⟩

theorem expressions {a b : Engine World I} (h : EngineStep a b) (sig) :
    Step (evaluate a sig) (evaluate b sig) := by
  intro e
  induction e with
  | values => exact fun _ => same _
  | pair _ _ il ir =>
    exact fun w => chain (il w) (fun u _ => chain (ir u) (fun _ _ => same _))
  | apply i _ ih => exact fun w => chain (ih w) (fun u xs => h i xs u)
  | choose _ _ _ ig ix iy =>
    intro w
    simp only [evaluate]
    apply chain (ig w)
    intro u xs
    split
    · exact ix _
    · exact iy _
  | short _ _ _ ig iy =>
    intro w
    simp only [evaluate]
    apply chain (ig w)
    intro u xs
    split
    · exact same _
    · exact iy _
  | recover p _ _ ix iy =>
    intro w
    simp only [evaluate]
    apply chain (ix w)
    intro u xs
    cases xs.getLast? with
    | none => exact same _
    | some v =>
      simp only
      split
      · exact same _
      · unfold ThorExpressions.failed
        cases p.escape with
        | none => exact iy _
        | some => exact same _

variable {a b : Eval E}

theorem binds {x y : Out World} {f g : Pack → Run} (h : Grow x y)
    (rest : ∀ vs, Later (f vs) (g vs)) (env) :
    Ext (bindOut false env x f) (bindOut false env y g) := by
  rcases h with rfl | ⟨u,rfl⟩
  · cases x with
    | ok => exact rest _ _
    | _ => exact equal _
  · exact .inr trivial

theorem push (d) {x y} (h : Grow (A := ThorAssignments.Saved) x y) :
    Grow (ThorAssignments.prepend d x) (ThorAssignments.prepend d y) := by
  rcases h with rfl | ⟨w,rfl⟩
  · exact same _
  · exact .inr ⟨w,rfl⟩

theorem addresses (h : Step a b) (ds w) : Grow (collect a ds w) (collect b ds w) := by
  induction ds generalizing w with
  | nil => exact same _
  | cons d ds ih =>
    simp only [collect]
    cases d.address with
    | none =>
      simp only
      split
      · exact push _ (ih w)
      · exact same _
    | some e =>
      simp only
      rcases h e w with eq | ⟨u,stop⟩
      · rw [eq]
        cases b e w with
        | ok v xs =>
          simp only
          cases ThorAssignments.pin d xs with
          | some => exact push _ (ih _)
          | none => exact same _
        | _ => exact same _
      · rw [stop]
        exact .inr ⟨u,rfl⟩

theorem assignment (h : Step a b) (word s w) :
    Grow (ThorAssignments.source a word s w) (ThorAssignments.source b word s w) := by
  unfold ThorAssignments.source
  rcases addresses h s.dst w with eq | ⟨u,stop⟩
  · rw [eq]
    cases collect b s.dst w with
    | ok => exact chain (h _ _) (fun _ _ => same _)
    | _ => exact same _
  · rw [stop]
    exact .inr ⟨u,rfl⟩

theorem compound (h : Step a b) (word lib op d x w) :
    Grow (ThorPlaceComposition.compound a word lib op d x w)
         (ThorPlaceComposition.compound b word lib op d x w) := by
  unfold ThorPlaceComposition.compound
  rcases addresses h [d] w with eq | ⟨u,stop⟩
  · rw [eq]
    split
    · exact chain (h _ _) (fun _ _ => same _)
    all_goals exact same _
  · rw [stop]
    exact .inr ⟨u,rfl⟩

end ThorInvokeOrder
