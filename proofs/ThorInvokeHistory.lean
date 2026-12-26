import ThorInvokeControl

/- Source and emitted call histories. Independently vary the number of
   observable loop guards and the maximum number of active procedures.
   Neither index is a compiler limit or a program-visible failure. -/
namespace ThorInvokeHistory
open ThorInvokePlan ThorInvokeFrame ThorInvokeProgram ThorInvokeOrder
open ThorExpressions (Engine Out Link Has Pack)
open ThorCompositionPilot (World)
open ThorTyped (Config)
variable {I J : Type} {a : Config → Engine World I} {b : Config → Engine World J}
  {g : Config → I → J} {f f' : Calls}
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem operations (h : EngineStep f f') (cfg) :
    EngineStep (src a f cfg) (src a f' cfg) := by
  rintro ((i|c)|p) xs w
  · exact same _
  · exact h c xs w
  · exact same _

theorem finalized {x y : ThorRegionExit.Result} (h : Ext x y) (rs) :
    Ext (ThorRegionExit.finish rs x) (ThorRegionExit.finish rs y) := by
  rcases h with rfl | wait
  · exact equal _
  · right
    cases e : x.exit <;> simp_all [Waiting,ThorRegionExit.finish]

theorem deeperBody (h : EngineStep f f') (lib n extra d k p xs w) :
    Ext (body a lib f n d k p xs w) (body a lib f' (n+extra) d k p xs w) := by
  unfold body
  have e := ThorInvokeControl.regions (expressions (operations (a := a) h d.header.cfg)
    ThorRegionExit.signal) (environment lib d.header (layout (fresh w) d.header xs) p)
    (d.body (layout (fresh w) d.header xs)) n extra (start false k p d.header xs w)
  exact finalized e _

theorem delivered {x y} (h : Ext x y) (gen k p profile) :
    Grow (deliver gen k p profile x) (deliver gen k p profile y) := by
  rcases h with rfl | wait
  · exact same _
  · right
    refine ⟨x.world,?_⟩
    unfold deliver
    split <;> simp_all [Waiting,suspend]

theorem deeperCall (h : EngineStep f f') (lib ds n extra c xs w) :
    Grow (enterCall a lib ds n f c xs w) (enterCall a lib ds (n+extra) f' c xs w) := by
  unfold enterCall
  repeat' first | exact same _ | exact delivered (deeperBody h ..) _ _ _ _ | split

theorem deeper (a : Config → Engine World I) (lib ds l n more extra) :
    EngineStep (source a lib ds l n) (source a lib ds (l+more) (n+extra)) := by
  induction n with
  | zero => exact fun _ _ w => .inr ⟨w,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add]
    exact deeperCall ih lib ds l more

abbrev History := Nat → Nat → Out World
def Stable (t : History) := ∀ l n i j, Grow (t l n) (t (l+i) (n+j))
def Settles (t : History) (r : Out World) := (∀ w, r ≠ suspend w) ∧ ∃ l n, t l n = r
def Completes (t : History) (r : Out World) := Settles t r ∧ ∀ w, r ≠ .diverge w
def Infinite (t : History) := ∀ l n, ∃ w, t l n = suspend w
def Diverges (t : History) := Infinite t ∨ ∃ l n w, t l n = .diverge w

theorem unique {t} (h : Stable t) {x y} (p : Settles t x) (q : Settles t y) : x = y := by
  obtain ⟨sx,l,n,rfl⟩ := p
  obtain ⟨sy,i,j,rfl⟩ := q
  have a := (h l n i j).resolve_right (fun ⟨w,e⟩ => sx w e)
  have b := (h i j l n).resolve_right (fun ⟨w,e⟩ => sy w e)
  rw [a,b,Nat.add_comm i l,Nat.add_comm j n]

theorem diagonal {t} (h : Stable t) {x} (p : Settles t x) :
    ∃ d, ∀ l n, t (d+l) (d+n) = x := by
  obtain ⟨sx,i,j,rfl⟩ := p
  refine ⟨i+j,fun l n => ?_⟩
  have a := (h i j (j+l) (i+n)).resolve_right (fun ⟨w,e⟩ => sx w e)
  rw [← Nat.add_assoc,← Nat.add_assoc,Nat.add_comm j i] at a
  exact a.symm

theorem outcome {t} (h : Stable t) : Diverges t ↔ ¬ ∃ x, Completes t x := by
  constructor
  · rintro (forever | ⟨l,n,w,spin⟩) ⟨x,⟨ok,i,j,done⟩,term⟩
    · obtain ⟨u,eq⟩ := forever i j
      exact ok u (done.symm.trans eq)
    · exact term w (unique h ⟨ok,i,j,done⟩ ⟨fun _ => by simp [suspend],l,n,spin⟩)
  · intro no
    by_cases runs : Infinite t
    · exact .inl runs
    · unfold Infinite at runs
      simp only [Classical.not_forall,not_exists] at runs
      obtain ⟨i,j,settled⟩ := runs
      right
      by_cases spin : ∃ w, t i j = .diverge w
      · exact ⟨i,j,spin⟩
      · exact False.elim (no ⟨_,⟨settled,i,j,rfl⟩,fun w e => spin ⟨w,e⟩⟩)

def observe (a : Config → Engine World I) (lib : ThorValues.MathPow) (ds : Program I)
    (c : Call) (xs : Pack) (w : World) : History :=
  fun l n => (source a lib ds l n).run c xs w

def run (b : Config → Engine World J) (lib : ThorValues.MathPow) (ds : Image J)
    (c : Invoke) (xs : Pack) (w : World) : History :=
  fun l n => (target b lib ds l n).run c xs w

theorem histories (ops : Support a b g) (lib ds c xs w) :
    run b lib (compile g ds) (prepare c) xs w = observe a lib ds c xs w :=
  funext fun l => funext fun n => (recursion ops lib ds l n).agrees c xs w

theorem complete (ops : Support a b g) (lib ds c xs w) :
    let s := observe a lib ds c xs w
    let t := run b lib (compile g ds) (prepare c) xs w
    t = s ∧ Stable t ∧ (∀ r, Completes t r ↔ Completes s r) ∧
    (Diverges t ↔ Diverges s) ∧ (Diverges t ↔ ¬ ∃ r, Completes t r) := by
  dsimp only
  rw [histories ops]
  have h : Stable (observe a lib ds c xs w) := fun l n i j => deeper a lib ds l n i j c xs w
  exact ⟨rfl,h,fun _ => Iff.rfl,Iff.rfl,outcome h⟩

end ThorInvokeHistory
