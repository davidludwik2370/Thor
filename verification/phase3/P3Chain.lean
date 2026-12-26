import P3Interface
import P3Frontend
import P3Delivery
import P3Order

namespace Production
open PartC
set_option autoImplicit false

-- Every link refers to the same intermediate result. In particular one
-- cannot obtain the declaration identity from one overload and the
-- runtime value from another. This relation is about execution only.
structure Route where
  selected : Snapshot
  checked : Typed
  translated : Lowered
  emitted : Bundle
  delivered : Target

def actual (c : Compiler) (a : Attempt) (x : Input) (r : Route) :=
  execute c.load a x = .done r.selected ∧
  execute c.inspect a r.selected = .done r.checked ∧
  execute c.lower a r.checked = .done r.translated ∧
  execute c.emit a r.translated = .done r.emitted ∧
  execute c.send a r.emitted = .done r.delivered

theorem singleResult {c a x r s} (first : actual c a x r) (second : actual c a x s) : r = s := by
  cases r
  cases s
  unfold actual at *
  grind

theorem lastResult {c a x r} (ran : actual c a x r) :
    c.fresh a x = .done r.delivered := by
  obtain ⟨started,checked,lowered,text,finish⟩ := ran
  simp [Compiler.fresh,pipeline,started,Answer.thenDo,checked,lowered,text,finish]

structure Meaningful (c : Compiler) (p : Platform) (x : Input) (r : Route) : Prop where
  selected : Preserves c.source c.snapshot p x r.selected
  typed : Preserves c.snapshot c.typed p r.selected r.checked
  lowered : Preserves c.typed c.lowered p r.checked r.translated
  emitted : Preserves c.lowered c.bundle p r.translated r.emitted
  delivered : Preserves c.bundle c.odin p r.emitted r.delivered

theorem Meaningful.final {c p x r} (h : Meaningful c p x r) :
    Preserves c.source c.odin p x r.delivered :=
  composeSemantics h.selected (composeSemantics h.typed
    (composeSemantics h.lowered (composeSemantics h.emitted h.delivered)))

theorem routeAvailable {c : Compiler} {i : Strategy c} (proof : Cases c i)
    {a x} (admitted : c.allowed a x) (ok : c.source.valid a.platform x) :
    ∃ r, actual c a x r ∧ Meaningful c a.platform x r := by
  have one := deriveLoader proof.load
  have two := deriveFrontend proof.inspect
  have three := deriveTranslator proof.lower
  have four := deriveEmitter proof.emit
  have five := deriveBackend proof.send
  obtain ⟨s,loaded⟩ := one.available a x admitted ok
  have sx := one.behavior a x s admitted ok loaded
  have inside : c.loaded a s := ⟨x,admitted,loaded⟩
  obtain ⟨t,checked⟩ := two.available a s inside sx.valid
  have ts := two.behavior a s t inside sx.valid checked
  have typed : c.checked a t := ⟨s,inside,checked⟩
  obtain ⟨l,lowered⟩ := three.available a t typed ts.valid
  have lt := three.behavior a t l typed ts.valid lowered
  have planned : c.planned a l := ⟨t,typed,lowered⟩
  obtain ⟨b,text⟩ := four.available a l planned lt.valid
  have bl := four.behavior a l b planned lt.valid text
  have written : c.written a b := ⟨l,planned,text⟩
  obtain ⟨y,done⟩ := five.available a b written bl.valid
  have yb := five.behavior a b y written bl.valid done
  exact ⟨⟨s,t,l,b,y⟩,⟨loaded,checked,lowered,text,done⟩,⟨sx,ts,lt,bl,yb⟩⟩

-- A cached request is compared to its actual isolated request. It
-- need not share private paths, work order, symbol spelling or logs.
theorem ordinaryRoute {c : Compiler} {i : Strategy c} (proof : Cases c i)
    {a x} (admitted : c.allowed a x) (ok : c.source.valid a.platform x) :
    ∃ b r y, b.platform = a.platform ∧ c.allowed b x ∧ b.past = [] ∧
      actual c b x r ∧ Meaningful c a.platform x r ∧ c.ordinary a x = .done y ∧
      Preserves c.odin c.odin a.platform r.delivered y ∧
      Preserves c.source c.odin a.platform x y := by
  have needed : demanded c.allowed c.source a x := ⟨admitted,.inl ok⟩
  let b := i.cache.freshAttempt a x
  obtain ⟨env,inside,empty,same⟩ := proof.cold a x needed
  obtain ⟨r,ran,valid⟩ := routeAvailable proof inside (by rw [env]; exact ok)
  rw [env] at valid
  have replay := renamedReplay c a x b _ needed env inside (freshResult proof) proof.final same
  rw [← adaptiveReplay,← proof.hot a x needed] at replay
  have isolated : c.fresh b x = .done r.delivered := lastResult ran
  rw [isolated] at replay
  cases run : c.ordinary a x with
  | done y =>
    rw [run] at replay
    exact ⟨b,r,y,env,inside,empty,ran,valid,rfl,replay,composeSemantics valid.final replay⟩
  | _ => rw [run] at replay; exact False.elim replay

end Production
