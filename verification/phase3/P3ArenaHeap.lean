import P3ArenaDrain

/- The cleanup simulation uses the same heap transitions as runtime
   and vet. Invalid cleanup must lead to a feasible fault prefix.
   A legal drain revokes exactly the retired generations. -/
namespace Production.Standard.Arena
open PartC Blocks
set_option autoImplicit false

def after (h : Heap) (ws : List Window) : Heap :=
  {h with shared := (ws.map Window.base).foldl release h.shared}

def lifetime (h : Heap) (ws : List Window) (view : Ref) :=
  live h.shared view ∧ ∀ w ∈ ws, ¬sameAllocation w.base view

theorem changed (h ws view) : live (after h ws).shared view ↔ lifetime h ws view := by
  simp [after,forwardedOwner,lifetime]

def Halted (script : Script) (h : Heap) (s : State) :=
  ∃ q, Steps (Flow.motion (machine script)) (h,s) [] q ∧ Flow.Fault (machine script) q

theorem replay (script : Script) (h : Heap) {s ws final} (path : Emitted s ws final) :
    Steps (Flow.motion (machine script)) (h,s) [] (after h ws,final) ∨ Halted script h s := by
  let m := machine script
  induction path generalizing h with
  | @pop s t pop =>
    let e : Flow.Move m := ⟨none,none,none,h,t⟩
    have forward : Flow.motion m (h,s) (.advance none (h,t)) := by
      refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
      · change Flow.perform m h (step s) = _
        rw [pop]
        rfl
      · intro a eq; contradiction
    exact .inl (.cons forward (.nil _))
  | @restore s p t ws final restore _ ih =>
    let e : Flow.Move m := ⟨some p,none,none,h,t⟩
    have forward : Flow.motion m (h,s) (.advance none (h,t)) := by
      refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
      · change Flow.perform m h (step s) = _
        rw [restore]
        rfl
      · intro a eq; contradiction
    rcases ih h with good | ⟨q,route,fault⟩
    · exact .inl (.cons forward good)
    · exact .inr ⟨q,.cons forward route,fault⟩
  | @free s p w t ws final free _ ih =>
    let e : Flow.Move m := ⟨some p,some (.release w),none,retire h w.base,t⟩
    have edge : Flow.Tried m (h,s) e := by
      refine ⟨0,?_⟩
      change Flow.perform m h (step s) = _
      rw [free]
      rfl
    by_cases valid : Flow.Allowed (h,s) e
    · have forward : Flow.motion m (h,s) (.advance none (retire h w.base,t)) :=
        ⟨e,edge,valid,rfl,rfl⟩
      rcases ih (retire h w.base) with good | ⟨q,route,fault⟩
      · exact .inl (.cons forward good)
      · exact .inr ⟨q,.cons forward route,fault⟩
    · exact .inr ⟨_,.nil _,e,edge,valid⟩

theorem exactCleanup (script : Script) (h : Heap) (s : State) (tail)
    (done : s.returning = true ∨ tail = []) {rs} (ok : Linked 1 rs) :
    Halted script h (ready s [] rs tail) ∨
      ∃ heap, Steps (Flow.motion (machine script)) (h,ready s [] rs tail) [] (heap,left s [] []) ∧
        ∀ view, live heap.shared view ↔ lifetime h (owned rs) view := by
  rcases replay script h (onExit s tail done ok) with ran | bad
  · exact .inr ⟨_,ran,changed h (owned rs)⟩
  · exact .inl bad

end Production.Standard.Arena
