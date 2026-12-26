import P3GeneralFoldEffects

namespace Production.Standard.General.Source.Sequence.Fold
open PartC
set_option autoImplicit false

-- The active declarations are determined by the call and return steps.
-- An unwind, an image frame and a saved result never change the owner
-- of the current expression. Failed steps have no successor.
def activeKeys (q : Control.State Value) (ks : List Callee) : List Callee :=
  match q.current, q.stack with
  | .call k _ _, _ => k :: ks
  | .finish _, .caller :: _ => ks.tail
  | _, _ => ks

-- Annotate the existing prefixes. Keep the real store, serial, frames
-- and continuations across an arbitrary number of nested calls.
inductive Active (project : Control.Project Value)
    (entry : Flow.Config project.machine) :
    Flow.Config project.machine → List Site → List Callee → Prop where
  | start : Active project entry entry [] []
  | next {q t ks site access after} :
      Active project entry q t ks →
      (fromEntry entry).step q site access after →
      (∀ a, access = some a → Vetting.legal q.1 a) →
      Active project entry after (t ++ site.toList) (activeKeys q.2 ks)

variable {project : Control.Project Value} {entry : Flow.Config project.machine} {q : (fromEntry entry).State}
  {t : List Site} {ks : List Callee}

theorem Active.prefix (annotated : Active project entry q t ks) :
    Vetting.Reach (fromEntry entry) q t := by
  induction annotated with
  | start => exact .start rfl
  | next _ step good earlier => exact .next earlier step good

theorem annotate (path : Vetting.Reach (fromEntry entry) q t) :
    ∃ keys, Active project entry q t keys := by
  induction path with
  | start h =>
    change _ = entry at h
    rw [h]
    exact ⟨[],.start⟩
  | next _ step good earlier =>
    obtain ⟨keys,active⟩ := earlier
    exact ⟨_,.next active step good⟩

theorem prefixes :
    (∃ keys, Active project entry q t keys) ↔ Vetting.Reach (fromEntry entry) q t :=
  ⟨fun ⟨_,a⟩ => a.prefix,annotate⟩

end Production.Standard.General.Source.Sequence.Fold
