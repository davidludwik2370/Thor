import P3ResourceSend
import P3Root

namespace Production.Publication.Mirror
open PartC Resources Scaffold
set_option autoImplicit false

-- Inspect the exact upstream draft, not a second proof-chosen copy.
-- The two directions of membership distinguish omissions from additions.
def Account (m : Planner) (a : Attempt) (r : Route) :=
  ∃ draft layout ds, execute m a r.checked = .done draft ∧
    choose draft.sources draft.destinations = some layout ∧
    project layout draft.inventory = some ds ∧
    r.translated.dependencies = encode ds ∧
    ThorShipReads.valid a.platform.resources (journal ds) ∧
    r.emitted.resources = visible ds ∧
    (∀ k bytes, (k,bytes) ∈ r.emitted.resources ↔
      ∃ dir name, Dependency.link k dir name bytes ∈ ds) ∧
    ∀ k dir name bytes, Dependency.link k dir name bytes ∈ ds →
      a.platform.resources (.file dir name) = some (.data bytes) ∧
      Reads k bytes r.delivered.files ∧ Log k bytes r.delivered.launches

theorem account {p : Parts} {m a x r} (projection : p.translate = compile m)
    (fixed : p.assets = assets) (route : actual (implementation p) a x r) :
    Account m a r := by
  obtain ⟨_,_,step,printed,sent⟩ := route
  change execute p.translate a r.checked = .done r.translated at step
  change execute (emitter p.assets) a r.translated = .done r.emitted at printed
  change execute (Delivery.sender p.backend) a r.emitted = .done r.delivered at sent
  rw [projection] at step
  rw [fixed] at printed
  obtain ⟨draft,layout,ds,edits,planned,roots,view,_,result,valid,_,bundle⟩ :=
    delivered step printed
  have files : r.emitted.resources = visible ds := by rw [bundle]; rfl
  refine ⟨_,_,_,planned,roots,view,by rw [result]; rfl,valid,files,?_,?_⟩
  · intro k bs
    rw [files]
    exact linkIff
  · intro k dir leaf bs member
    have edge : (k,bs) ∈ r.emitted.resources := by
      rw [files]
      exact linkIff.mpr ⟨dir,leaf,member⟩
    exact ⟨ThorShipReads.observed.mp valid _ _ (List.mem_map.mpr ⟨_,member,rfl⟩),
      (onDisk printed sent edge).2⟩

-- The link observations are for the isolated route. Agreement with an
-- ordinary result is semantic, without claiming equal cache layout.
theorem ordinary {p : Parts} {m a x} (projection : p.translate = compile m)
    (fixed : p.assets = assets) (facts : Cases (implementation p) (inductionPlan p))
    (admitted : (implementation p).allowed a x)
    (valid : (implementation p).source.valid a.platform x) :
    ∃ b r y, b.platform = a.platform ∧ b.past = [] ∧
      actual (implementation p) b x r ∧ Account m b r ∧
      (implementation p).ordinary a x = .done y ∧
      Preserves (implementation p).odin (implementation p).odin a.platform r.delivered y ∧
      Preserves (implementation p).source (implementation p).odin a.platform x y := by
  obtain ⟨b,r,y,env,_,empty,route,_,ran,linked,same⟩ := ordinaryRoute facts admitted valid
  exact ⟨b,r,y,env,empty,route,account projection fixed route,ran,linked,same⟩

end Production.Publication.Mirror
