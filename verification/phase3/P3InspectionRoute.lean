import P3Inspection
import P3Root

namespace Production.Inspection
open PartC Scaffold
set_option autoImplicit false

-- Discovery reads a physical overlay as the effective file. Registering
-- the disk entry must not make the overlaid body reappear a second time.
theorem effective {d a x s} (loaded : execute (Load.loader d) a x = .done s)
    (valid : ThorFrontDiscovery.valid s.image = true) {e} (disk : e ∈ s.image.disk) :
    e ∈ ThorFrontDiscovery.files s.image := by
  by_cases shadow : e.key ∈ s.image.overlay.map ThorFrontDiscovery.Entry.key
  · obtain ⟨other,seen,same⟩ := List.mem_map.mp shadow
    have membership := (ThorFrontDiscovery.replacement seen).1
    have yes := (Load.allFiles loaded valid).2 other membership
    have actual := (Load.collected loaded).2.2.2.2.2 e disk
    rcases e with ⟨dir,name,raw⟩
    rcases other with ⟨d',n',bytes⟩
    simp only [ThorFrontDiscovery.Entry.key,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    have eq : bytes = raw := by
      cases Option.some.inj (yes.symm.trans actual)
      rfl
    subst bytes
    exact membership
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨disk,by simpa using shadow⟩)

def remaining (s : Interface) (a : Attempt) (x : Input) (r : Route) :=
  let files := s.originals a.platform x ++ r.selected.sdk
  Inventory.InReading (s.originals a.platform x) r.checked ∧
  (∀ site ∈ r.checked.active, inside files site) ∧
  (∀ b ∈ r.checked.bindings, Extent.atSource files b) ∧
  (∀ edge ∈ r.checked.graph, Extent.atSource files edge.1 ∧
    ∀ b ∈ edge.2, Extent.atSource files b)

theorem selection {p : Parts} {m : Binder} (fixed : p.resolve = resolve m)
    (unique : OnRoute p fun _ _ r => ThorFrontDiscovery.valid r.selected.image = true) :
    OnRoute p (Extent.registeredSites p.contract) ↔ OnRoute p (remaining p.contract) := by
  constructor
  · intro all a x r allowed valid ran
    obtain ⟨_,read,_,_,rest⟩ := all a x r allowed valid ran
    exact ⟨read,rest⟩
  · intro all a x r allowed valid ran
    have loaded : execute (Load.loader p.driver) a x = .done r.selected := ran.1
    have checked : execute p.resolve a r.selected = .done r.checked := ran.2.1
    rw [fixed] at checked
    have got := packets checked
    obtain ⟨read,rest⟩ := all a x r allowed valid ran
    refine ⟨got,read,recorded checked,?_,rest⟩
    rintro ⟨e,t⟩ mem
    exact ⟨effective loaded (unique a x r allowed valid ran) (Inventory.needed got mem).1,
      (Inventory.fromSource loaded got mem).2.1⟩

end Production.Inspection
