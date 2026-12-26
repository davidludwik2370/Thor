import OdinMode

namespace Production.Standard.Final.Binding.OdinReview
open Boundary Boundary.Contracts Boundary.Deployment Provision
set_option autoImplicit false

-- Equality only at an actual supported lookup. Collection order,
-- duplicates and manifest facts about absent tools need not coincide.
structure SameBackend (name : String) (a b : Backend) : Prop where
  image : a.image = b.image
  collections : ∀ root, root ∈ a.collections ↔ root ∈ b.collections
  profiles : ∀ (q : Scope.Profile), q.tool = name → (a.profiles q ↔ b.profiles q)
  resources : ∀ r, a.resources r ↔ b.resources r

private theorem fact {α : Type} {x : Option α} {b : α} (seen : x = some b) (f : α → Prop) :
    (∃ a, x = some a ∧ f a) ↔ f b := by simp [seen]

theorem sameInstallation (e f : Imports) (m n : Recipe) {w}
    (a : Laws (specifications (documented e) m) w) (b : Laws (specifications (documented f) n) w)
    (k name left) (seen : lookup (inventory e.host.manifest) k name = some left) :
    ∃ right, lookup (inventory f.host.manifest) k name = some right ∧ SameBackend name left right := by
  have eq : site (deploy e.host) = site (deploy f.host) := a.installation.symm.trans b.installation
  have image : (site (deploy e.host)).equipment.executable k name left.image := ⟨left,seen,rfl⟩
  rw [eq] at image
  obtain ⟨right,found,binary⟩ := image
  refine ⟨right,found,binary.symm,?_,?_,?_⟩
  · intro root
    have h := congrArg (fun s : External.Site => s.equipment.root k name root) eq
    exact (fact seen (fun val => root ∈ val.collections)).symm.trans
      ((Iff.of_eq h).trans (fact found (fun val => root ∈ val.collections)))
  · intro q tool
    have h := congrArg (fun s : External.Site => s.equipment.profile k q) eq
    rw [← tool] at seen found
    exact (fact seen (fun val => val.profiles q)).symm.trans
      ((Iff.of_eq h).trans (fact found (fun val => val.profiles q)))
  · intro r
    have h := congrArg (fun s : External.Site => s.provisioned k name r) eq
    exact (fact seen (fun val => val.resources r)).symm.trans
      ((Iff.of_eq h).trans (fact found (fun val => val.resources r)))

theorem inheritedAt {s t w} (a : Laws s w) (b : Laws t w) (p name exe)
    (uses : Contracts.selected s p name exe) :
    t.site.baseline = s.site.baseline ∧ Contracts.selected t p name exe ∧
      t.native (kit p) exe = s.native (kit p) exe := by
  have same : t.site = s.site := b.installation.symm.trans a.installation
  have sel : Contracts.selected t p name exe := by
    unfold Contracts.selected
    rw [same]
    exact uses
  exact ⟨congrArg External.Site.baseline same,sel,
    (b.inherited p name exe sel).symm.trans (a.inherited p name exe uses)⟩

end Production.Standard.Final.Binding.OdinReview
