import P3Migration

namespace Production.Standard.Packages.Companion
open Calls
set_option autoImplicit false

-- Recover the per-file policy from the actual source name. The
-- specialization path must preserve it even in an unmarked importer.
theorem policy {c e info} (loaded : page c e = some info)
    (native : e.name.endsWith ".odin") : info.odinBounds = true := by
  unfold page at loaded
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loaded
  simp [native]

theorem selected {c} {e : ThorFrontDiscovery.Entry} {types contracts d key r}
    (native : e.name.endsWith ".odin") (loaded : page c e = some (SourceDecl.file d))
    (bound : recipe types contracts d = some (key,r)) :
    r.catalogue.odinBounds = true :=
  (Migration.template bound).trans (policy loaded native)

theorem attributed {c e info} (loaded : page c e = some info)
    (thor : e.name.endsWith ".odin" = false) :
    ∃ original, readPage c e = some original ∧ info = original := by
  unfold page at loaded
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp loaded
  exact ⟨old,found,by simp [thor]⟩

theorem allRows {rows} (ok : supported rows) :
    rows ≠ [] ∧ ∀ row ∈ rows, ∃ s k, signature row = some (s,k) := by
  simp [supported] at ok
  refine ⟨ok.1,?_⟩
  intro row member
  obtain ⟨⟨s,k⟩,yes⟩ := Option.isSome_iff_exists.mp (ok.2 row member)
  exact ⟨s,k,yes⟩

-- In particular no definition with a Thor-only fn header is passed to
-- the shared body checker as if accepted by the native grammar.
theorem procedure {row pair} (ok : signature row = some pair) :
    ∃ x a b kw args rest, row = x::a::b::kw::args::rest ∧ kw.text = "proc" := by
  unfold signature at ok
  split at ok
  · rename_i x a b kw args rest
    refine ⟨x,a,b,kw,args,rest,rfl,?_⟩
    apply Classical.byContradiction
    intro h
    simp [guard,h,Option.bind_eq_some_iff] at ok
  · contradiction

end Production.Standard.Packages.Companion
