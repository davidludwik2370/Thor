import P3ResourceProofs
import P3Surface

namespace Production.Publication.Resources
open PartC Delivery
open ThorShipReads (World valid)
set_option autoImplicit false

def Unique (l : Lowered) (d : Plan) :=
  ((sources l.pieces ++ l.helpers ++ visible d).map Prod.fst).Nodup

def Ready (w : World) (l : Lowered) :=
  ∃ d, l.dependencies = encode d ∧ valid w (journal d) ∧ Unique l d

-- The generic file obligation reduces to checking a specific read set
-- and one output namespace, independent of the result of the emitter.
def Inputs (scope : Domain Lowered) (src : Language Lowered) :=
  ∀ a l, demanded scope src a l → Ready a.platform.resources l

theorem requirements {scope src} :
    Inputs scope src ↔ Files assets scope src := by
  constructor
  · intro h a l req
    obtain ⟨d,code,fresh,unique⟩ := h a l req
    exact ⟨_,materialized.mpr ⟨d,code,fresh,rfl⟩,unique⟩
  · intro h a l req
    obtain ⟨rs,read,unique⟩ := h a l req
    obtain ⟨d,code,fresh,rfl⟩ := materialized.mp read
    exact ⟨d,code,fresh,unique⟩

theorem published {a l b} :
    execute (emitter assets) a l = .done b ↔
      ∃ d, l.dependencies = encode d ∧ valid a.platform.resources (journal d) ∧
        Unique l d ∧ b = assembled l (visible d) := by
  constructor
  · intro ok
    obtain ⟨assembly,_,captured,_⟩ := emitted ok
    obtain ⟨d,code,fresh,rs,_⟩ := exactPlan.mp captured
    rw [rs] at assembly
    simp only [assemble] at assembly
    split at assembly
    · rename_i unique
      cases assembly
      exact ⟨d,code,fresh,unique,rfl⟩
    · contradiction
  · rintro ⟨d,code,fresh,unique,rfl⟩
    exact reached (Publication.run (materialized.mpr ⟨d,code,fresh,rfl⟩) unique)

theorem readyIff {a : Attempt} {l} :
    Ready a.platform.resources l ↔ ∃ b, execute (emitter assets) a l = .done b := by
  constructor
  · rintro ⟨d,code,fresh,unique⟩
    exact ⟨_,published.mpr ⟨d,code,fresh,unique,rfl⟩⟩
  · rintro ⟨b,h⟩
    obtain ⟨d,code,fresh,unique,_⟩ := published.mp h
    exact ⟨d,code,fresh,unique⟩

theorem changed {a : Attempt} {l : Lowered} {d q v}
    (code : l.dependencies = encode d) (dep : (q,v) ∈ journal d)
    (different : a.platform.resources q ≠ some v) :
    execute (emitter assets) a l = .failed "missing resource" := by
  rw [evaluates,← ThorShipReads.agreement]
  simp [assets,code,roundTrip,fetchExact,ThorShipReads.invalid dep different]

theorem collision {a : Attempt} {l : Lowered} {d}
    (code : l.dependencies = encode d) (fresh : valid a.platform.resources (journal d))
    (dup : ¬ Unique l d) :
    execute (emitter assets) a l = .failed "multiple producers for one output" := by
  rw [evaluates,materialized.mpr ⟨d,code,fresh,rfl⟩]
  change finish (assembled l (visible d)) = _
  exact ite_eq_right dup

theorem linkIff {dest bs d} :
    (dest,bs) ∈ visible d ↔ ∃ dir leaf, Dependency.link dest dir leaf bs ∈ d := by
  constructor
  · intro mem
    obtain ⟨edge,h,eq⟩ := List.mem_filterMap.mp mem
    cases edge with
    | listing => contradiction
    | link => cases eq; exact ⟨_,_,h⟩
  · rintro ⟨dir,leaf,h⟩
    exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem readBack {files : Tree} {dest bs}
    (unique : (files.map Prod.fst).Nodup) (mem : (dest,bs) ∈ files) :
    Surface.contents files (.file "" dest) = some (.data bs) := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem mem
  have hit : files.lookup dest = some bs := by
    apply List.lookup_eq_some_iff.mpr
    refine ⟨left,right,eq,?_⟩
    rw [eq,List.map_append,List.map_cons,List.nodup_append] at unique
    intro pair has
    exact bne_iff_ne.mpr (Ne.symm (unique.2.2 _ (List.mem_map_of_mem has) _ (List.mem_cons_self ..)))
  simp [Surface.contents,hit]

-- Both the unique-delivery lookup and the independent Odin reader see
-- exactly the observed backing bytes, including zero-length files.
theorem provided {a l b dest bs} (ok : execute (emitter assets) a l = .done b)
    (mem : (dest,bs) ∈ b.resources) :
    (∃ dir leaf, a.platform.resources (.file dir leaf) = some (.data bs) ∧
      (.binding dest,ThorShipReads.Value.resolved (Origins.key dir leaf)) ∈ l.dependencies) ∧
    lookupHelper dest (b.files ++ b.resources) = some bs ∧
    Surface.contents (b.files ++ b.resources) (.file "" dest) = some (.data bs) := by
  have unique := (noCollision (emitted ok).1).1
  have m := List.mem_append_right b.files mem
  refine ⟨?_,fileBody unique _ _ m,readBack unique m⟩
  obtain ⟨d,code,fresh,distinct,rfl⟩ := published.mp ok
  obtain ⟨dir,leaf,edge⟩ := linkIff.mp mem
  refine ⟨dir,leaf,ThorShipReads.observed.mp fresh _ _
    (List.mem_map.mpr ⟨_,edge,rfl⟩),?_⟩
  rw [code]
  clear code fresh distinct m mem ok unique
  induction d with
  | nil => contradiction
  | cons h rest ih =>
    rcases List.mem_cons.mp edge with eq|h'
    · subst h; exact List.mem_cons_self ..
    · cases h <;> simp [encode,ih h']

end Production.Publication.Resources
