import ThorFrontCache
import ThorFrontCompose

/- Lift memoization to the independently reconstructed multi-file graph.
   Use the full specialization key, never just name, span, or rendered type.
   The graph is already closed. Its cache has no outstanding import demands. -/
namespace ThorFrontReuse
open ThorFrontCatalog ThorFrontApply ThorFrontFiles ThorFrontDiscovery
open ThorFrontExpr ThorFrontBodies ThorFrontCompose
open ThorFrontCache (State Reply Valid ask batch)

def cold (w : World) (k : Key) : Reply (Option Trace) := ⟨analyze w k,[]⟩

-- Require every pass to match the same reconstructed graph, including
-- ordering, all lexical targets and the file manifest. No missing rounds.
def rounds (img : Image) (root : String) (flags : Flags)
    (first warm fresh again : Report) : Bool :=
  match check img root flags first with
  | none => false
  | some (_,ns) => [warm,fresh,again].all fun r =>
      decide (r.paths = first.paths) && compareRows ns r.rows

theorem passes {img root flags first warm fresh again}
    (accept : rounds img root flags first warm fresh again = true) :
    ∃ w ns, check img root flags first = some (w,ns) ∧
      ∀ r ∈ [first,warm,fresh,again], r.paths = first.paths ∧ compareRows ns r.rows = true := by
  unfold rounds at accept
  split at accept
  · contradiction
  · rename_i w ns eq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ := certificate eq
    refine ⟨w,ns,eq,?_⟩
    intro r mem
    rcases List.mem_cons.mp mem with h|h
    · subst r; exact ⟨rfl,rows⟩
    · have hr := List.all_eq_true.mp accept r h
      simpa using hr

theorem cached {img root flags first w ns r cache}
    (ok : check img root flags first = some (w,ns))
    (pass : compareRows ns r = true)
    (valid : Valid (cold w) cache) {k : Key} (reach : Reached w k) :
    ∃ t row, (ask (cold w) cache k).1 = some t ∧ analyze w k = some t ∧
      row ∈ r ∧ agrees k t row = true ∧
      (∀ ref, ref ∈ row.links ↔ ref ∈ t.refs) ∧
      ∀ u ∈ t.uses, Reached w (next k u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,keys,_⟩ := certificate ok
  obtain ⟨⟨k',t⟩,mem,eq⟩ := List.mem_map.mp ((keys k).mpr reach)
  change k' = k at eq
  subst k'
  have direct := (closed k t mem).1
  obtain ⟨row,found,h⟩ := (aligned pass).2.1 k t mem
  refine ⟨t,row,?_,direct,found,h,exactLinks h,?_⟩
  · rw [(ThorFrontCache.answer valid k).1]
    exact direct
  · exact fun u hu => .edge reach direct hu

theorem reported {img root flags first w ns r cache}
    (ok : check img root flags first = some (w,ns)) (pass : compareRows ns r = true)
    (valid : Valid (cold w) cache) {row} (mem : row ∈ r) :
    ∃ k t, Reached w k ∧ (ask (cold w) cache k).1 = some t ∧ agrees k t row = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,keys,_⟩ := certificate ok
  obtain ⟨k,t,inside,matchRow⟩ := (aligned pass).2.2 row mem
  refine ⟨k,t,(keys k).mp (List.mem_map.mpr ⟨(k,t),inside,rfl⟩),?_,matchRow⟩
  rw [(ThorFrontCache.answer valid k).1]
  exact (closed k t inside).1

-- No induction on the call graph is needed. Recursion and repeated
-- specializations can revisit an existing key any number of times.
theorem schedule {img root flags first w ns cache}
    (ok : check img root flags first = some (w,ns))
    (valid : Valid (cold w) cache) :
    (batch (cold w) cache (ns.map Prod.fst)).1 = ns.map (fun row => some row.2) ∧
      Valid (cold w) (batch (cold w) cache (ns.map Prod.fst)).2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,_,_⟩ := certificate ok
  have h := ThorFrontCache.replay valid (ns.map Prod.fst)
  refine ⟨?_,h.2⟩
  rw [h.1,List.map_map]
  apply List.map_congr_left
  intro pair mem
  exact (closed _ _ mem).1

end ThorFrontReuse
