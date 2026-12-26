import P3OutputAccount

namespace Production.Delivery.Child.Remap
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

def Trace (table : Table) (file : String) (edits : List Patch) (source : Site) : Prop :=
  (∃ lo hi, ((file,lo,hi),source) ∈ table) ∨
  ∃ p ∈ edits, p.file = file ∧ p.change.bytes ≠ [] ∧ p.origin = source

private theorem oldSite {table : Table} {key source : Site}
    (found : table.lookup key = some source) : (key,source) ∈ table := by
  induction table with
  | nil => contradiction
  | cons e es ih =>
    rcases e with ⟨k,s⟩
    by_cases h : key = k
    · subst k
      simp at found
      exact List.mem_cons.mpr (.inl (by rw [found]))
    · exact List.mem_cons.mpr (.inr (ih (by simpa [List.lookup,show (key == k) = false from beq_eq_false_iff_ne.mpr h] using found)))

private theorem fresh {bs : Bytes} {n : Nat} {ps : List Patch} {part : Piece} {source : Site}
    (member : part ∈ pieces bs n ps) (visible : part.raw ≠ []) (atSite : part.place = .insert source) :
    ∃ p ∈ ps, p.change.bytes ≠ [] ∧ p.origin = source := by
  induction ps generalizing n with
  | nil =>
    simp [pieces] at member
    subst part
    contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp member with h | later
    · subst part; contradiction
    rcases List.mem_cons.mp later with h | later
    · subst part
      exact ⟨p,List.mem_cons_self,visible,Place.insert.inj atSite⟩
    obtain ⟨e,hit,ok⟩ := ih later
    exact ⟨e,List.mem_cons_of_mem p hit,ok⟩

private theorem visit {table : Table} {file : String} {n : Nat} {xs : List Piece}
    {i : Nat} {source : Site} (hit : seek table file n xs i = some source) :
    ∃ part ∈ xs, ∃ j, atPiece table file part j n = some source := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [seek] at hit
    split at hit
    · exact ⟨x,List.mem_cons_self,i,hit⟩
    obtain ⟨part,member,loc⟩ := ih hit
    exact ⟨part,List.mem_cons_of_mem x member,loc⟩

theorem fileTrace {table name bs ps file lo hi source}
    (mem : ((file,lo,hi),source) ∈ fileMap table name bs ps) :
    Trace table file ps source := by
  simp only [fileMap] at mem
  split at mem
  · exact .inl ⟨_,_,(List.mem_filter.mp mem).1⟩
  obtain ⟨_,_,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,pair⟩ := List.mem_filterMap.mp entry
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp pair
  cases eq
  obtain ⟨part,member,j,located⟩ := visit hit
  obtain ⟨made,visible⟩ := List.mem_filter.mp member
  simp at visible
  unfold atPiece at located
  split at located
  · exact .inl ⟨_,_,oldSite located⟩
  · rename_i place whereAt
    cases Option.some.inj located
    obtain ⟨p,inside,ok⟩ := fresh made visible whereAt
    obtain ⟨included,fileEq⟩ := List.mem_filter.mp inside
    exact .inr ⟨p,included,eq_of_beq fileEq,ok⟩

theorem trace {b : Bundle} {ps : List Patch} {file lo hi source}
    (mem : ((file,lo,hi),source) ∈ rebuild b ps) :
    Trace b.origins file ps source := by
  obtain ⟨_,_,entry⟩ := List.mem_flatMap.mp mem
  exact fileTrace entry

theorem history {s a n c b cap next}
    (made : (respond s a n c b cap).reply = .edits next) :
    ∃ sites, fixFiles b (patches sites) = some next.files ∧
      ∀ file lo hi source, ((file,lo,hi),source) ∈ next.origins →
        Trace b.origins file (patches sites) source := by
  obtain ⟨sites,files,origins,_⟩ := Output.everyEdit made
  refine ⟨sites,files,?_⟩
  rw [origins]
  exact fun _ _ _ _ entry => trace entry

end Production.Delivery.Child.Remap
