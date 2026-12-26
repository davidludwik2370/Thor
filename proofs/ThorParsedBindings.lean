import ThorParsedResolve

/- Promotion changes the lookup spelling. It cannot manufacture a
   declaration or move a slot across file or frame boundaries. -/
namespace ThorParsedBindings
open ThorParsedIndex ThorParsedProgram ThorOccurrenceProject
open ThorFrontResolve (Binding bindings declarations promotedFields binderName rows)
open ThorFrontProject (index fetch)
open ThorFrontCatalog (Catalog)
open ThorSemanticScope (Files)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def SameOwner (x y : Binding) :=
  x.frame = y.frame ∧ x.decl = y.decl ∧ x.nameId = y.nameId

theorem promoted {w links ds b x} (member : x ∈ promotedFields w links ds b) :
    SameOwner b x ∧ ∃ i slot, slot ∈ ThorFrontResolve.ids links i ∧
      ThorFrontFrames.tag w i = "Field" ∧ binderName w links slot = some x.text := by
  simp only [promotedFields,Id.run] at member
  repeat' first | split at member | contradiction
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp member
  split at m
  · contradiction
  rename_i other
  obtain ⟨slot,inside,hit⟩ := List.mem_filterMap.mp m
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨name,spelling,_,rfl⟩ := hit
  simp at other
  exact ⟨⟨rfl,rfl,rfl⟩,i,slot,inside,other.2,spelling⟩

theorem owner {w a links aliases x} (member : x ∈ bindings w a links aliases) :
    ∃ d ∈ declarations w a links, SameOwner d x ∧
      (d = x ∨ (d.decl ∈ aliases ∧ x ∈ promotedFields w links (declarations w a links) d)) := by
  have direct (h : x ∈ declarations w a links) : ∃ d ∈ declarations w a links, SameOwner d x ∧
      (d = x ∨ (d.decl ∈ aliases ∧ x ∈ promotedFields w links (declarations w a links) d)) :=
    ⟨x,h,⟨rfl,rfl,rfl⟩,.inl rfl⟩
  unfold bindings at member
  dsimp only at member
  split at member
  · exact direct member
  rcases List.mem_append.mp member with m|m
  · exact direct m
  obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp m
  split at h
  · exact ⟨d,hd,(promoted h).1,.inr ⟨by simpa using ‹aliases.contains d.decl = true›,h⟩⟩
  · contradiction

theorem slots {w a links d} (member : d ∈ declarations w a links) :
    ∃ decl name, w[d.decl]? = some decl ∧ w[d.nameId]? = some name ∧
      binderName w links d.nameId = some d.text ∧ d.text ≠ "_" ∧ d.text ≠ "" := by
  obtain ⟨i,within,inside⟩ := List.mem_flatMap.mp member
  have hi := List.mem_range.mp within
  split at inside
  · contradiction
  obtain ⟨j,_,h⟩ := List.mem_filterMap.mp inside
  simp [guard,Option.bind_eq_some_iff] at h
  obtain ⟨s,name,⟨nonempty,notBlank⟩,rfl⟩ := h
  obtain ⟨r,atName,_⟩ := Option.bind_eq_some_iff.mp name
  exact ⟨_,r,List.getElem?_eq_getElem hi,atName,name,notBlank,nonempty⟩

theorem registered {c : Catalog} {fs : Files} {t}
    (run : files c = some fs) (valid : ThorFrontOrigin.Registered (ThorSemanticScope.project fs) t) :
    ∃ h a n v x, c.hs[t.1]? = some h ∧ (project c)[t.1]? = some (t.1,h.source,.parsed a) ∧
      (decode (atSite a t.2.1)).info = some n ∧ n.site = (t.1,t.2.1) ∧
      (decode (atSite a t.2.2)).info = some v ∧ v.site = (t.1,t.2.2) ∧
      binderName (rows a.packet.1.input) (ThorFrontResolve.links a.packet.1.input) t.2.2 = some x ∧
      x ≠ "_" ∧ x ≠ "" := by
  obtain ⟨idx,entry,b,member,hb,hs⟩ := valid
  obtain ⟨h,a,pos,seen,rfl⟩ := origin run entry
  obtain ⟨d,inD,⟨_,hd,hn⟩,_⟩ := owner (List.mem_filter.mp member).1
  obtain ⟨decl,name,i,j,k,nb,ne⟩ := slots inD
  rw [hd,hb] at i
  rw [hn,hs] at j k
  obtain ⟨n,m,r,_⟩ := shape pos seen i
  obtain ⟨v,o,s,_⟩ := shape pos seen j
  exact ⟨h,a,n,v,d.text,pos,seen,m,r,o,s,k,nb,ne⟩

end ThorParsedBindings
