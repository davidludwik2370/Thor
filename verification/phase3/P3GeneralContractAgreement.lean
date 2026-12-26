import P3GeneralContractProofs

namespace Production.Standard.General.Reference.Surface.Ownership
open PartC Resolved.Core
set_option autoImplicit false

-- A retained instance on the flat route uses the source
-- promise, the projected code for that instance, and the checked table
-- for this very package. No assumption about its callers is needed.
theorem checkedInstance {host input ds root raw hs d h annotation}
    (ok : elaborate host input = some (ds,root))
    (rows : table host input = some raw)
    (chosen : callingConvention host.host raw = some hs)
    (flat : Batch.selected hs = false)
    (member : d ∈ ds.flatten)
    (source : hs.find? (fun row => row.2.head.key.1 == d.head.key.1) = some h)
    (promised : h.2.contract = some annotation) :
    let names := ds.flatten.zipIdx.map fun (f,i) => (f.head.key,toString i)
    ∃ env key spec summary, link hs ds = some env ∧
      names.lookup d.head.key = some key ∧ (key,spec) ∈ env ∧
      spec.contract = some (permissions spec.func.head summary) ∧ spec.attributeAt = annotation.site ∧
      shape h.2 d = some spec.func.head ∧
      Contracts.resolve (Contracts.interface spec.func.head ((flag d).map Prod.fst))
        annotation.terms = some summary ∧
      effects ⟨names,(flag d).map Prod.snd,d.head.key,[]⟩ spec.func.head.extent d.body =
        some spec.func.code ∧ Contracts.verify env spec = .ok () := by
  obtain ⟨_,_,read,conv,_,_,_,check⟩ := admitted ok
  rw [rows] at read
  cases read
  rw [chosen] at conv
  cases conv
  have need : required hs = true :=
    List.any_eq_true.mpr ⟨h,List.mem_of_find?_eq_some source,by simp [promised]⟩
  have verified := check need
  simp only [flat,Bool.false_eq_true,↓reduceIte] at verified
  obtain ⟨env,linked,all⟩ := verified
  obtain ⟨key,_,spec,out,target,same,replay,mem,_,kept⟩ := retained linked member
  rw [source] at same
  cases same
  obtain ⟨summary,active,site,layout,clauses,code⟩ := explicitBody promised replay
  have exactBody := kept (by simp [active])
  subst out
  exact ⟨env,key,spec,summary,linked,target,mem,active,site,layout,clauses,code,
    all (key,spec) mem⟩

end Production.Standard.General.Reference.Surface.Ownership
