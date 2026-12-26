import ThorParsedGraph

/- Each resolved use and its chosen declaration are both trees of
   the same project. Keep both ordinals even for equal byte offsets.
   The graph itself is computed before consulting the replay format. -/
namespace ThorParsedTrace
open ThorParsedGraph (construct nodes Entry)
open ThorParsedIndex (origin files)
open ThorParsedProgram (decode atSite)
open ThorOccurrenceProject (project)
open ThorFrontApply (next)
open ThorFrontInfer (substitute)
open ThorFrontProject (fetch address resolve)
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

def report (img root flags fuel limit) :=
  (construct img root flags fuel limit).map fun (w,fs,es) =>
    ThorFrontCanonical.canonical w (nodes es) (ThorSemanticScope.project fs)

theorem consistent {img root flags fuel limit r}
    (ok : report img root flags fuel limit = some r) :
    ThorFrontUnified.accepts img root flags r r ∧
    ∀ x y, ThorFrontUnified.accepts img root flags x y ↔ x = r ∧ y = r := by
  obtain ⟨⟨w,fs,es⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  have cert := ThorSemanticCalls.observer (ThorParsedGraph.inputs hit).1
  have accept : ThorFrontUnified.accepts img root flags _ _ := Option.isSome_iff_exists.mpr ⟨_,cert⟩
  refine ⟨accept,fun x y => ⟨fun a => ?_,?_⟩⟩
  · obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨actual,pair⟩ := ThorFrontCanonical.forward pass
    have eq := ThorFrontCanonical.deterministic actual (ThorFrontCanonical.forward cert).1
    exact ⟨eq,pair.symm.trans eq⟩
  · rintro ⟨rfl,rfl⟩; exact accept

theorem stable {img root flags fuel limit r n m s}
    (ok : report img root flags fuel limit = some r)
    (other : report img root flags n m = some s) : s = r :=
  (((consistent ok).2 s s).mp (consistent other).1).1

theorem trace {img root flags fuel limit w fs es e}
    (ok : construct img root flags fuel limit = some (w,fs,es)) (mem : e ∈ es) :
    (e.1,e.2.1) ∈ nodes es ∧ ThorFrontBodies.analyze w e.1 = some e.2.1 :=
  let m := List.mem_map.mpr ⟨e,mem,rfl⟩
  ⟨m,(ThorSemanticCalls.source (ThorParsedGraph.inputs ok).1 m).1⟩

theorem reference {img root flags fuel limit w fs es e ref}
    (ok : construct img root flags fuel limit = some (w,fs,es)) (mem : e ∈ es)
    (use : ref ∈ e.2.1.refs) :
    ∃ h a i n t hh aa decl slot,
      (project w.catalog)[e.1.proc.1]? = some (e.1.proc.1,h,.parsed a) ∧
      (decode (atSite a i)).info = some n ∧ n.row.kind = "Ident" ∧ n.row.span.1 = ref.1 ∧
      (n.state = .enabled → ThorParsedResolve.point w.catalog (e.1.proc.1,i) = some (.enabled,some t)) ∧
      resolve w.catalog (ThorSemanticScope.project fs) (e.1.proc.1,i) = some t ∧
      (project w.catalog)[t.1]? = some (t.1,hh,.parsed aa) ∧
      (decode (atSite aa t.2.1)).info = some decl ∧ decl.site = (t.1,t.2.1) ∧
      (decode (atSite aa t.2.2)).info = some slot ∧ slot.site = (t.1,t.2.2) ∧
      ref.2 = (t.1,slot.row.span.1) := by
  obtain ⟨run,loaded,_⟩ := ThorParsedGraph.inputs ok
  obtain ⟨idx,i,row,_,t,entry,atRow,kind,offset,_,seen,valid,addr⟩ :=
    (ThorSemanticCalls.source run (trace ok mem).1).2.1 ref use
  have answer := ThorFrontProject.traced (ThorSemanticCalls.found seen)
  obtain ⟨_,a,n,_,file,parsed,_,same,point⟩ := ThorParsedResolve.addressed loaded entry atRow
  obtain ⟨_,aa,d,v,_,_,file2,decl,first,slot,second,_⟩ := ThorParsedBindings.registered loaded valid
  refine ⟨_,a,i,n,t,_,aa,d,v,file,parsed,same.symm ▸ kind,by rw [same,offset],?_,
    answer,file2,decl,first,slot,second,?_⟩
  · intro on; simp [point,on,answer]
  · simp only [address,bind,Option.bind_eq_some_iff] at addr
    obtain ⟨atIdx,found,r,x,eq⟩ := addr
    obtain ⟨_,b,_,_,p,k,_,u,_⟩ := ThorParsedResolve.addressed loaded found x
    have aeq : aa = b := by have e := file2.symm.trans p; simp at e; exact e.2
    subst b
    cases Option.some.inj (slot.symm.trans k)
    rw [u]; exact (Option.some.inj eq).symm

end ThorParsedTrace
