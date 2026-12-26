import ThorParsedOverloads
import ThorSemanticBoundary

/- B3. Rebuild the graph from the ordered inputs. A specialization key
   resolves to exactly one parsed body. Inactive rows, unknown conditions
   and duplicate offsets cannot be selected as that body. -/
namespace ThorParsedGraph
open ThorParsedIndex (files)
open ThorOccurrenceProject (File project)
open ThorParsedBodies (Procedure program)
open ThorFrontApply (Key)
open ThorFrontExpr (Trace)
open ThorFrontCatalog (World Catalog)
open ThorFrontDiscovery (Image)
open ThorFrontFiles (Flags)
open ThorFrontBodies (Nodes Reached)
open ThorSemanticScope (Files)
open ThorSemanticCalls (infer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Entry := Key × Trace × Procedure

def candidate (k : Key) (r : ThorParsedBodies.Record) : Bool :=
  r.2.2.any fun d => r.1.1 == k.proc.1 && d.origin.row.kind == "Procedure" &&
    d.origin.row.span.1 == k.proc.2

def bind (c : Catalog) (p : Key × Trace) : Option Entry := do
  let (_,_,.parsed a) ← (project c)[p.1.proc.1]? | none
  let [(_, .enabled,some body)] := (program a).filter (candidate p.1) | none
  guard body.implementation.isSome
  return (p.1,p.2,body)

def read (img : Image) (root : String) (flags : Flags) (fuel limit : Nat) :
    Option ThorSemanticCalls.Result := do
  let (w,ns) ← ThorFrontClosure.compute img root flags fuel
  let fs ← files w.catalog
  guard (ThorFrontCanonical.coherent w ns (ThorSemanticScope.project fs))
  guard (ns.all fun node => (ThorFrontFlow.summary limit node.2.flow).isSome)
  return (w,ns,fs)

theorem identifies (img root flags fuel limit) :
    read img root flags fuel limit = infer img root flags fuel limit := by
  simp only [read,ThorParsedIndex.projects,infer,ThorSemanticCalls.finish]

def construct (img : Image) (root : String) (flags : Flags) (fuel limit : Nat) : Option (World × Files × List Entry) := do
  let (w,ns,fs) ← read img root flags fuel limit
  let es ← ns.mapM (bind w.catalog)
  return (w,fs,es)

theorem binding {c p e} (hit : bind c p = some e) :
    (e.1,e.2.1) = p ∧ ∃ h a site, c.hs[e.1.proc.1]? = some h ∧
      (project c)[e.1.proc.1]? = some (e.1.proc.1,h.source,.parsed a) ∧
      (program a).filter (candidate e.1) = [(site,.enabled,some e.2.2)] ∧
      (site,.enabled,some e.2.2) ∈ program a ∧
      e.2.2.origin.row.span.1 = e.1.proc.2 ∧ e.2.2.implementation.isSome := by
  simp only [bind,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨f,x,res⟩,pos,q⟩ := hit
  rw [ThorOccurrenceProject.byFile] at pos
  obtain ⟨h,slot,eq⟩ := Option.map_eq_some_iff.mp pos
  cases eq
  split at q <;> try contradiction
  rename_i a good
  split at q <;> try contradiction
  rename_i site d single
  simp [guard,Option.bind_eq_some_iff] at q
  obtain ⟨body,rfl⟩ := q
  have valid : (site,.enabled,some d) ∈ (program a).filter (candidate p.1) := by simp [single]
  obtain ⟨mem,applies⟩ := List.mem_filter.mp valid
  simp [candidate] at applies
  refine ⟨rfl,h,a,site,slot,by simp [ThorOccurrenceProject.byFile,slot, (Prod.mk.inj (Prod.mk.inj good).2).2],single,mem,applies.2,?_⟩
  change d.implementation.isSome = true
  cases e : d.implementation with
  | none => exact (body e).elim
  | some _ => rfl

theorem order {c} {ns : Nodes} {es : List Entry} (ok : ns.mapM (bind c) = some es) :
    es.map (fun e => (e.1,e.2.1)) = ns := by
  induction ns generalizing es with
  | nil => simp at ok; subst es; rfl
  | cons n ns ih =>
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨e,hit,tail,r,q⟩ := ok
    cases q
    simp only [List.map_cons,(binding hit).1,ih r]

def nodes (es : List Entry) : Nodes := es.map fun e => (e.1,e.2.1)

theorem inputs {img root flags fuel limit w fs es}
    (ok : construct img root flags fuel limit = some (w,fs,es)) :
    infer img root flags fuel limit = some (w,nodes es,fs) ∧
      files w.catalog = some fs ∧ (nodes es).mapM (bind w.catalog) = some es := by
  simp [construct,identifies,Option.bind_eq_some_iff] at ok
  obtain ⟨w,ns,fs,done,es,mapped,rfl,rfl,rfl⟩ := ok
  have same : nodes es = ns := order mapped
  rw [same]
  exact ⟨done,(ThorParsedIndex.projects _).trans (ThorSemanticCalls.inputs done).2.1,mapped⟩

theorem exact {img root flags fuel limit w fs es}
    (ok : construct img root flags fuel limit = some (w,fs,es)) :
    (es.map Prod.fst).Nodup ∧ (∀ k, k ∈ es.map Prod.fst ↔ Reached w k) ∧
    ∀ e ∈ es, bind w.catalog (e.1,e.2.1) = some e := by
  obtain ⟨inferOk,_,mapped⟩ := inputs ok
  obtain ⟨keys,_,closed⟩ := ThorSemanticCalls.closure inferOk
  have same : (nodes es).map Prod.fst = es.map Prod.fst := by simp [nodes,Function.comp_def]
  rw [same] at keys closed
  refine ⟨keys,closed,fun e h => ?_⟩
  obtain ⟨p,_,hit⟩ := (ThorFrontPackage.image mapped e).mp h
  rw [(binding hit).1]; exact hit

theorem body {img root flags fuel limit w fs es e}
    (ok : construct img root flags fuel limit = some (w,fs,es)) (mem : e ∈ es) :
    ∃ h a tree, w.catalog.hs[e.1.proc.1]? = some h ∧
      (project w.catalog)[e.1.proc.1]? = some (e.1.proc.1,h.source,.parsed a) ∧
      e.2.2.origin.site.1 = e.1.proc.1 ∧ e.2.2.origin.row.span.1 = e.1.proc.2 ∧
      e.2.2.origin.state = .enabled ∧ e.2.2.implementation = some tree ∧
      ThorParsedProgram.decode (ThorParsedProgram.atSite a tree.id) = tree := by
  obtain ⟨_,h,a,site,pos,seen,_,found,offset,yes⟩ := binding ((exact ok).2.2 e mem)
  obtain ⟨eq,f,on,_⟩ := ThorParsedBodies.declaration pos seen found
  obtain ⟨t,got⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨h,a,t,pos,seen,by rw [← eq,f],offset,on,got,(ThorParsedProgram.procedure pos seen found).2 t got⟩

end ThorParsedGraph
