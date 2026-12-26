import ThorParsedTrace

/- Type decisions for each specialization, including default expressions
   and named result slots. Never identify a specialization by a rendered
   type string. Use the full environment in the derived reachable order. -/
namespace ThorParsedTypes
open ThorParsedGraph (Entry construct)
open ThorFrontApply (Key next)
open ThorFrontCatalog (request Output)
open ThorFrontFiles (lookup active)
open ThorFrontDispatch (members)
open ThorFrontInfer (substitute)
open ThorParsedOverloads (Best Applies)
open ThorFrontBodies (analyze)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def key (es : List Entry) (k : Key) : ThorTyped.Key :=
  ⟨k.proc.1,k.proc.2,(es.map Prod.fst).idxOf k⟩

theorem distinct {es : List Entry} {x y} (a : x ∈ es.map Prod.fst)
    (b : y ∈ es.map Prod.fst) : key es x = key es y ↔ x = y := by
  constructor
  · intro same
    have i := congrArg ThorTyped.Key.specialization same
    have l := (List.idxOf_lt_length_of_mem a)
    have r := (List.idxOf_lt_length_of_mem b)
    change (es.map Prod.fst).idxOf x = (es.map Prod.fst).idxOf y at i
    have q := congrArg (fun j => (es.map Prod.fst)[j]?) i
    simpa only [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,List.getElem_idxOf l,
      List.getElem_idxOf r,Option.some.injEq] using q
  · rintro rfl; rfl

theorem results {img root flags fuel limit w fs es e}
    (ok : construct img root flags fuel limit = some (w,fs,es)) (mem : e ∈ es) :
    ∃ b ∈ w.bodies, b.start = e.1.proc ∧ ∃ os tail,
      ThorFrontResults.instantiate e.1.env b.results = some os ∧
      e.2.1.facts = ThorFrontExpr.resultsAt "Returns" b.start.2 os ++ tail ∧
      b.results.length = os.length ∧
      ∀ (i : Nat) (o : Output), b.results[i]? = some o →
        ∃ y : Output, os[i]? = some y ∧ y.label = o.label ∧ substitute e.1.env o.ty = some y.ty := by
  obtain ⟨b,m,h,os,x,inst,rest,all⟩ :=
    ThorFrontBodies.checkedResults (ThorParsedTrace.trace ok mem).2
  exact ⟨b,m,h,os,x,inst,rest,(ThorFrontResults.slot inst).1,all⟩

theorem defaults {img root flags fuel limit w fs es e}
    (ok : construct img root flags fuel limit = some (w,fs,es)) (mem : e ∈ es) :
    ∃ b ∈ w.bodies, b.start = e.1.proc ∧ ∀ f ∈ b.fallbacks,
      ∃ fact ∈ e.2.1.facts, ∃ t v, substitute e.1.env f.ty = some t ∧
        ThorFrontConstant.eval e.1.env f.term = some v ∧ ThorFrontConstant.fits t v ∧
        fact = ⟨f.lo,f.hi,"Default","",ThorFrontConstant.display v⟩ := by
  obtain ⟨b,m,h,_,all⟩ := ThorFrontBodies.checkedDefaults (ThorParsedTrace.trace ok mem).2
  refine ⟨b,m,h,fun f field => ?_⟩
  obtain ⟨fact,hf,done⟩ := all f field
  exact ⟨fact,hf,ThorFrontBodies.evaluatedDefault done⟩

theorem choice {img root flags fuel limit w fs es e u}
    (ok : construct img root flags fuel limit = some (w,fs,es))
    (mem : e ∈ es) (call : u ∈ e.2.1.uses) :
    ∃ caller ∈ w.bodies, caller.start = e.1.proc ∧
      let q := request w.catalog caller.owner u.call.qualifier u.call.name
      ∃ target child, lookup w.catalog.flags q w.defs = some target ∧
        target.site = u.target ∧ active w.catalog.flags target.path ∧
        (target.localOnly = true → q.qualified = false ∧ target.site.1 = q.file) ∧
        (∀ alt, Best (members w.catalog.flags w.defs target) u.call.args alt ↔ alt = u.winner) ∧
        Applies u.winner.signature u.call.args u.winner ∧ u.winner.args.Perm u.call.args ∧
        substitute u.winner.subst u.winner.signature.result = some u.winner.result ∧
        child ∈ es ∧ child.1 = next e.1 u ∧ analyze w child.1 = some child.2.1 ∧
        ∀ k ∈ es.map Prod.fst, key es k = key es child.1 ↔ k = next e.1 u := by
  obtain ⟨⟨_,member,_⟩,b,hb,eq,dispatch,_⟩ := ThorSemanticCalls.calls
    (ThorParsedGraph.inputs ok).1 (ThorParsedTrace.trace ok mem).1 call
  obtain ⟨d,look,site,on,_,best,app,out,perm⟩ := ThorParsedOverloads.one dispatch
  obtain ⟨child,hc,pair⟩ := List.mem_map.mp member
  have k : child.1 = next e.1 u := (Prod.mk.inj pair).1
  refine ⟨b,hb,eq,d,child,look,site,on,(ThorFrontFiles.visible look).2.2.2,best,
    app,perm,out,hc,k,(ThorParsedTrace.trace ok hc).2,?_⟩
  intro j hj
  rw [distinct hj (List.mem_map_of_mem hc),k]

end ThorParsedTypes
