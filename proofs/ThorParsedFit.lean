import ThorParsedTargets

/- Close the name and type projection for a derived graph. The abstract
   declaration of an overload group, its selected implementation, and the
   fully specialized body are three distinct identities. -/
namespace ThorParsedFit
open ThorParsedTargets (derive edges target)
open ThorParsedTypes (key)
open ThorFrontApply (next)
open ThorFrontInfer (substitute)
open ThorFrontCatalog (request)
open ThorFrontFiles (lookup)
open ThorFrontDispatch (members)
open ThorParsedOverloads (Applies Best)
set_option maxRecDepth 9000
set_option maxHeartbeats 2700000

theorem call {img root flags fuel limit w fs es e u}
    (ok : derive img root flags fuel limit = some (w,fs,es))
    (mem : e ∈ es) (hit : u ∈ e.2.1.uses) :
    u.call.pos.1 = e.1.proc.1 ∧ target w.catalog fs u.call.pos = some u.target ∧
    ∃ caller ∈ w.bodies, caller.start = e.1.proc ∧
      let q := request w.catalog caller.owner u.call.qualifier u.call.name
      ∃ group child,
        lookup w.catalog.flags q w.defs = some group ∧ group.site = u.target ∧
        (group.localOnly = true → q.qualified = false ∧ group.site.1 = q.file) ∧
        (∀ alt, Best (members w.catalog.flags w.defs group) u.call.args alt ↔ alt = u.winner) ∧
        Applies u.winner.signature u.call.args u.winner ∧ u.winner.args.Perm u.call.args ∧
        substitute u.winner.subst u.winner.signature.result = some u.winner.result ∧
        child ∈ es ∧ child.1 = next e.1 u ∧
        child.2.2.origin.site.1 = u.winner.signature.atProc.1 ∧
        child.2.2.origin.row.span.1 = u.winner.signature.atProc.2 ∧
        child.2.2.origin.state = .enabled ∧
        ∀ k ∈ es.map Prod.fst, key es k = key es child.1 ↔ k = next e.1 u := by
  obtain ⟨built,all⟩ := ThorParsedTargets.derived.mp ok
  have edge : (u.call.pos,u.target) ∈ edges e :=
    List.mem_append_left _ (List.mem_map.mpr ⟨u,hit,rfl⟩)
  obtain ⟨file,dest⟩ := all e mem _ edge
  obtain ⟨b,bm,bs,g,c,l,t,_,priv,unique,app,perm,ty,m,k,_,keys⟩ :=
    ThorParsedTypes.choice built mem hit
  obtain ⟨_,_,_,_,_,f,atByte,on,_⟩ := ThorParsedGraph.body built m
  rw [k] at f atByte
  exact ⟨file,dest,b,bm,bs,g,c,l,t,priv,unique,app,perm,ty,m,k,f,atByte,on,keys⟩

theorem indirect {img root flags fuel limit w fs es e v}
    (ok : derive img root flags fuel limit = some (w,fs,es))
    (mem : e ∈ es) (hit : v ∈ e.2.1.via) :
    v.observed.callSite.1 = e.1.proc.1 ∧
    target w.catalog fs v.observed.callSite = some v.symbol ∧
    ThorFrontCallable.invoke v.handler (ThorFrontApply.renderEnv e.1.env)
      v.observed.callSite v.symbol v.arguments = some v.observed := by
  obtain ⟨built,all⟩ := ThorParsedTargets.derived.mp ok
  have edge : (v.observed.callSite,v.symbol) ∈ edges e :=
    List.mem_append_right _ (List.mem_map.mpr ⟨v,hit,rfl⟩)
  obtain ⟨file,dest⟩ := all e mem _ edge
  exact ⟨file,dest,(ThorSemanticCalls.source (ThorParsedGraph.inputs built).1
    (ThorParsedTrace.trace built mem).1).2.2 v hit⟩

theorem replay {img root flags fuel limit r}
    (ok : ThorParsedTargets.report img root flags fuel limit = some r) :
    ∀ x y, ThorFrontUnified.accepts img root flags x y ↔ x = r ∧ y = r := by
  obtain ⟨⟨w,fs,es⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (ThorParsedTrace.consistent
    (Option.map_eq_some_iff.mpr ⟨(w,fs,es),(ThorParsedTargets.derived.mp hit).1,rfl⟩)).2

end ThorParsedFit
