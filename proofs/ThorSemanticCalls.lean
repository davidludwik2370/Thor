import ThorSemanticScope
import ThorFrontOrigin
import ThorFrontTargets

/- Source -> selected declarations, reachable substitutions and lexical
   witnesses. No native observer, type table or candidate list is an input.
   Require all callback summaries, even off the path currently queried. -/
namespace ThorSemanticCalls
open ThorFrontFiles ThorFrontDiscovery ThorFrontCatalog ThorFrontApply
open ThorFrontBodies ThorFrontExpr ThorFrontCanonical ThorFrontCompose
open ThorSemanticScope (Files project)
open ThorFrontFlow (Store summary Runs covered)
open ThorFrontTargets (Frame Hop follows lookupFrame descend instantiate Path)

abbrev Result := World × Nodes × Files

def finish (c : ThorSemanticScope.Reader) (img : Image) (root : String)
    (flags : Flags) (fuel limit : Nat) : Option Result := do
  let (w,ns) ← ThorFrontClosure.compute img root flags fuel
  let fs ← ThorSemanticScope.load c w.catalog
  guard (coherent w ns (project fs))
  guard (ns.all fun node => (summary limit node.2.flow).isSome)
  return (w,ns,fs)

def infer := finish ThorSemanticScope.cold

theorem independent {r} (ok : ∀ name bs, r name bs = ThorSemanticScope.cold name bs) :
    finish r = infer := by rw [show r = _ from funext fun n => funext (ok n)]; rfl

theorem inputs {img root flags n limit w ns fs}
    (ok : infer img root flags n limit = some (w,ns,fs)) :
    ThorFrontClosure.compute img root flags n = some (w,ns) ∧
    ThorSemanticScope.load ThorSemanticScope.cold w.catalog = some fs ∧
    coherent w ns (project fs) = true ∧
    ∀ k t, (k,t) ∈ ns → ∃ s, summary limit t.flow = some s := by
  simp [infer,finish,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists] at ok
  obtain ⟨x,y,a,z,b,c,d,rfl,rfl,rfl⟩ := ok
  exact ⟨a,b,c,d⟩

theorem observer {img root flags n limit w ns fs}
    (ok : infer img root flags n limit = some (w,ns,fs)) :
    let r := canonical w ns (project fs)
    ThorFrontUnified.verify img root flags r r = some (w,ns,project fs) := by
  obtain ⟨a,b,c,_⟩ := inputs ok
  exact recreate a (ThorSemanticScope.indexed b) c

theorem unique {img root flags n limit w ns fs m limit' w' ns' fs'}
    (ok : infer img root flags n limit = some (w,ns,fs))
    (other : infer img root flags m limit' = some (w',ns',fs')) :
    w = w' ∧ ns = ns' ∧ fs = fs' := by
  obtain ⟨a,b,_⟩ := inputs ok
  obtain ⟨x,y,_⟩ := inputs other
  have same := ThorFrontClosure.stable a (max n m) (Nat.le_max_left _ _)
  have eq := ThorFrontClosure.stable x _ (Nat.le_max_right n _)
  cases Option.some.inj (same.symm.trans eq)
  exact ⟨rfl,rfl,Option.some.inj (b.symm.trans y)⟩

theorem closure {img root flags n limit w ns fs}
    (ok : infer img root flags n limit = some (w,ns,fs)) :
    (ns.map Prod.fst).Nodup ∧ Closed w ns ∧
    ∀ k, k ∈ ns.map Prod.fst ↔ Reached w k := by
  have run := (inputs ok).1
  simp [ThorFrontClosure.compute,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,_,_,_,_,_,walked⟩ := run
  exact exactKeys walked

theorem source {img root flags n limit w ns fs k t}
    (ok : infer img root flags n limit = some (w,ns,fs)) (node : (k,t) ∈ ns) :
    analyze w k = some t ∧
    (∀ ref ∈ t.refs, ThorFrontOrigin.Witness (project fs)
      (ThorFrontProject.replay w.catalog (project fs)) k.proc.1 ref) ∧
    ∀ i ∈ t.via, ThorFrontCallable.invoke i.handler (renderEnv k.env) i.observed.callSite
      i.symbol i.arguments = some i.observed := by
  obtain ⟨_,closed,keys⟩ := closure ok
  have reach := (keys k).mp (List.mem_map_of_mem node)
  have parsed := (closed _ _ node).1
  have checked := observer ok
  refine ⟨parsed,fun _ h => (ThorFrontOrigin.typedOrigin checked reach parsed h).1,?_⟩
  have chk := (ThorFrontUnified.components checked).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ := certificate chk
  obtain ⟨r,_,a⟩ := (aligned rows).2.1 k t node
  simp [agrees,validPlan] at a
  exact a.2.2

theorem calls {img root flags n limit w ns fs k t u}
    (ok : infer img root flags n limit = some (w,ns,fs)) (node : (k,t) ∈ ns)
    (hit : u ∈ t.uses) :
    (∃ z, (next k u,z) ∈ ns ∧ analyze w (next k u) = some z) ∧
    ∃ b ∈ w.bodies, b.start = k.proc ∧ dispatch w b.owner k u.call = some u ∧
      ∃ child ∈ w.bodies, child.start = u.winner.signature.atProc ∧
        admitted child (next k u).env ∧
        defaultsFor (constantEnv w k) b.owner child u.winner = some u.defaults ∧
        u.winner.args.Perm u.call.args ∧
        ThorFrontInfer.substitute u.winner.subst u.winner.signature.result = some u.winner.result := by
  have closed := (closure ok).2.1
  obtain ⟨parsed,steps⟩ := closed _ _ node
  obtain ⟨b,hb,start,_,_,_,_,all⟩ := checked parsed
  have picked := all u hit
  obtain ⟨_,_,child,_,_,_,_,mem,site,env,defs,_,perm,ty,_⟩ := winner picked
  obtain ⟨⟨_,z⟩,hz,eq⟩ := List.mem_map.mp (steps u hit)
  cases eq
  exact ⟨⟨z,hz,(closed _ _ hz).1⟩,b,hb,start,picked,child,mem,site,env,defs,perm,ty⟩

-- The earlier soundness result assumes a successful walk. Establish that
-- every concrete finite path in the graph can actually be walked.
theorem monotone {k tr h a s} (incl : s ⊆ a) (edge : follows k tr s h) : follows k tr a h := by
  simp [follows] at edge ⊢
  exact edge.imp (fun e => ⟨incl e.1,e.2⟩) (fun e => ⟨e.1,incl e.2⟩)

theorem found {α β : Type} [DecidableEq α] {k : α} {v : β} {xs : List (α × β)}
    (hit : xs.lookup k = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    by_cases h : k = a
    · subst a; simp [List.lookup] at hit; subst b; exact .head _
    · simp [List.lookup,beq_eq_false_iff_ne.mpr h] at hit
      exact .tail _ (ih hit)

theorem followsPath {w ns limit hops k tr s out a}
    (all : ∀ key t, (key,t) ∈ ns → ∃ u, summary limit t.flow = some u)
    (path : Path w ns hops ⟨k,tr,s⟩ out) (incl : s ⊆ a) :
    ∃ result, descend w ns limit hops ⟨k,tr,a⟩ = some result ∧
      out.key = result.key ∧ out.trace = result.trace ∧ out.store ⊆ result.store := by
  induction hops generalizing k tr s a with
  | nil => cases path; exact ⟨_,rfl,rfl,rfl,incl⟩
  | cons h tail ih =>
    cases path with
    | @step _ _ _ _ b t _ _ _ _ edge entry run exit rest =>
      have e := entry
      simp [lookupFrame,Option.bind_eq_some_iff] at e
      obtain ⟨_,mem⟩ := e
      obtain ⟨u,computed⟩ := all h.child t (found mem)
      obtain ⟨result,ok,same⟩ := ih rest
        (ThorFrontTargets.substitutePath incl (covered computed run exit) _ _)
      exact ⟨_,by simp [descend,monotone incl edge,guard,entry,computed,ok],same⟩

theorem reachable {img root flags n limit w ns fs rootKey b tr e x hops out}
    (ok : infer img root flags n limit = some (w,ns,fs))
    (entry : lookupFrame w ns rootKey = some (b,tr))
    (run : Runs tr.flow [] e x) (exit : e = .normal ∨ e = .done)
    (path : Path w ns hops ⟨rootKey,tr,x⟩ out) :
    ∃ result, ThorFrontTargets.resolve w ns limit rootKey hops = some result ∧
      out.key = result.key ∧ out.trace = result.trace ∧ out.store ⊆ result.store := by
  have all := (inputs ok).2.2.2
  have h := entry
  simp [lookupFrame,Option.bind_eq_some_iff] at h
  obtain ⟨u,computed⟩ := all rootKey tr (found h.2)
  obtain ⟨result,r,s⟩ := followsPath all path (covered computed run exit)
  exact ⟨result,by simp [ThorFrontTargets.resolve,entry,computed,r],s⟩

end ThorSemanticCalls
