import ThorParsedLink

/- A public root is selected by directory and declaration name. No
   procedure table, argument pack, callback oracle or result witness
   crosses this boundary. Call and loop depths are independent. -/
namespace ThorParsedInvocation
open ThorParsedLink (link Session session activate)
open ThorParsedGraph (Entry)
open ThorParsedTypes (key)
open ThorParsedRegion (start assemble)
open ThorInvokePlan (Call)
open ThorHelperProgram (Op emit source target supported)
open ThorInvokeProgram (Program compile prepare)
open ThorInvokeHistory (observe run Stable Completes Diverges)
open ThorParsedHost (cold)
set_option maxRecDepth 13000
set_option maxHeartbeats 3300000

def entry (s : Session) (root name : String) : Option Call := do
  let [b] := s.world.bodies.filter fun b =>
    b.owner.name == name && s.world.catalog.hs[b.start.1]?.any (·.source.dir == root)
    | none
  let e ← s.entries.find? (fun e => e.1.proc == b.start && e.1.env.isEmpty)
  let a ← start s.abi s.world s.entries s.project e
  guard (a.header.profile.args.isEmpty)
  return ⟨ThorParsedChecks.location a.ctx.file a.ctx.unit e.2.2.origin.site.2,
    .direct (key s.entries e.1),a.header.profile,[],[],[]⟩

def load (native : Bool) (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags)
    (fuel limit : Nat) (o : ThorParsedJobs.Settings) (h : ThorParsedHost.History) (name : String) :
    Option (Program Op × Call) := do
  let s ← session native img root flags fuel limit o h
  let ds ← link s
  let c ← entry s root name
  return (ds,c)

theorem replay (img root flags fuel limit o h name) :
    load true img root flags fuel limit o h name =
      load false img root flags fuel limit o cold name := by
  simp only [load,ThorParsedLink.replay]

theorem linked {img root flags fuel limit o h name ds c}
    (ok : load true img root flags fuel limit o h name = some (ds,c)) :
    ∃ s, session true img root flags fuel limit o h = some s ∧
      s.abi.cfg = o.settings ∧ (s.entries.map Prod.fst).Nodup ∧
      entry s root name = some c ∧
      ds.map Prod.fst = s.entries.map (key s.entries ∘ Prod.fst) ∧
      ∀ e ∈ s.entries, ∃ x d, activate s e = some x ∧ assemble x = some d ∧
        (key s.entries e.1,d) ∈ ds ∧ d.header.profile = x.header.profile := by
  obtain ⟨s,m,p,l,q,t,r⟩ := by
    simp only [load,bind,Option.bind_eq_some_iff] at ok
    exact ok
  cases r
  have yes := ThorParsedLink.checked m
  exact ⟨s,m,yes.1,yes.2.1,t,ThorParsedLink.rows l⟩

def meaning (img root flags fuel limit o name rt lib w) :=
  (load false img root flags fuel limit o cold name).map fun (ds,c) =>
    observe (source rt lib) lib ds c [] w

def execute (img root flags fuel limit o h name rt lib w) :=
  (load true img root flags fuel limit o h name).map fun (ds,c) =>
    run (target rt lib) lib (compile emit ds) (prepare c) [] w

theorem agreement (img root flags fuel limit o h name rt lib w) :
    execute img root flags fuel limit o h name rt lib w =
      meaning img root flags fuel limit o name rt lib w := by
  simp only [execute,meaning,replay,ThorInvokeHistory.histories (supported rt lib)]

theorem allDepths {img root flags fuel limit o h name rt lib w t}
    (ok : execute img root flags fuel limit o h name rt lib w = some t) :
    meaning img root flags fuel limit o name rt lib w = some t ∧
    Stable t ∧ (Diverges t ↔ ¬ ∃ r, Completes t r) ∧
    ∀ x, ThorInvokeHistory.Settles t x → ∃ d, ∀ l n, t (d+l) (d+n) = x := by
  refine ⟨by rw [← agreement _ _ _ _ _ _ h]; exact ok,?_⟩
  obtain ⟨⟨ds,c⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  have p := ThorInvokeHistory.complete (supported rt lib) lib ds c [] w
  exact ⟨p.2.1,p.2.2.2.2,fun _ => ThorInvokeHistory.diagonal p.2.1⟩

end ThorParsedInvocation
