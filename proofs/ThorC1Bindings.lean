import ThorC1Files
import ThorParsedTargets
import ThorParsedReview

/- Evidence is derived before comparison. In particular, the reporter
   cannot provide the package order, a traversal budget or query sites. -/
namespace ThorC1Bindings
open ThorFrontCatalog (World)
open ThorFrontProject (fetch sites resolve)
open ThorFrontUnified (Run verify reports)
open ThorFrontFiles (Location)
open ThorParsedGraph (Entry nodes)
open ThorSemanticScope (Files project)
open ThorC1Files (Column columns)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2200

abbrev Observation := Run × List (Option Column)

def report (w : World) (fs : Files) (es : List Entry) : Observation :=
  (ThorFrontCanonical.canonical w (nodes es) (project fs),columns w.catalog)

def derive (img root flags fuel limit) :=
  (ThorParsedTargets.derive img root flags fuel limit).map fun (w,fs,es) => report w fs es

-- Name resolution does not need a call graph. In particular, an
-- unsupported library call or a mandatory rejection later in the pipeline
-- must not prevent a source or name comparison.
abbrev Prefix := List (String × Bool) × ThorFrontUnified.Evidence × List (Option Column)
def projectReport (obs : Observation) : Prefix := (obs.1.first.paths,obs.1.data,obs.2)
def inspect (c : ThorFrontCatalog.Catalog) (fs : Files) : Prefix :=
  (ThorFrontGraph.filesOf c.hs,ThorFrontUnified.expected c (project fs),columns c)

def read (img root flags) := do
  let c ← ThorParsedReview.discover img root flags
  let fs ← ThorParsedIndex.files c
  return (c,fs)

def frontend (img root flags) :=
  (read img root flags).map fun (c,fs) => inspect c fs

-- Discover complete rows from the source headers, before looking at
-- reference or call evidence. File positions count inactive headers.
def Sources (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags) (c : ThorFrontCatalog.Catalog) (fs : Files) (obs : Prefix) : Prop :=
  (∃ dirs, ThorFrontGraph.packages img root = some dirs ∧
    (∀ dir, dir ∈ dirs ↔ ThorFrontWalk.Reached (ThorFrontDiscovery.graph img) root dir) ∧
    ThorFrontGraph.headers img dirs = some c.hs ∧
    ∀ h, h ∈ c.hs ↔ ∃ e ∈ ThorFrontDiscovery.files img,
      ThorFrontWalk.Reached (ThorFrontDiscovery.graph img) root e.dir ∧
      ThorFrontDiscovery.sourceName e.name = true ∧ ThorFrontDiscovery.inspect img e = some h) ∧
  c.flags = flags ∧
  obs.1 = ThorFrontGraph.filesOf c.hs ∧
  obs.2.2.length = c.hs.length ∧
  ∀ f h, c.hs[f]? = some h →
    ThorC1Files.Row img c fs f h obs.2.1.exports[f]? obs.2.2[f]?

def Queries (c : ThorFrontCatalog.Catalog) (fs : Files) (obs : Prefix) : Prop :=
  let p := project fs
  (∀ k ∈ sites p, ∀ v, (k,v) ∈ obs.2.1.trace ↔ resolve c p k = v) ∧
  (∀ k t, (k,some t) ∈ obs.2.1.trace → ThorFrontOrigin.Registered p t) ∧
  ∀ f i n r, fetch p f = some i → i.wire[n]? = some r →
    r.kind ∈ ["Ident","PolyType","Selector"] →
      obs.2.1.trace.lookup (f,n) = some (resolve c p (f,n))

def Graph (w : World) (fs : Files) (es : List Entry) (obs : Observation) : Prop :=
  obs.1.again = obs.1.first ∧
  (es.map Prod.fst).Nodup ∧ (∀ k, k ∈ es.map Prod.fst ↔ ThorFrontBodies.Reached w k) ∧
  (∀ e ∈ es, ThorFrontBodies.analyze w e.1 = some e.2.1 ∧
    (∀ ref ∈ e.2.1.refs, ThorFrontOrigin.Witness (project fs) obs.1.data.trace e.1.proc.1 ref) ∧
    ∀ edge ∈ ThorParsedTargets.edges e, edge.1.1 = e.1.proc.1 ∧
      ∃ h a i j n m t,
        (ThorOccurrenceProject.project w.catalog)[edge.1.1]? = some (edge.1.1,h,.parsed a) ∧
        (ThorParsedProgram.decode (ThorParsedProgram.atSite a i)).info = some n ∧
        n.row.kind = "Call" ∧ n.row.span.1 = edge.1.2 ∧
        (ThorParsedProgram.decode (ThorParsedProgram.atSite a j)).info = some m ∧
        m.row.parent = some i ∧ m.row.span.1 = edge.1.2 ∧
        n.state = .enabled ∧ m.state = .enabled ∧
        ThorParsedTargets.live w.catalog t.1 t.2.1 ∧ ThorParsedTargets.live w.catalog t.1 t.2.2 ∧
        resolve w.catalog (project fs) (edge.1.1,j) = some t ∧
        ThorFrontOrigin.Registered (project fs) t ∧
        ThorFrontProject.address (project fs) t = some edge.2) ∧
  ∀ k, ThorFrontBodies.Reached w k →
    ∃ t, ThorFrontBodies.analyze w k = some t ∧ ∀ rowSet ∈ [obs.1.first,obs.1.again],
      ∃ row ∈ rowSet.rows, ThorFrontCompose.agrees k t row ∧
        ThorFrontProject.bodyLinks (project fs) obs.1.data.trace k.proc = some row.links ∧
        (∀ ref, ref ∈ row.links ↔ ref ∈ t.refs) ∧
        ∀ u ∈ t.uses, ThorFrontBodies.Reached w (ThorFrontApply.next k u)

theorem queries (c fs) : Queries c fs (inspect c fs) := by
  refine ⟨?_,fun _ _ hit => ThorFrontOrigin.resolvedSlot (ThorFrontProject.traced hit),?_⟩
  · intro k mem v
    exact ⟨fun hit => ThorFrontProject.traced hit,fun eq => eq ▸ ThorFrontProject.covers mem⟩
  · exact fun _ _ _ _ file row kind =>
      ThorFrontProject.answered (ThorFrontProject.siteOfRow file row kind)

theorem surface {hs flags c} (ok : ThorParsedSurface.catalog hs flags = some c) :
    c.hs = hs ∧ c.flags = flags := by
  unfold ThorParsedSurface.catalog at ok
  split at ok
  · next x got =>
    cases ok
    simp [ThorFrontCatalog.read,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,rfl⟩ := got
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨rfl,rfl⟩

theorem source {img root flags c fs}
    (run : read img root flags = some (c,fs)) :
    Sources img root flags c fs (inspect c fs) := by
  simp only [read,ThorParsedReview.discover,bind,Option.bind_eq_some_iff] at run
  obtain ⟨x,⟨_,_,dirs,paths,hs,headers,parsed⟩,_,loaded,eq⟩ := run
  cases eq
  obtain ⟨rfl,rfl⟩ := surface parsed
  refine ⟨⟨dirs,paths,(ThorFrontWalk.exactDirs paths).2.2,headers,
    fun _ => ThorFrontGraph.origin paths headers⟩,
    rfl,rfl,ThorC1Files.size _,?_⟩
  intro f h pos
  obtain ⟨e,_,_,_,view⟩ := (ThorFrontGraph.origin paths headers).mp (List.mem_of_getElem? pos)
  exact ThorC1Files.correspondence loaded pos view

def Bound (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags) (obs : Prefix) : Prop :=
  ∃ c fs, read img root flags = some (c,fs) ∧ obs = inspect c fs ∧
    Sources img root flags c fs obs ∧ Queries c fs obs

theorem checked (img root flags obs) :
    frontend img root flags = some obs ↔ Bound img root flags obs := by
  constructor
  · intro h
    obtain ⟨⟨c,fs⟩,run,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨c,fs,run,rfl,source run,queries ..⟩
  · rintro ⟨c,fs,run,rfl,_⟩
    simp only [frontend,run,Option.map_some]

-- The rejection decision obtains its table from the parsed source,
-- even when a signature or a body is outside executable elaboration.
open ThorParsedReview ThorParsedChecks in
def Refused (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags)
    (d : ThorSemanticProgram.Diagnostic) : Prop :=
  ∃ c fs obs, read img root flags = some (c,fs) ∧ obs = inspect c fs ∧
    Bound img root flags obs ∧
    (checks c (project fs)).findSome? problem = some d ∧
    ∃ f e a n, (f,e,ThorOccurrenceProject.Read.parsed a) ∈ ThorOccurrenceProject.project c ∧
      n ∈ a.nodes ∧ ThorOccurrenceProject.Node.state n = .enabled ∧
      .reject d ∈ ThorParsedReview.row c (project fs) f (view c (project fs) f a) n.site.2

open ThorParsedReview in
theorem firstProblem {ds d} (hit : decideAll ds = .reject d) :
    ds.findSome? problem = some d ∧ .reject d ∈ ds := by
  have first : ds.findSome? problem = some d := by
    unfold decideAll at hit
    split at hit
    · next e h => cases hit; exact h
    · split at hit <;> contradiction
  refine ⟨first,?_⟩
  clear hit
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    cases x <;> simp_all [List.findSome?_cons,problem]

theorem refused {img root flags d}
    (hit : ThorParsedReview.report img root flags = some (.reject d)) :
    Refused img root flags d := by
  obtain ⟨c,h,decision⟩ := Option.map_eq_some_iff.mp hit
  unfold ThorParsedReview.check at decision
  cases built : ThorParsedIndex.files c with
  | none => rw [built] at decision; contradiction
  | some fs =>
    rw [built] at decision
    have run : read img root flags = some (c,fs) := by
      simp [read,h,built]
    obtain ⟨first,problem⟩ := firstProblem decision
    refine ⟨c,fs,_,run,rfl,⟨c,fs,run,rfl,source run,queries ..⟩,first,?_⟩
    obtain ⟨⟨f,e,k⟩,mem,yes⟩ := List.mem_flatMap.mp problem
    cases k <;> simp only [ThorParsedReview.file,List.mem_nil_iff,List.mem_singleton] at yes
    · contradiction
    · contradiction
    · rename_i a
      obtain ⟨n,found,h⟩ := List.mem_flatMap.mp yes
      refine ⟨f,e,a,n,mem,found,?_⟩
      cases state : n.state <;>
        simp [ThorParsedReview.obligations,ThorParsedReview.enabled,state] at h ⊢
      exact h

theorem extracted {img root flags fuel limit w fs es}
    (run : ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es)) :
    read img root flags = some (w.catalog,fs) ∧
    frontend img root flags = some (projectReport (report w fs es)) := by
  obtain ⟨inf,loaded,_⟩ := ThorParsedGraph.inputs (ThorParsedTargets.derived.mp run).1
  have path := (ThorSemanticCalls.inputs inf).1
  simp only [ThorFrontClosure.compute,bind,Option.bind_eq_some_iff] at path
  obtain ⟨a,valid,dirs,paths,hs,headers,c,raw,world,built,ns,_,eq⟩ := path
  cases eq
  have same : w.catalog = c := by
    simp only [ThorFrontCatalog.assemble,bind,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := built
    cases e
    rfl
  have result : read img root flags = some (w.catalog,fs) := by
    rw [← same] at raw
    simp only [read,ThorParsedReview.discover,valid,paths,headers,ThorParsedSurface.unchanged raw,loaded,bind,Option.bind_some]
    rfl
  exact ⟨result,by rw [frontend,result]; rfl⟩

theorem graph {img root flags fuel limit w fs es}
    (run : ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es)) :
    Graph w fs es (report w fs es) := by
  obtain ⟨built,targets⟩ := ThorParsedTargets.derived.mp run
  obtain ⟨inf,loaded,_⟩ := ThorParsedGraph.inputs built
  obtain ⟨distinct,keys,_⟩ := ThorParsedGraph.exact built
  refine ⟨rfl,distinct,keys,?_,?_⟩
  · intro e mem
    have node : (e.1,e.2.1) ∈ nodes es := List.mem_map.mpr ⟨e,mem,rfl⟩
    obtain ⟨analyzed,refs,_⟩ := ThorSemanticCalls.source inf node
    refine ⟨analyzed,refs,?_⟩
    intro edge hit
    obtain ⟨file,target⟩ := targets e mem edge hit
    exact ⟨file,ThorParsedTargets.origin loaded target⟩
  · intro k reach
    obtain ⟨t,analyzed,all⟩ := ThorFrontUnified.bindings (ThorSemanticCalls.observer inf) reach
    refine ⟨t,analyzed,?_⟩
    intro r member
    have part : r ∈ reports (report w fs es).1 (report w fs es).1 :=
      List.mem_append_left _ member
    obtain ⟨row,found,same,links,_,refs,next⟩ := all r part
    exact ⟨row,found,same,links,refs,next⟩


-- The canonical query order is for wire comparisons. A client may use
-- another order, repeat a query or read after switching source images.
open ThorFrontHistory ThorFrontCache in
def Schedule (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags)
    (w : ThorFrontCatalog.World) (fs : Files) (obs : Observation) : Prop :=
  let now : ThorFrontHistory.Input := ⟨img,root,flags⟩
  ∀ start es cache, run start (empty false) es = (now,cache) →
    (∀ qs, (batch (cold now) cache qs).1 = qs.map (respond w (project fs))) ∧
    (∀ k ∈ sites (project fs), ∀ v, (k,v) ∈ obs.1.data.trace ↔
      (ask (cold now) cache (.symbol k)).1 = .symbol v) ∧
    ∀ k, ThorFrontBodies.Reached w k →
      ∃ t, (ask (cold now) cache (.body k)).1 = .body (some t) ∧
        ∀ r ∈ [obs.1.first,obs.1.again], ∃ row ∈ r.rows,
          ThorFrontCompose.agrees k t row ∧ (∀ ref, ref ∈ row.links ↔ ref ∈ t.refs)

theorem schedule {img root flags fuel limit w fs es}
    (run : ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es)) :
    Schedule img root flags w fs (report w fs es) := by
  have obs := ThorSemanticCalls.observer (ThorParsedGraph.inputs (ThorParsedTargets.derived.mp run).1).1
  intro start actions cache ended
  refine ⟨ThorFrontHistory.session obs start actions ended,?_,?_⟩
  · intro k site
    exact ThorFrontHistory.symbols obs start actions ended k site _ (List.mem_cons_self ..)
  · intro k path
    obtain ⟨t,hit,rows⟩ := ThorFrontHistory.reachable obs start actions ended k path
    exact ⟨t,hit,fun _ mem => rows _ (List.mem_append_left _ mem)⟩

theorem unique {img root flags n m a b x y}
    (l : derive img root flags n a = some x) (r : derive img root flags m b = some y) : x = y := by
  obtain ⟨⟨w,fs,es⟩,left,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨⟨v,ds,ts⟩,right,rfl⟩ := Option.map_eq_some_iff.mp r
  have one := (ThorParsedGraph.inputs (ThorParsedTargets.derived.mp left).1).1
  have two := (ThorParsedGraph.inputs (ThorParsedTargets.derived.mp right).1).1
  obtain ⟨same,keys,files⟩ := ThorSemanticCalls.unique one two
  simp only [report,same,keys,files]

end ThorC1Bindings
