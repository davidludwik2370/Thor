import ThorParsedBehavior
import ThorParsedFast

/- Three modeled entry points. No acceptance flag, body, call table,
   target text, interface, schedule or semantic equivalence is an input.
   Unsupported results carry the actual failed stage. Availability of
   translation across all of Thor is a separate obligation. -/
namespace ThorParsedTotal
open ThorParsedDelivery
open ThorParsedBehavior (Exact project)
open ThorFrontDiscovery (Image)
open ThorParsedHost (cold History)
open ThorParsedLink (Session session)
open ThorParsedPublication (Manifest emit physical page)
open ThorParsedSpans (indices Covers)
open ThorParsedAllocation (valid material)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2400

def prepare (r : Request) (img : Image) (h : History) :=
  session true img r.root r.flags r.fuel r.limit r.options h

def stopped (r : Request) (img : Image) (h : History) : Stop → Prop
  | .frontend => prepare r img h = none
  | .assembly => ∃ s, prepare r img h = some s ∧ emit s = none
  | .readback => ∃ s m, prepare r img h = some s ∧ emit s = some m ∧ check r s img m = false

theorem reason {r img h k} (ok : dispatch r img h = .unsupported k) :
    stopped r img h k := by
  unfold dispatch at ok
  split at ok
  · contradiction
  · unfold phase at ok
    split at ok
    · next a => cases ok; exact a
    · next s a =>
      split at ok
      · next b => cases ok; exact ⟨s,a,b⟩
      · next m b =>
        split at ok
        · contradiction
        · next c => cases ok; exact ⟨s,m,a,b,by simpa using c⟩

-- Keep the original reachable graph separate from the extra lifted
-- defaults. In particular, "reached" does not license adding arbitrary
-- entries to the initial graph. Result and default facts refer to its
-- actual specialization, not a fresh declaration with the same spelling.
def Selected (r : Request) (img : Image) (s : Session) : Prop :=
  ∃ w fs es, ThorParsedTargets.derive img r.root r.flags r.fuel r.limit = some (w,fs,es) ∧
    ThorParsedLift.extend w es = some (s.world,s.entries) ∧ es <+: s.entries ∧
    s.project = ThorSemanticScope.project fs ∧
    (∀ k, k ∈ es.map Prod.fst ↔ ThorFrontBodies.Reached w k) ∧
    ∀ e ∈ es,
      (∃ src a tree, (ThorOccurrenceProject.project w.catalog)[e.1.proc.1]? =
          some (e.1.proc.1,src,.parsed a) ∧
        e.2.2.origin.state = .enabled ∧ e.2.2.implementation = some tree ∧
        ThorParsedProgram.decode (ThorParsedProgram.atSite a tree.id) = tree) ∧
      (∀ edge ∈ ThorParsedTargets.edges e, edge.1.1 = e.1.proc.1 ∧
        ThorParsedTargets.target w.catalog fs edge.1 = some edge.2) ∧
      (∃ b ∈ w.bodies, b.start = e.1.proc ∧ ∃ os tail,
        ThorFrontResults.instantiate e.1.env b.results = some os ∧
        e.2.1.facts = ThorFrontExpr.resultsAt "Returns" b.start.2 os ++ tail ∧
        b.results.length = os.length) ∧
      (∃ b ∈ w.bodies, b.start = e.1.proc ∧ ∀ f ∈ b.fallbacks,
        ∃ t v, ThorFrontInfer.substitute e.1.env f.ty = some t ∧
          ThorFrontConstant.eval e.1.env f.term = some v ∧ ThorFrontConstant.fits t v) ∧
      ∀ u ∈ e.2.1.uses,
        (∃ child ∈ es, child.1 = ThorFrontApply.next e.1 u) ∧
        ∃ caller ∈ w.bodies, caller.start = e.1.proc ∧
          let q := ThorFrontCatalog.request w.catalog caller.owner u.call.qualifier u.call.name
          ∃ target, ThorFrontFiles.lookup w.catalog.flags q w.defs = some target ∧ target.site = u.target ∧
          ∀ alt, ThorParsedOverloads.Best (ThorFrontDispatch.members w.catalog.flags w.defs target)
            u.call.args alt ↔ alt = u.winner

theorem selected {r img h s} (ok : prepare r img h = some s) : Selected r img s := by
  obtain ⟨_,_,_,_,w,fs,es,base,lift,initial,scope⟩ := ThorParsedLink.checked ok
  obtain ⟨built,edges⟩ := ThorParsedTargets.derived.mp base
  refine ⟨w,fs,es,base,lift,initial,scope,(ThorParsedGraph.exact built).2.1,?_⟩
  intro e mem
  obtain ⟨hd,a,tree,_,file,_,_,on,body,parsed⟩ := ThorParsedGraph.body built mem
  obtain ⟨b,inWorld,site,os,tail,inst,results,len,_⟩ := ThorParsedTypes.results built mem
  obtain ⟨d,inWorld',site',defaults⟩ := ThorParsedTypes.defaults built mem
  refine ⟨⟨hd.source,a,tree,file,on,body,parsed⟩,edges e mem,
    ⟨b,inWorld,site,os,tail,inst,results,len⟩,⟨d,inWorld',site',?_⟩,?_⟩
  · intro f found
    obtain ⟨_,_,t,v,ty,val,fits,_⟩ := defaults f found
    exact ⟨t,v,ty,val,fits⟩
  · intro u use
    obtain ⟨caller,existsCaller,start,target,child,lookup,atSite,_,_,best,_,_,_,inside,same,_⟩ :=
      ThorParsedTypes.choice built mem use
    exact ⟨⟨child,inside,same⟩,caller,existsCaller,start,target,lookup,atSite,best⟩

-- The session must account for the actual demand stream, in file order,
-- including skipped work. A cache hit cannot drop a receipt or turn a
-- failing receipt into a usable scalar literal.
def Staged (r : Request) (s : Session) (h : History) : Prop :=
  let c := s.world.catalog
  ∃ jobs units, ThorParsedDemand.build c s.project r.options s.entries = some jobs ∧
    (ThorOccurrenceProject.project c).mapM (ThorParsedDemand.unitPlan c s.project r.options s.entries) = some units ∧
    let ds := ThorStagePlan.demand jobs
    let xs := ThorParsedHost.execute c s.project r.options h jobs
    ds = units.flatMap ThorStagePlan.demand ∧
    ThorParsedLink.snapshot ds xs = some s.ready ∧
    ds.map (·.facts.site) = xs.map Prod.fst ∧
    (∀ x ∈ xs, ThorStageSchedule.proceed x.2 = true) ∧
    ∀ e i v, (i,v) ∈ ThorParsedLink.values s e →
      (⟨e.1.proc.1,i,(ThorParsedTypes.key s.entries e.1).specialization+1⟩,v) ∈ s.ready

theorem staged {r img h s} (ok : prepare r img h = some s) : Staged r s h := by
  unfold prepare session at ok
  simp only [bind,Option.bind_eq_some_iff,ite_true] at ok
  obtain ⟨_,_,_,_,⟨_,_,_⟩,_,⟨_,_⟩,_,_,_,_,_,_,_,jobs,built,_,snap,done⟩ := ok
  cases done
  obtain ⟨units,files,order⟩ := ThorParsedDemand.ordered built
  rw [ThorStagePlan.once] at order
  exact ⟨jobs,units,built,files,order,snap,(ThorParsedLink.complete snap).2.1,
    (ThorParsedLink.complete snap).2.2,fun _ _ _ => ThorParsedLink.specialization⟩

open ThorSemanticSites (File group kind name locked)
open ThorParsedPermission (destination destinations aliases flat route)

-- The delivered session discharges the checks on the individual slots.
-- This is a statement about resolved, enabled occurrences, not about
-- arbitrary storage that a caller might supply at run time.
def Permissions (s : Session) (f : Nat) (u : File) (i : Nat) : Prop :=
  (kind u i = "Assignment" → ∀ xs, group u i "lhs" = some xs →
    ∀ j ∈ xs, destination s.world.catalog s.project f u j = .allow) ∧
  (kind u i = "Declaration" → locked u i = false → ∀ vs, group u i "values" = some vs →
    vs.length = (ThorFrontResolve.ids u.l i).length →
    ∀ x j, (x,j) ∈ (ThorFrontResolve.ids u.l i).zip vs → name u x ≠ "_" → flat u j →
      route f u j = .allow) ∧
  (["Ident","Selector"].contains (kind u i) → ∀ j d x v, (j,x) ≠ (f,i) →
    ThorFrontProject.resolve s.world.catalog s.project (f,i) = some (j,d,x) →
    ThorParsedChecks.sheet s.world.catalog s.project j = some v → ThorSemanticProgram.marked v d →
    ∃ stmt, ThorSemanticProgram.controlling u i = some stmt ∧
      ThorParsedTransfer.transfer s.world.catalog s.project f u stmt = some .allow)

def Reviewed (r : Request) (img : Image) (s : Session) : Prop :=
  ThorParsedReview.report img r.root r.flags = some .allow ∧
  (∀ e ∈ s.entries, ∀ v ∈ e.2.1.via, ∀ exit xs o,
    ThorFrontFlow.Runs e.2.1.flow [] exit xs → (exit = .normal ∨ exit = .done) →
    (.call v.observed.callSite,o) ∈ xs →
    ThorParsedClosed.accepts r.limit s.world s.entries v.handler.pureFn (s.entries.length+1) e o) ∧
  ∀ f src a, (f,src,.parsed a) ∈ ThorOccurrenceProject.project s.world.catalog →
    ∀ n ∈ a.nodes, n.state = .enabled →
    let u := ThorParsedChecks.view s.world.catalog s.project f a
    Permissions s f u n.site.2 ∧
    (ThorParsedReview.fnAt u n.site.2 →
      ∃ owned ps, ThorSemanticEffects.project u n.site.2 = some (ThorSemanticEffects.context owned,ps) ∧
        ps ≠ [] ∧ ∀ path ∈ ps, ThorPermitFlow.Legal (ThorSemanticEffects.context owned) path) ∧
    (ThorSemanticProgram.marked u n.site.2 →
      ∃ summary ps, ThorSemanticContract.read u n.site.2 = some summary ∧
        ThorSemanticContract.exits u summary = some ps ∧
        ∀ path ∈ ps, ∀ x ∈ summary.claims, ∃ b, ThorSemanticContract.status path = some b ∧
          ThorPermitFlow.projection x.slot ((ThorPermitFlow.order path).map ThorPermitFlow.emit
            |>.filterMap ThorPermitFlow.effect) = if ThorContracts.active x.on b then [.release] else [])

theorem reviewed {r img h s} (ok : prepare r img h = some s) : Reviewed r img s := by
  obtain ⟨_,_,closed,all,_,_,_,base,lift,_,scope⟩ := ThorParsedLink.checked ok
  have good := (ThorParsedReview.complete _).mpr all
  refine ⟨?_,fun e mem _ use _ _ _ run normal site =>
    ThorParsedClosed.reaches (closed e mem) use run normal site,?_⟩
  · rw [ThorParsedReview.agreement base,← (ThorParsedLift.keeps lift).1,← scope,good]
  · intro f src a pos n mem on
    refine ⟨⟨?_,?_,?_⟩,?_,ThorParsedMandatory.contracts good pos mem on⟩
    · intro assignment xs lhs j inside
      apply ThorParsedMandatory.allRows good pos mem on
      have hit := ThorParsedPermission.everyWrite (c := s.world.catalog) (p := s.project) (f := f) lhs inside
      simp [ThorParsedReview.row,assignment,hit]
    · intro declaration writable vs rhs len x j slot named storage
      apply ThorParsedMandatory.allRows good pos mem on
      have hit := ThorParsedPermission.alias (f := f) writable rhs len slot named storage
      simp [ThorParsedReview.row,declaration,hit]
    · intro ref j d x v useSite dest fromFile mark
      exact ThorParsedMandatory.references good pos mem on ref useSite dest fromFile mark
    intro pureBody
    obtain ⟨owned,_,ps,paths,_,ne,_,legal⟩ := ThorParsedMandatory.allExits good pos mem on pureBody
    exact ⟨owned,ps,paths,ne,legal⟩

def Accounted (r : Request) (img : Image) (h : History) (m : Manifest) : Prop :=
  ∃ s, prepare r img h = some s ∧ s.abi.cfg = r.options.settings ∧
    (∀ d ∈ ThorParsedReview.checks s.world.catalog s.project, d = .allow) ∧
    (∀ e ∈ s.entries, ThorParsedClosed.all r.limit s.world s.entries e) ∧
    Selected r img s ∧ Reviewed r img s ∧ Staged r s h ∧
    emit s = some m ∧ m.1 = s.entries.map (ThorParsedTypes.key s.entries ∘ Prod.fst) ∧
    (m.2.map (ThorFrontDiscovery.Entry.key ∘ ThorParsedPublication.output)).Nodup ∧
    (ThorOccurrenceProject.project s.world.catalog).length = m.2.length ∧
    ∀ (i : Nat) x, (ThorOccurrenceProject.project s.world.catalog)[i]? = some x →
      ∃ p, m.2[i]? = some p ∧ page x = some p ∧ indices p.2.2 = List.range' 0 p.2.2.length ∧
        Covers x.1 0 x.2.1.raw.length p.2.2

theorem accounting {r img h m} (ok : dispatch r img h = .delivered m) :
    Accounted r img h m := by
  obtain ⟨s,a,b,_⟩ := active ok
  obtain ⟨abi,_,closed,all,_⟩ := ThorParsedLink.checked a
  obtain ⟨keys,distinct,_,rest⟩ := ThorParsedPublication.required b img
  exact ⟨s,a,abi,all,closed,selected a,reviewed a,staged a,b,keys,distinct,rest⟩

def outcome (r : Request) (img : Image) (h : History) : Result → Prop
  | .reject d => ThorParsedReview.report img r.root r.flags = some (.reject d)
  | .unsupported k => stopped r img h k
  | .delivered m => Accounted r img h m ∧ ∀ rt lib, Exact r img (physical img m.2) rt lib

theorem decision (r img h) :
    dispatch r img h = dispatch r img cold ∧
    (∀ d, ThorParsedReview.report img r.root r.flags = some (.reject d) ↔ dispatch r img h = .reject d) ∧
    outcome r img h (dispatch r img h) := by
  refine ⟨independent ..,fun _ => rejected.symm,?_⟩
  cases e : dispatch r img h with
  | reject d => exact rejected.mp e
  | unsupported k => exact reason e
  | delivered m => exact ⟨accounting e,project e⟩

namespace Payload
open ThorParsedPayload (execute publish decode)
open ThorParsedHelpers (parse)
open ThorInput (Bytes)

-- The executable helper uses a particular local schedule. A recovered
-- map packet also determines collection order for every completed run.
open ThorParsedLibrary (request item)
def Ordered (bs : Bytes) : Prop :=
  ∀ workers xs, decode bs = some (.map workers xs) →
    ∀ r n log, ThorHelperWorkers.dispatch (request r xs.length workers) = some n →
      ThorSchedule.Run (ThorHelperWorkers.bank (request r xs.length workers) n) log →
      ThorHelperWorkers.collect xs.length (fun i => item (xs[i]?.getD 0)) log =
        xs.map (some ∘ item)

def outcome (src : Bytes) (i : Nat) : Option Bytes → Prop
  | none => parse src i = none ∨
    ∃ j, parse src i = some j ∧ decode (ThorParsedPayload.emit j) ≠ some j
  | some bs => (∃ j, parse src i = some j ∧ decode bs = some j ∧ ThorParsedPayload.emit j = bs) ∧
    Ordered bs ∧ ∀ r, execute r bs [] = ThorParsedHelpers.run false r src i ∧
      ∀ xs v, execute r bs [] = some (.ok xs v) →
      ∀ s, valid s → ∃ data t, material false s v = some (data,t) ∧
        material true s v = some (data,t) ∧ valid t ∧
        t.issued.length = s.issued.length + ThorStageSnapshot.count v.shape

theorem decision (src i) : outcome src i (publish src i) := by
  cases e : publish src i with
  | none =>
    rw [outcome]
    cases a : parse src i with
    | none => exact Or.inl rfl
    | some j =>
      refine Or.inr ⟨j,rfl,fun d => ?_⟩
      simp [publish,a,d,guard] at e
  | some bs =>
    refine ⟨ThorParsedPayload.recovered e,fun _ _ _ _ _ _ chosen trace =>
      ThorParsedLibrary.ordered chosen trace,?_⟩
    intro r
    have eq := ThorParsedPayload.value e r
    refine ⟨eq,?_⟩
    intro xs v got s before
    rw [eq,← ThorParsedHelpers.generated] at got
    exact (ThorParsedHelpers.owned got before).2.2.2.2
end Payload

inductive Task where
  | package (r : Request) (img : Image) (history : History)
  | scalar (options : ThorScalarDelivery.Request) (src : ThorScalar.Bytes)
  | helper (src : ThorInput.Bytes) (index : Nat)

def Claim : Task → Prop
  | .package r img h =>
    dispatch r img h = dispatch r img cold ∧
    (∀ d, ThorParsedReview.report img r.root r.flags = some (.reject d) ↔ dispatch r img h = .reject d) ∧
    outcome r img h (dispatch r img h)
  | .scalar r src => ThorParsedFast.Claim r src
  | .helper src i => Payload.outcome src i (ThorParsedPayload.publish src i)

theorem composition (task) : Claim task := by
  cases task with
  | package r img h => exact decision r img h
  | scalar r src => exact ThorParsedFast.decision r src
  | helper src i => exact Payload.decision src i
end ThorParsedTotal
