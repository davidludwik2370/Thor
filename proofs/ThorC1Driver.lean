import ThorC1Input
import ThorC1Bindings
import ThorParsedTotal

/- Recover one observable frontend transcript for a delivered session.
   The observer is never used to choose the input, graph or outcome.
   Native agreement is a separate decidable question for *any* two runs. -/
namespace ThorC1Driver
open ThorParsedDelivery
open ThorParsedTotal (prepare Selected Staged Reviewed)
open ThorParsedHost (History)
open ThorParsedPublication (Manifest physical emit)
open ThorFrontDiscovery (Image)
open ThorC1Bindings (Observation report Sources Queries Graph frontend projectReport Bound)
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2400

def expected (r : Request) (img : Image) :=
  ThorC1Bindings.derive img r.root r.flags r.fuel r.limit

-- No two absent results can count as a match. A successful frontend
-- comparison alone never upgrades a rejected or unsupported translation.
def matchesBoth (r : Request) (img : Image) (a b : Observation) :=
  decide (expected r img = some a ∧ a = b)

def Corresponds (r : Request) (img : Image) (h : History) (m : Manifest)
    (obs : Observation) : Prop :=
  ∃ s w fs es,
    prepare r img h = some s ∧ emit s = some m ∧
    ThorParsedTargets.derive img r.root r.flags r.fuel r.limit = some (w,fs,es) ∧
    ThorParsedLift.extend w es = some (s.world,s.entries) ∧
    s.world.catalog = w.catalog ∧ s.project = ThorSemanticScope.project fs ∧
    (∃ ls, es.mapM (ThorParsedLift.lifts w) = some ls ∧ s.entries = es ++ ls.flatten) ∧
    m.1 = s.entries.map (ThorParsedTypes.key s.entries ∘ Prod.fst) ∧
    Selected r img s ∧ Reviewed r img s ∧ Staged r s h ∧
    obs = report w fs es ∧
    ThorC1Bindings.read img r.root r.flags = some (w.catalog,fs) ∧
    Sources img r.root r.flags w.catalog fs (projectReport obs) ∧
    Queries w.catalog fs (projectReport obs) ∧ Graph w fs es obs ∧
    ThorC1Bindings.Schedule img r.root r.flags w fs obs

theorem delivered {r img h m} (ok : dispatch r img h = .delivered m) :
    ∃ obs, expected r img = some obs ∧ Corresponds r img h m obs ∧
      ∀ a b, matchesBoth r img a b ↔ a = obs ∧ b = obs := by
  have proof := ThorParsedTotal.composition (.package r img h)
  simp only [ThorParsedTotal.Claim,ok,ThorParsedTotal.outcome] at proof
  obtain ⟨s,run,_,_,_,chosen,checks,stage,published,keys,_⟩ := proof.2.2.1
  obtain ⟨w,fs,es,base,lift,_,scope,_⟩ := chosen
  obtain ⟨catalog,_,_,lifted⟩ := ThorParsedLift.keeps lift
  have seen : expected r img = some (report w fs es) := by
    simp only [expected,ThorC1Bindings.derive,base,Option.map_some]
  have untouched := (ThorC1Bindings.extracted base).1
  refine ⟨_,seen,⟨s,w,fs,es,run,published,base,lift,catalog,scope,lifted,keys,
    ThorParsedTotal.selected run,checks,stage,rfl,untouched,ThorC1Bindings.source untouched,
    ThorC1Bindings.queries ..,ThorC1Bindings.graph base,ThorC1Bindings.schedule base⟩,?_⟩
  intro a b
  simp only [matchesBoth,seen,decide_eq_true_eq,Option.some.injEq]
  exact ⟨fun ⟨x,y⟩ => ⟨x.symm,y.symm.trans x.symm⟩,fun ⟨x,y⟩ => ⟨x.symm,x.trans y.symm⟩⟩

-- A second, distinct witness cannot denote a different project derivation.
theorem observed {r img h m} (ok : dispatch r img h = .delivered m) (a b) :
    matchesBoth r img a b ↔ Corresponds r img h m a ∧ Corresponds r img h m b := by
  obtain ⟨obs,answer,correct,iff⟩ := delivered ok
  rw [iff]
  have uniq : ∀ x, Corresponds r img h m x → x = obs := by
    rintro _ ⟨w₀,w,fs,es,_,_,base,_,_,_,_,_,_,_,_,rfl,_⟩
    simp only [expected,ThorC1Bindings.derive,base,Option.map_some] at answer
    exact Option.some.inj answer
  exact ⟨by rintro ⟨rfl,rfl⟩; exact ⟨correct,correct⟩,
    fun ⟨x,y⟩ => ⟨uniq a x,uniq b y⟩⟩

def Claim (r : Request) (img : Image) (h : History) : Prop :=
  (∀ obs, frontend img r.root r.flags = some obs ↔ Bound img r.root r.flags obs) ∧
  (∀ obs, expected r img = some obs →
    frontend img r.root r.flags = some (projectReport obs) ∧
    ∀ n m next, expected {r with fuel := n, limit := m} img = some next → obs = next) ∧
  ThorParsedTotal.Claim (.package r img h) ∧
  match dispatch r img h with
  | .delivered m =>
      (∃ obs, expected r img = some obs ∧ Corresponds r img h m obs) ∧
      (∀ a b, matchesBoth r img a b ↔ Corresponds r img h m a ∧ Corresponds r img h m b) ∧
      ∀ rt lib, ThorParsedBehavior.Exact r img (physical img m.2) rt lib
  | .reject d => ThorParsedReview.report img r.root r.flags = some (.reject d) ∧
      ThorC1Bindings.Refused img r.root r.flags d ∧
      ∀ n m prior, dispatch {r with fuel := n, limit := m} img prior = .reject d
  | .unsupported why => ThorParsedTotal.stopped r img h why

theorem composition (r img h) : Claim r img h := by
  have proof := ThorParsedTotal.composition (.package r img h)
  refine ⟨ThorC1Bindings.checked img r.root r.flags,?_,proof,?_⟩
  · intro obs got
    refine ⟨?_,fun _ _ _ other => ThorC1Bindings.unique got other⟩
    obtain ⟨⟨w,fs,es⟩,base,rfl⟩ := Option.map_eq_some_iff.mp got
    exact (ThorC1Bindings.extracted base).2
  cases done : dispatch r img h with
  | delivered m =>
    obtain ⟨obs,same,agree,_⟩ := delivered done
    exact ⟨⟨obs,same,agree⟩,observed done,ThorParsedBehavior.project done⟩
  | reject _ =>
    have hit := rejected.mp done
    exact ⟨hit,ThorC1Bindings.refused hit,fun _ _ _ => rejected.mpr hit⟩
  | unsupported _ => exact ThorParsedTotal.reason done

-- Keep host configuration, directory replies and raw argv in scope.
-- A missing directory, unsupported option or duplicate input cannot be
-- confused with an empty successful translation.
def launch (r : Request) (h : History) (argv : ThorShipInput.Request) (dirs : List (String × Bool))
    (w : ThorShipReads.World) : Option Result := do
  let img ← ThorShipReads.run w (ThorShipInput.snapshot argv dirs)
  let flags ← ThorC1Input.flags argv.flags
  return dispatch {r with flags} img h

theorem fromRequest (r h argv dirs w) :
    match launch r h argv dirs w with
    | none => ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = none ∨
        ThorC1Input.flags argv.flags = none
    | some result =>
      ∃ img flags, ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = some img ∧
        ThorC1Input.load argv img.disk = some (img,flags) ∧
        ((flags.map ThorC1Input.encode).Sublist argv.flags ∧ ∀ f ∈ flags, f.1 ≠ "") ∧
        (∀ key d, ThorFrontFiles.value flags (.config key d) =
          some ((ThorC1Input.lookup key argv.flags).getD d)) ∧
        ThorC1Input.Target argv img ∧
        (∀ e, e ∈ img.disk ↔ ThorC1Input.Listed w dirs e) ∧
        result = dispatch {r with flags} img h ∧ Claim {r with flags} img h := by
  cases read : ThorShipReads.run w (ThorShipInput.snapshot argv dirs) with
  | none => simp [launch,read]
  | some img =>
    cases args : ThorC1Input.flags argv.flags with
    | none => simp [launch,read,args]
    | some flags =>
      have input := ThorC1Input.physical read args
      simp only [launch,read,args,bind,Option.bind_some,pure]
      exact ⟨img,flags,rfl,input,ThorC1Input.provenance args,(ThorC1Input.effective input).2.2.2.2.2.2.1,
        ThorC1Input.target input,ThorC1Input.exhaustive read,rfl,composition ..⟩

end ThorC1Driver
