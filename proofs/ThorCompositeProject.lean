import ThorProjectProgram

/- Project sites are checked before they are installed as operations.
   Source lookup uses the manifest and the source call elaborator. The
   target constructs the project, checks permissions, installs the graph
   and prepares moves. There is no successful-build hypothesis. -/
namespace ThorCompositeProject
open ThorProjectProgram (Workspace Site manifest reference Available atSite resolve)
open ThorStageProgram (Input Image)
open ThorInvokeProgram (compile prepare)
open ThorInvokeHistory (observe run Stable History)
open ThorInvokeLink (scalar)
open ThorExpressions (Pack Sig)
open ThorCompositionPilot (World)
set_option maxHeartbeats 3000000

def input (w : Workspace) (s : Site) (i : Input) := atSite false (manifest w) s i

def source (w : Workspace) (s : Site) (i : Input) : Option Image := do
  guard (ThorProjectLink.admit (reference w) w.root && (manifest w).contains s.unit &&
    ThorProjectBindings.plain s.locals s.unit s.use)
  guard (ThorPermitGraph.check i.db i.shapes i.nodes).isNone
  ThorStageProgram.source (input w s i)

def target (w : Workspace) (s : Site) (i : Input) : Option Image :=
  (resolve w s i).bind fun v => (ThorStageProgram.target v).toOption.join

def Admits (w s i p) :=
  Available w s ∧ ThorPermitGraph.Valid i.db i.shapes i.nodes ∧
    ThorStageProgram.source (input w s i) = some p

theorem original (w s i p) : source w s i = some p ↔ Admits w s i p := by
  simp [source,Admits,Available,ThorProjectLink.accepted,bind,Option.bind_eq_some_iff,guard,
    Option.isNone_iff_eq_none,ThorPermitGraph.decision,and_assoc]

theorem compiled (w s i p) : target w s i = some p ↔ Admits w s i p := by
  have someImage (v : Input) :
      (ThorStageProgram.target v).toOption.join = some p ↔
      ThorStageProgram.target v = .ok (some p) := by
    cases ThorStageProgram.target v with
    | error => simp [Except.toOption,Option.join]
    | ok x => cases x <;> simp [Except.toOption,Option.join]
  simp only [target,Option.bind_eq_some_iff,ThorProjectProgram.resolution,someImage,
    ThorStageProgram.linkage,Admits,input]
  simp [atSite,and_assoc]

theorem same (w s i) : target w s i = source w s i := by
  apply Option.ext
  intro x
  exact (compiled w s i x).trans (original w s i x).symm

theorem denied {i : Input} (bad : ¬ThorPermitGraph.Valid i.db i.shapes i.nodes) (w s) :
    target w s i = none ∧ source w s i = none := by
  rw [same]
  cases h : source w s i with
  | none => exact ⟨rfl,rfl⟩
  | some p => exact False.elim (bad ((original ..).mp h).2.1)

-- Derive coverage for every registered body, including non-entry
-- callback targets, using the very registry installed at this site.
theorem installed {w s i ds c xs} (h : target w s i = some (ds,c,xs)) {spec k}
    (addr : ThorElabSpecialize.address
      (ThorElabProgram.registry (ThorPermitGraph.instances i.nodes)) spec = some k) :
    ∃ d ∈ i.nodes, ∃ a p, d.code.spec = spec ∧ i.db spec.abi.contract = some a ∧
      ThorInvokeProgram.findCode k (compile (fun _ => id) ds) =
        some (ThorInvokeProgram.emit (fun _ => id) p) ∧
      p.body = d.code.body ∧ p.header.profile = spec.abi ∧
      p.header.promoted = (spec.abi.pureFn && ThorPermitFlow.promotes a) ∧
      ∀ b ∈ d.exits, ThorPermitFlow.Legal (ThorPermitGraph.context i.shapes d a b) b.path := by
  obtain ⟨_,legal,src⟩ := (compiled ..).mp h
  unfold ThorStageProgram.source at src
  rw [← ThorElabProgram.elaboration] at src
  simp only [ThorElabProgram.program,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at src
  obtain ⟨_,linked,⟨_,_⟩,_,rfl,_⟩ := src
  exact ThorPermitProgram.selected legal linked addr

structure Port where
  site : Site
  request : Input
  sig : Sig

-- A runtime invocation uses the actual packet and the live world.
-- Only a staged evaluation may use the saved arguments and initial heap.
def live (native : Bool) (w : Workspace) (p : Port) (vs : Pack) (u : World) : History :=
  let i := p.request
  let fail := fun (_ _ : Nat) => ThorPlaceMemory.fault i.request.site .malformed u
  match (if native then target else source) w p.site i with
  | none => fail
  | some (ds,c,_) =>
    if ThorInvokePlan.sig c != p.sig then fail else
    if native then run (scalar true i.lib) i.lib (compile (fun _ => id) ds) (prepare c) vs u
    else observe (scalar false i.lib) i.lib ds c vs u

theorem call (w p vs u) : live true w p vs u = live false w p vs u ∧
    Stable (live false w p vs u) := by
  simp only [live,Bool.false_eq_true,↓reduceIte,same]
  cases source w p.site p.request with
  | none => exact ⟨rfl,fun _ _ _ _ => .inl rfl⟩
  | some pair =>
    rcases pair with ⟨ds,c,_⟩
    dsimp only
    split
    · exact ⟨rfl,fun _ _ _ _ => .inl rfl⟩
    · have h := ThorInvokeLink.canonical p.request.lib ds c vs u
      exact ⟨h.1,h.1 ▸ h.2.1⟩

theorem shaped (w p vs u l n) :
    ThorExpressions.Has p.sig.results (live false w p vs u l n) := by
  simp only [live,Bool.false_eq_true,↓reduceIte]
  cases source w p.site p.request with
  | none => exact fun _ _ h => nomatch h
  | some pair =>
    rcases pair with ⟨ds,c,_⟩
    dsimp only
    split
    · exact fun _ _ h => nomatch h
    · rename_i eq
      rw [← show ThorInvokePlan.sig c = p.sig by simpa using eq]
      cases n with
      | zero => exact fun _ _ h => nomatch h
      | succ n => exact ThorInvokeProgram.arity (a := scalar false p.request.lib) p.request.lib ds l (ThorInvokeProgram.source (scalar false p.request.lib) p.request.lib ds l n) c vs u

end ThorCompositeProject
