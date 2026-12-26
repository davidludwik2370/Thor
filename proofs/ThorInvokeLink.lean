import ThorInvokeHistory

/- Connect 8.6 to the expression, declaration, assignment and control
   clients. The only link needed inside the program is for *non-call*
   operations. In particular the scalar instance below takes no ABI. -/
namespace ThorInvokeLink
open ThorInvokePlan ThorInvokeFrame ThorInvokeProgram ThorInvokeHistory
open ThorExpressions (Engine Link Pack Value Has Out)
open ThorExpressionLink (Port ABI)
open ThorCompositionPilot (World)
open ThorTyped (Config Key Site)
variable {I J : Type} {a : Config → Engine World I} {b : Config → Engine World J}
  {g : Config → I → J}
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem region (ops : Support a b g) (lib ds l n c) :
    ThorRegionCode.Linked
      (ThorExpressions.evaluate (src a (source a lib ds l n) c) ThorRegionExit.signal)
      (ThorExpressions.execute (dst b (target b lib (compile g ds) l n) c) ThorRegionExit.signal)
      (ThorExpressions.lower (translate g c)) :=
  ThorRegionCode.expressions (inside ops (recursion ops lib ds l n) c) _

-- A resolved direct port can include named parameters and metadata.
-- A stale port cannot change the site, selected specialization or type.
abbrev Directory := Port → Call
def matchesPort (p : Port) (c : Call) :=
  c.site == p.atSite && c.dest == .direct p.key && sig c == p.sig

def via (ds : Directory) (f : Calls) (p : Port) (xs : Pack) (w : World) :=
  let c := ds p
  if matchesPort p c then f.run c xs w else ThorPlaceMemory.fault p.atSite .malformed w

def machine (ds : Directory) (f : Invokes) (p : Port) (xs : Pack) (w : World) :=
  let c := ds p
  if matchesPort p c then f.run (prepare c) xs w
  else ThorPlaceMemory.fault p.atSite .malformed w

theorem port (ops : Support a b g) (lib program l n ds p xs w) :
    machine ds (target b lib (compile g program) l n) p xs w =
      via ds (source a lib program l n) p xs w := by
  simp only [machine,via,(recursion ops lib program l n).agrees]

theorem contract (a : Config → Engine World I) (lib program l n ds p xs w) :
    Has p.sig.results (via ds (source a lib program l n) p xs w) := by
  simp only [via]
  split
  · rename_i ok
    have shape : sig (ds p) = p.sig := by
      simp only [matchesPort,Bool.and_eq_true,beq_iff_eq] at ok
      exact ok.2
    rw [← shape]
    cases n with
    | zero => exact fun _ _ bad => nomatch bad
    | succ n => exact arity lib program l _ _ _ _
  · exact fun _ _ bad => nomatch bad

def interface (a : Config → Engine World I) (lib : ThorValues.MathPow) (program : Program I)
    (l n : Nat) (ds : Directory) : ABI :=
  ⟨via ds (source a lib program l n),fun p xs w _ => contract a lib program l n ds p xs w⟩

theorem implementation (ops : Support a b g) (lib program l n ds) :
    machine ds (target b lib (compile g program) l n) =
      (interface a lib program l n ds).call :=
  funext fun p => funext fun xs => funext fun w => port ops lib program l n ds p xs w

-- Substitute compiled bodies into an earlier expression/local client.
-- Clients may keep their own non-procedure leaves and exit protocol.
def nativeInterface (b : Config → Engine World J) (lib : ThorValues.MathPow) (program : Image J)
    (l n : Nat) (ds : Directory) :=
  machine ds (target b lib program l n)

open ThorExpressionLink (Context front)
def client (cfg : Config) (api : ThorTyped.Interface) (input : ThorTyped.Input)
    (lib : ThorValues.MathPow) (exit : ThorExpressions.Signal World)
    (a : Config → Engine World I) (program : Program I)
    (l n : Nat) (ds : Directory) : Context :=
  ⟨cfg,api,input,lib,interface a lib program l n ds,exit⟩

def linkedClient (cfg : Config) (api input lib) (b : Config → Engine World J) (img : Image J)
    (l n : Nat) (ds : Directory) :=
  ThorExpressions.extend (ThorExpressionOps.engine World true cfg.word lib)
    (ThorExpressions.extend (ThorExpressionLink.outputEngine cfg api input)
      (⟨Port.sig,nativeInterface b lib img l n ds⟩ : Engine World Port))

theorem clientLink (ops : Support a b g) {cfg emit} (bridge : ThorCompositionPilot.Bridge cfg emit)
    (api input lib exit program l n ds) :
    Link (front (client cfg api input lib exit a program l n ds))
      (linkedClient cfg api input lib b (compile g program) l n ds)
      (ThorExpressionLink.translate emit) := by
  unfold linkedClient nativeInterface
  rw [implementation ops]
  exact ThorExpressionLink.link _ bridge

theorem initializer (ops : Support a b g) {cfg emit} (bridge : ThorCompositionPilot.Bridge cfg emit)
    (api input lib exit program l n ds x) :
    ThorExpressions.execute (linkedClient cfg api input lib b (compile g program) l n ds)
      exit (ThorExpressions.lower (ThorExpressionLink.translate emit) x) =
    ThorExpressions.evaluate (front (client cfg api input lib exit a program l n ds)) exit x :=
  ThorExpressions.preserved (clientLink ops bridge api input lib exit program l n ds) exit x

open ThorExpressionOps (Op)
def scalar (native : Bool) (lib : ThorValues.MathPow) (cfg : Config) :=
  ThorExpressionOps.engine World native cfg.word lib

theorem scalarSupport (lib) : Support (scalar false lib) (scalar true lib) (fun _ => id) :=
  fun _ => ThorExpressionOps.linked ..

theorem canonical (lib) (ds : Program Op) (c xs w) :
    let s := observe (scalar false lib) lib ds c xs w
    let t := run (scalar true lib) lib (compile (fun _ => id) ds) (prepare c) xs w
    t = s ∧ Stable t ∧ (∀ r, Completes t r ↔ Completes s r) ∧
    (Diverges t ↔ Diverges s) ∧ (Diverges t ↔ ¬ ∃ r, Completes t r) :=
  complete (scalarSupport lib) lib ds c xs w

theorem nilCallback {c : Call} {t} (indirect : c.dest = .indirect t)
    (lib program l n xs w) :
    observe a lib program c (vacant t::xs) w l (n+1) = ThorPlaceMemory.fault c.site .panic w := by
  simp [observe,source,enterCall,indirect,select,nilHandle]

-- A minimal endless recursive body. For every finite call observation
-- there is another entry, never a fabricated successful reply.
def unitProfile : Profile := {args := [],results := []}
def blank : Header := {profile := unitProfile, cfg := {},results := []}
def again (k : Key) (p : Site) : Call := ⟨p,.direct k,unitProfile,[],[],[]⟩
def endless (k : Key) (p : Site) : Program Op :=
  [(k,⟨blank,fun _ =>
    .exec (.effect (.apply (.inl (.inr (again k p))) (.values [])))⟩)]

theorem repeatEntry (lib k p l n w) :
    ∃ u, observe (scalar false lib) lib (endless k p) (again k p) [] w l n = suspend u ∧
      u.state.events = w.state.events ++ List.replicate n (.enter p k []) := by
  induction n generalizing w with
  | zero => exact ⟨w,rfl,by simp⟩
  | succ n ih =>
    let z := enter k p [] [] w
    obtain ⟨u,step,log⟩ := ih z
    refine ⟨u,?_,?_⟩
    · let f := source (scalar false lib) lib (endless k p) l n
      let env := environment lib blank (layout (fresh w) blank []) p
      simp only [observe,source,enterCall,again,select,endless,resolve,beq_self_eq_true,ite_true]
      change deliver (fresh w) k p unitProfile (ThorRegionExit.finish env.results
        (ThorRegionExit.bindOut false env (f.run (again k p) [] z) (fun _ => ThorRegionExit.pass))) = _
      change f.run (again k p) [] z = suspend u at step
      rw [step]; rfl
    · simp [log,z,enter,flat,List.replicate_succ,List.append_assoc]

theorem infinite (lib k p w) :
    Infinite (run (scalar true lib) lib (compile (fun _ => id) (endless k p))
      (prepare (again k p)) [] w) := by
  rw [histories (scalarSupport lib)]
  intro l n
  obtain ⟨u,e,_⟩ := repeatEntry lib k p l n w
  exact ⟨u,e⟩

end ThorInvokeLink
