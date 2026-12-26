import ThorJoinDriver
import ThorRenderBoundary

/- Compose the discovery and validated-reuse machine with signature
   derivation, a mandatory source check, dispatch over an active occurrence
   and an effectful continuation. This is a local cut through a project.
   S carries the surrounding lowerer's state, including earlier fragments. -/
namespace ThorJoinShared
open ThorShipInput (Job)
open ThorShipStore (fetch fresh Key)
open ThorShipBoundary (compile Lower Result)
open ThorSemanticBoundary (derive Signatures)
open ThorRenderBoundary (Index Rules Recur tags guarded)
open ThorSemanticSites (File)
open ThorRenderSteps (nested)
open ThorRenderExecution (Expr)
open ThorFrontFiles (Flags)
variable {S E : Type}

abbrev Params := String × Flags × Nat × Nat × Nat × Nat
abbrev RenderAt (S E : Type) := (f : File) → (Index f → S → Bool) → Rules f S E →
  (Recur f S E → Recur f S E) → Recur f S E → Nat → Recur f S E

def dispatch (native thor : Bool) : RenderAt S E :=
  fun f => nested native (tags f thor)

theorem identical (thor) :
    dispatch (S:=S) (E:=E) true thor = dispatch false thor := by
  funext f protect body finish limit fuel
  exact ThorRenderSteps.composition ..

abbrev Body (S E : Type) := Key → ThorFrontDiscovery.Image → Signatures →
  File → RenderAt S E → Job Result

-- Shared by effectful project lowering and pure calculations of file edits.
-- Neither client can inject an already resolved file or a type table.
def withFile {A : Type} (native : Bool) (config : Key → Params)
    (k : Key) (img : ThorFrontDiscovery.Image) (fail : A)
    (useFile : Signatures → File → Bool → A) : A :=
  let (root,flags,n,m,d,slot) := config k
  match derive native img root flags n m d with
  | none => fail
  | some (w,_,_,sig) =>
    match w.catalog.hs[slot]? with
    | none => fail
    | some h =>
      if !h.active then fail else
      match guarded h.source.name h.source.raw id with
      | some (.ok f) => useFile sig f (h.source.name.endsWith ".thor")
      | _ => fail

def lower (native : Bool) (config : Key → Params) (body : Body S E) : Lower := fun k img =>
  withFile native config k img .fail fun sig f thor => body k img sig f (dispatch native thor)

theorem same (config) (body : Body S E) :
    lower true config body = lower false config body := by
  funext k img
  simp only [lower,withFile,ThorSemanticBoundary.equal,identical]

-- Equality includes every observation and every failed computation,
-- even when the two histories disagree completely.
theorem reuse (requests dirs config) (body : Body S E) (es es' i j k w) :
    fetch (compile requests dirs (lower true config body)) es i k w =
    fetch (compile requests dirs (lower false config body)) es' j k w := by
  rw [fresh,fresh,same]

theorem checked {config k img world output} {body : Body S E}
    (ok : ThorShipReads.run world (lower true config body k img) = some output) :
    let (root,flags,n,m,d,slot) := config k
    ∃ w ns fs sig h f,
      derive false img root flags n m d = some (w,ns,fs,sig) ∧
      (∀ key, key ∈ sig.map Prod.fst ↔ ThorFrontBodies.Reached w key) ∧
      w.catalog.hs[slot]? = some h ∧ h.active = true ∧
      ThorSemanticProgram.scan h.source.name h.source.raw = some (.ok ()) ∧
      ThorSemanticSites.openFile h.source.name h.source.raw = some f ∧
      ThorShipReads.run world (body k img sig f (dispatch false (h.source.name.endsWith ".thor"))) =
        some output := by
  unfold lower withFile at ok
  generalize hx : config k = cfg at *
  obtain ⟨root,flags,n,m,d,slot⟩ := cfg
  dsimp only at ok ⊢
  split at ok
  · contradiction
  next tup eq =>
    split at ok
    · contradiction
    next h pos =>
      split at ok
      · contradiction
      next on =>
        split at ok
        next f guardOk =>
          obtain ⟨pass,g,fromBytes,rfl⟩ := (ThorRenderBoundary.admitted _ _).mp guardOk
          exact ⟨_,_,_,_,h,g,by rw [← ThorSemanticBoundary.equal]; exact eq,
            (ThorSemanticBoundary.exact eq).2,pos,by simpa using on,pass,fromBytes,
            by rw [← identical]; exact ok⟩
        · contradiction

end ThorJoinShared
