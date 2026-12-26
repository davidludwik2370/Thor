import ThorRenderSteps
import ThorRenderBindings
import ThorRenderExecution
import ThorSemanticBoundary
import ThorScalarDriver

/- Production composition at the current boundary. The decision tree and
   supported instructions have implementations below. The interpretation
   of each labelled Rust block remains an explicit input, not an oracle
   containing the correct final output. -/
namespace ThorRenderBoundary
open ThorRenderSteps
open ThorRenderExecution (Expr evaluate execute emit)
open ThorSemanticSites (File kind op openFile)
open ThorSemanticBoundary (derive Signatures)
open ThorCompositionPilot (World)
open ThorHelperCode (Runtime)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem installed : (include_str "../rust/src/render_plan.rs") = ThorRenderPlan.rust := by
  decide +kernel

-- Each nested call selects on its own occurrence, in the same checked
-- packet. Re-entering an occurrence is allowed. State carries expected type,
-- constant context, substitution tables and temporary frames.
abbrev Index (f : File) := Fin f.w.length
def tags (f : File) (thor : Bool) (i : Index f) := (kind f i, op f i, thor)
variable {S E : Type}

abbrev Recur (f : File) (S E : Type) := Render (Index f) S Expr E
abbrev Rules (f : File) (S E : Type) :=
  Recur f S E → Index f → Handler S Expr E

def run (native : Bool) (rt : Runtime) (f : File) (thor : Bool)
    (protect : Index f → S → Bool) (body : Rules f S E)
    (finish : Recur f S E → Recur f S E) (limit : Recur f S E)
    (fuel : Nat) (i : Index f) (s : S) (w : World) :=
  let (t,answer) := nested native (tags f thor) protect body finish limit fuel i s
  (t,answer.map fun x => if native then execute rt (emit x) w else evaluate rt x w)

theorem transformation (rt f thor protect) (body : Rules f S E) (finish limit fuel i s w) :
    run true rt f thor protect body finish limit fuel i s w =
    run false rt f thor protect body finish limit fuel i s w := by
  simp only [run,composition,ThorRenderExecution.preserved,↓reduceIte,Bool.false_eq_true]

-- Bind the two implementations to the same ordered result table and
-- checked source, even for a nested invocation whose surrounding frame
-- has changed. The result includes both compiler state and runtime effects.
theorem active {img root flags n m depth world ns fs table slot h}
    (ok : derive true img root flags n m depth = some (world,ns,fs,table))
    (pos : world.catalog.hs[slot]? = some h) (on : h.active = true)
    (pass : ThorSemanticProgram.scan h.source.name h.source.raw = some (.ok ()))
    (rt : Runtime) (bodies : Signatures → (f : File) → Rules f S E) :
    derive false img root flags n m depth = some (world,ns,fs,table) ∧
    (∀ k, k ∈ table.map Prod.fst ↔ ThorFrontBodies.Reached world k) ∧
    ∃ p d f, fs[slot]? = some (some (ThorFrontProject.index world.catalog slot p,d)) ∧
      f = File.mk h.source.raw (ThorSyntaxPacket.assemble (p,d)) (ThorFrontResolve.observe p.input) ∧
      ∀ protect finish limit fuel i s w,
        let thor := h.source.name.endsWith ".thor"
        run true rt f thor protect (bodies table f) finish limit fuel i s w =
        run false rt f thor protect (bodies table f) finish limit fuel i s w := by
  obtain ⟨p,d,f,slotOk,fromSource,_⟩ := ThorSemanticBoundary.sameFile ok pos on pass
  exact ⟨(ThorSemanticBoundary.equal ..).symm.trans ok,(ThorSemanticBoundary.exact ok).2,
    p,d,f,slotOk,fromSource,fun _ _ _ _ _ _ _ => transformation ..⟩

-- A mandatory rejection is terminal even if a later probe could succeed.
def guarded {A : Type} (name : String) (bytes : List Nat) (k : File → A) :
    Option (Except ThorSemanticProgram.Diagnostic A) := do
  match ← ThorSemanticProgram.scan name bytes with
  | .error e => return .error e
  | .ok () => return .ok (k (← openFile name bytes))

theorem admitted {A : Type} {name bytes} (k : File → A) (a : A) :
    guarded name bytes k = some (.ok a) ↔
    ThorSemanticProgram.scan name bytes = some (.ok ()) ∧
      ∃ f, openFile name bytes = some f ∧ k f = a := by
  cases h : ThorSemanticProgram.scan name bytes with
  | none => simp [guarded,h]
  | some answer =>
    cases answer with
    | error => simp [guarded,h]
    | ok u => cases u; simp [guarded,h,Option.bind_eq_some_iff]

theorem rejected {A : Type} {name bytes e}
    (h : ThorSemanticProgram.scan name bytes = some (.error e)) (k : File → A) :
    guarded name bytes k = some (.error e) := by simp [guarded,h]

-- In the closed pilot a successful driver never consults the general
-- renderer. Otherwise call it with precisely the original inputs.
open ThorScalarDelivery (Fallback domain)
open ThorScalarDriver (start recognize spell)
theorem closed {r s} (ok : domain r s) (left right : Fallback) :
    start left r s = start right r s := by
  obtain ⟨opts,len,f,admit,src⟩ := ok
  have h : domain r s := ⟨opts,len,f,admit,src⟩
  rw [ThorScalarDriver.dispatch h,ThorScalarDriver.dispatch h,
    ThorScalarDelivery.path left opts len admit src,ThorScalarDelivery.path right opts len admit src]

def delegates (r : ThorScalarDelivery.Request) (s : ThorScalar.Bytes) : Bool :=
  match recognize (r.flags.map spell) with
  | none => true
  | some lib => s.length > 65536 || (ThorScalarRust.execute lib s).isNone

theorem ordinary {r s} (h : delegates r s = true) (other : Fallback) :
    start other r s = other r s := by
  unfold delegates at h
  unfold start
  split
  · rfl
  · rename_i lib picked
    simp only [picked,Bool.or_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
    split
    · rfl
    · rename_i small
      rw [h.resolve_left small]

end ThorRenderBoundary
