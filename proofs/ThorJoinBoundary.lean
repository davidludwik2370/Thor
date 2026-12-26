import ThorJoinRetry
import ThorJoinPilot

namespace ThorJoinBoundary
open ThorJoinShared (lower Body reuse)
open ThorJoinDriver (drive Exit)
open ThorShipBoundary (compile readback)
open ThorShipStore (fetch)
open ThorShipReads (run)
open ThorShipPublish (names emit image path Listed check)
open ThorIndexPublish (publish)
open ThorPrintBoundary (project extract)
open ThorPrintExecution (recover intended parse)
open ThorJoinRetry (Retries slice)
open ThorJoinEntry (classify Entry)
open ThorJoinPlan (route)
open ThorShipPlan (name)
variable {S E : Type}

-- The preparatory steps produce a status, an AST, or a source request.
-- Do not interpret an administrative status of zero as a build.
def entry (cmd : String) (args : List String) (help valid records : Bool)
    (r : ThorShipInput.Request) (inspect : Bool → Except E Exit)
    (rest : Unit → Except E Exit) : Entry × Option (Except E Exit) :=
  let decision := classify cmd args r.flags help valid
  (decision,match decision with
  | .translate .ast => some (inspect records)
  | .translate kind =>
    if cmd == name r.action && kind == route r.action then some (rest ()) else none
  | _ => none)

theorem administrative {cmd args help valid records} {r : ThorShipInput.Request} (inspect : Bool → Except E Exit) (rest)
    (no : ∀ k, classify cmd args r.flags help valid ≠ .translate k) :
    (entry cmd args help valid records r inspect rest).2 = none := by
  unfold entry
  cases h : classify cmd args r.flags help valid <;> simp_all

theorem ast {cmd args help valid records} {r : ThorShipInput.Request} (inspect : Bool → Except E Exit) (rest)
    (yes : classify cmd args r.flags help valid = .translate .ast) :
    entry cmd args help valid records r inspect rest = (.translate .ast,some (inspect records)) := by
  simp [entry,yes]

theorem action {args help valid records} {r : ThorShipInput.Request} (inspect : Bool → Except E Exit) (rest)
    (yes : classify (name r.action) args r.flags help valid = .translate (route r.action)) :
    entry (name r.action) args help valid records r inspect rest =
      (.translate (route r.action),some (rest ())) := by
  unfold entry
  rw [yes]
  have h := (ThorJoinPlan.dispatch r.action).2
  cases eq : route r.action <;> simp_all

-- A declined pilot and the packaging client use their respective
-- prepared projects. Prove the *actual* command came from the project
-- whose bytes were read back, including in a warm invocation.
theorem shared {requests dirs config} {body : Body S E}
    {es i k w img origin fs aux opts scope seen c cert only} {validate : ThorShipCall.Options → Except E Int}
    (built : fetch (compile requests dirs (lower true config body)) es i k w =
      some (img,origin,fs,aux,opts)) (d)
    (nd : (names (emit origin fs ++ aux)).Nodup)
    (listing : Listed scope (publish d (image (emit origin fs ++ aux))) seen)
    (good : check scope (image (emit origin fs ++ aux)) seen)
    (start : drive (requests k) cert only .declined (.ok opts) (.ok opts) validate =
      .ok (.invoke (requests k).action c)) :
    let final := publish d (image (emit origin fs ++ aux))
    run w (ThorShipInput.snapshot (requests k) (dirs k)) = some img ∧
    run w (lower false config body k img) = some (origin,fs,aux,opts) ∧
    readback img final fs = some (project img origin fs) ∧
    (∀ p, scope p = true → final.files p = image (emit origin fs ++ aux) p) ∧
    validate opts = .ok 0 ∧ only = false ∧ ThorShipCall.call (requests k) opts = some c ∧
    (∀ p b, (p,b) ∈ aux → final.files p = some b) := by
  obtain ⟨o,ch,v,p,_,call⟩ := ThorJoinDriver.invocation start
  simp [ThorJoinDriver.decline] at ch
  subst o
  rw [reuse requests dirs config body es [] i 0] at built
  obtain ⟨snap,done,read,exactly,support,_⟩ :=
    ThorShipBoundary.delivered built d nd listing good call
  exact ⟨snap,done,read,exactly,v,p,call,support⟩

-- Read the fragment from the path in the delivered project. The
-- independent parse checks operand structure and cleanup registration.
-- Only disjoint edits may carry the same proof to a retry.
theorem behavior {origin fs aux dir file x raw ss ms a b kind site order form}
    {strict warnings c last win} (d : ThorIndexPublish.Disk)
    (nd : (names (emit origin fs ++ aux)).Nodup)
    (member : (dir,file,x) ∈ fs)
    (rows : ThorPrintBoundary.matchesRows origin x raw ss ms = true)
    (mark : (a,b,kind,site) ∈ ms)
    (read : parse (extract raw a b) = some (order,ThorPrintSyntax.tree form))
    (again : Retries strict warnings c (raw,a,b) last win) (atom op skip release rt) :
    (publish d (image (emit origin fs ++ aux))).files (path dir file) = some raw ∧
    (last = c ∨ (last = ThorShipCall.retry c ∧ c.2.1.contains "-use-single-module" = false)) ∧
    (recover atom op skip release (slice win)).map (ThorRenderExecution.execute rt) =
      some (ThorRenderExecution.evaluate rt (.scope (order.map release) (intended atom op skip form))) := by
  obtain ⟨cmd,kept⟩ := ThorJoinRetry.preserved again
  rw [kept,ThorShipPublish.product nd member]
  exact ⟨congrArg some (ThorPrintBoundary.retained rows).1.symm,cmd,
    (ThorPrintBoundary.execution rows mark read atom op skip release rt).2⟩


-- Install one operation inside the project loader. The operation receives
-- the selected file and the exact signatures produced by this snapshot.
-- An error never calls the serialization continuation.
open ThorRenderExecution (Expr)
open ThorJoinShared (RenderAt dispatch)
open ThorSemanticBoundary (Signatures derive)
open ThorSemanticSites (File)
abbrev Operation (S E : Type) :=
  Signatures → File → RenderAt S E → S × Except E Expr
abbrev Write (S : Type) := S → Expr → ThorShipInput.Job ThorShipBoundary.Result

def step (render : Operation S E) (write : Write S) : Body S E :=
  fun _ _ sig f select =>
    match render sig f select with
    | (state,.ok e) => write state e
    | (_,.error _) => .fail

-- One open obligation for the serializer at this occurrence. State it in
-- syntax and offsets, without assuming equality of program behaviors.
def encodes (atom : ThorPrintExecution.Atom) (op : ThorPrintExecution.Apply)
    (skip : ThorPrintExecution.Skip) (release : ThorPrintExecution.Cleanup)
    (raw : ThorInput.Bytes) (e : Expr) :=
  ∃ order form, parse raw = some (order,ThorPrintSyntax.tree form) ∧
    e = .scope (order.map release) (intended atom op skip form)

-- Source discovery, mandatory checks, ordered probes, the final consumer
-- and the independently read occurrence all belong to the same execution.
-- Residual hypotheses are local to this file and operation. The closed
-- scalar theorem discharges the analogous hypotheses from bytes alone.
theorem composition {requests dirs config} {render : Operation S E} {write : Write S}
    {es i k w img origin fs aux opts scope seen c cert only} {validate : ThorShipCall.Options → Except E Int}
    {dir file x raw ss ms a b kind site strict warnings last win}
    (built : fetch (compile requests dirs (lower true config (step render write))) es i k w =
      some (img,origin,fs,aux,opts)) (d)
    (nd : (names (emit origin fs ++ aux)).Nodup)
    (listing : Listed scope (publish d (image (emit origin fs ++ aux))) seen)
    (good : check scope (image (emit origin fs ++ aux)) seen)
    (start : drive (requests k) cert only .declined (.ok opts) (.ok opts) validate =
      .ok (.invoke (requests k).action c))
    (member : (dir,file,x) ∈ fs)
    (rows : ThorPrintBoundary.matchesRows origin x raw ss ms = true)
    (mark : (a,b,kind,site) ∈ ms)
    (again : Retries strict warnings c (raw,a,b) last win)
    (atom op skip release rt)
    (writes : ∀ state e, run w (write state e) = some (origin,fs,aux,opts) →
      encodes atom op skip release (extract raw a b) e) :
    let (root,flags,n,m,depth,slot) := config k
    run w (ThorShipInput.snapshot (requests k) (dirs k)) = some img ∧
    ThorShipCall.call (requests k) opts = some c ∧
    (publish d (image (emit origin fs ++ aux))).files (path dir file) = some raw ∧
    ∃ world ns loaded sig h f state e,
      derive false img root flags n m depth = some (world,ns,loaded,sig) ∧
      (∀ key, key ∈ sig.map Prod.fst ↔ ThorFrontBodies.Reached world key) ∧
      world.catalog.hs[slot]? = some h ∧ h.active = true ∧
      ThorSemanticProgram.scan h.source.name h.source.raw = some (.ok ()) ∧
      ThorSemanticSites.openFile h.source.name h.source.raw = some f ∧
      render sig f (dispatch false (h.source.name.endsWith ".thor")) = (state,.ok e) ∧
      (recover atom op skip release (slice win)).map (ThorRenderExecution.execute rt) =
        some (ThorRenderExecution.evaluate rt e) := by
  obtain ⟨snap,done,_,_,_,_,called,_⟩ := shared built d nd listing good start
  rw [← ThorJoinShared.same] at done
  have packet := ThorJoinShared.checked done
  generalize config k = cfg at packet ⊢
  obtain ⟨root,flags,n,m,depth,slot⟩ := cfg
  obtain ⟨world,ns,loaded,sig,h,f,found,keys,atSlot,on,passed,source,output⟩ := packet
  unfold step at output
  split at output
  next state e eq =>
    obtain ⟨order,form,decoded,rfl⟩ := writes state e output
    obtain ⟨placed,_,computed⟩ := behavior d nd member rows mark decoded again atom op skip release rt
    exact ⟨snap,called,placed,world,ns,loaded,sig,h,f,state,_,found,keys,atSlot,on,passed,
      source,eq,computed⟩
  · contradiction

end ThorJoinBoundary
