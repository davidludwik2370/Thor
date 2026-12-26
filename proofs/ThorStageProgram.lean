import ThorStageSchedule

/- Cumulative stage 8.9. A resolved request supplies its source graph,
   actual arguments, typed observation layout and resource observation.
   The helper's answer is derived from the 8.6 histories of that graph.
   The semantic environment is indexed by the *entire* request identity. -/
namespace ThorStageProgram
open ThorStageExecute (Spec Resources Answer Result attempt)
open ThorStageCache (Key Sound Store)
open ThorStageSchedule (Ready Index schedule spec)
open ThorPermitGraph (Valid instances)
open ThorElabProgram (program)
open ThorInvokeLink (scalar)
open ThorInvokeProgram (compile prepare)
open ThorInvokeHistory (History observe run Stable Completes Diverges)
open ThorStagePlan (Plan demand discover)
open ThorCompositionPilot (World)
set_option maxHeartbeats 4000000

structure Input where
  db : ThorPermitGraph.Catalog
  shapes : ThorPermitAccess.Shapes
  nodes : List ThorPermitGraph.Node
  abi : ThorElabLayout.ABI
  table : ThorElabFields.Table
  types : List ThorElabFields.Decl
  request : ThorElabProgram.Request
  lib : ThorValues.MathPow
  initial : World
  result : Spec
  resources : Resources
  loops : Nat
  calls : Nat

abbrev Image := ThorInvokeProgram.Program ThorExpressionOps.Op × ThorInvokePlan.Call × ThorExpressions.Pack
def source (i : Input) := program false i.abi i.table i.types (instances i.nodes) i.request
def target (i : Input) := ThorPermitProgram.build true i.db i.shapes i.nodes i.abi i.table i.types i.request

def matchesKey (k : Key) (i : Input) (p : Image) :=
  let c := p.2.1
  c.dest == .direct k.callee && c.profile == k.profile && c.site == k.facts.site &&
  c.profile.pureFn == k.facts.pureFn && p.2.2 == k.arguments && c.profile.results == i.result.results

def trace (native : Bool) (i : Input) (p : Image) : History :=
  let (prog,c,xs) := p
  if native then run (scalar true i.lib) i.lib (compile (fun _ => id) prog) (prepare c) xs i.initial
  else observe (scalar false i.lib) i.lib prog c xs i.initial

def Legal (i : Input) (k : Key) (p : Image) :=
  Valid i.db i.shapes i.nodes ∧ source i = some p ∧ matchesKey k i p

theorem linkage (i p) : target i = .ok (some p) ↔
    Valid i.db i.shapes i.nodes ∧ source i = some p := ThorPermitProgram.accepted ..

theorem histories {i k p} (ok : Legal i k p) :
    target i = .ok (some p) ∧ trace true i p = trace false i p ∧ Stable (trace true i p) := by
  rcases p with ⟨prog,c,xs⟩
  obtain ⟨built,_,e,h,_⟩ := ThorPermitProgram.composition ok.1 ok.2.1 i.lib i.initial
  exact ⟨built,e,h⟩

def checked (i : Input) (k : Key) :=
  match target i with
  | .ok (some p) => if matchesKey k i p then some p else none
  | _ => none

theorem admission (i k p) : checked i k = some p ↔ Legal i k p := by
  unfold Legal
  rw [← and_assoc,← linkage]
  unfold checked
  rcases target i with (_|_|image)
  · simp
  · simp
  · cases m : matchesKey k i image <;> simp [m] <;> grind

-- A rejected program never enters the helper or cache. The tagged
-- preflight error remains available even when the site is optional.
theorem mandatory {i : Input} (bad : ¬Valid i.db i.shapes i.nodes) :
    ∃ issue, target i = .error issue ∧ ∀ k, checked i k = none := by
  obtain ⟨issue,_,h⟩ := ThorPermitProgram.mandatory bad
  have e : target i = .error issue := h ..
  exact ⟨issue,e,fun k => by simp [checked,e]⟩

abbrev Env := Key → Input

def evaluate (native : Bool) (env : Env) (k : Key) : Answer :=
  let i := env k
  let p := if native then checked i k else source i
  match p with
  | none => some (.error .preparation)
  | some image =>
    attempt native i.result i.resources (trace native i image i.loops i.calls)

theorem one {env : Env} {k p} (ok : Legal (env k) k p) :
    evaluate true env k = evaluate false env k := by
  simp [evaluate,(admission ..).mpr ok,ok.2.1,(histories ok).2.1,ThorStageExecute.same]

-- Only launched helpers need images. A failure or suspended computation
-- ends the prefix, even when later tasks in the plan have no legal image.
def Covered (env : Env) (ready : Ready) : List ThorStageSchedule.Task → Prop
  | [] => True
  | j :: js =>
    let k := ThorStageSchedule.key j
    (ThorStageExecute.choose k.options j.facts (ready k) = .start →
      ∃ image, Legal (env k) k image) ∧
    (ThorStageSchedule.proceed (ThorStageSchedule.step (evaluate false env) ready j) →
      Covered env ready js)

def ReadyFor (env : Env) (ready : Ready) (p : Plan Key) := Covered env ready (demand p)

theorem composition {env : Env} {p ready db}
    (admitted : ReadyFor env ready p) (inv : Sound (evaluate true env) db)
    (enabled : Bool) (index : Index) :
    schedule (evaluate true env) ready enabled index db (discover p false []) =
      spec (evaluate false env) ready (demand p) := by
  rw [ThorStageSchedule.replay inv]
  unfold ReadyFor at admitted
  generalize demand p = js at *
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [Covered] at admitted
    have eq : ThorStageSchedule.step (evaluate true env) ready j =
        ThorStageSchedule.step (evaluate false env) ready j := by
      unfold ThorStageSchedule.step ThorStageExecute.stage
      split
      · rename_i e
        obtain ⟨image,ok⟩ := admitted.1 e
        rw [one ok]
      · rfl
      · rfl
    simp only [spec,eq]
    split
    · rename_i h
      rw [ih (admitted.2 h)]
    · rfl

theorem closed (env p ready enabled index)
    (ok : ReadyFor env ready p) :
    schedule (evaluate true env) ready enabled index [] (discover p false []) =
      spec (evaluate false env) ready (demand p) :=
  composition ok (ThorStageCache.empty _) enabled index

theorem settles {i k p out} (ok : Legal i k p) (done : Completes (trace false i p) out) :
    ∃ d, ∀ j n, attempt true i.result i.resources (trace true i p (d+j) (d+n)) =
      attempt false i.result i.resources out := by
  have h := (histories ok).2
  rw [← h.1] at done
  exact ThorStageExecute.eventual h.2 done ..

theorem unlimited {i k p} (ok : Legal i k p) (clear : ThorStageExecute.interrupt i.resources = none) :
    Diverges (trace false i p) ↔
      ∀ l n, attempt true i.result i.resources (trace true i p l n) = none := by
  have h := (histories ok).2
  rw [← h.1]
  exact ThorStageExecute.pending h.2 _ _ clear


open ThorStageMaterial (Output emit execute)
open ThorStageSnapshot (Frozen capture memory)
open ThorStageExecute (stage choose primary)
open ThorStageSchedule (Task key dispatch)

-- A successful translation, even on a hit, has a source observation
-- with exactly the delivered typed content. Observation indices are
-- arbitrary, not a finite search bound in the statement.
theorem delivered {env : Env} {j : Task} {p db}
    (ok : Legal (env (key j)) (key j) p) (inv : Sound (evaluate true env) db)
    {ready enabled index out}
    (hit : (dispatch (evaluate true env) ready enabled index db j).1 = .ready out) :
    let k := key j
    let i := env k
    choose k.options j.facts (ready k) = .start ∧
    ThorStageExecute.interrupt i.resources = none ∧
    ∃ w xs x, ∃ v : Frozen, trace false i p i.loops i.calls = .ok w xs ∧
      primary i.result xs = some x ∧ v.ty = i.result.ty ∧ v.shape = i.result.shape ∧
      capture (memory w) i.result.shape x.cells = some v.data ∧
      emit j.facts.constant v = some out ∧
      ∀ pre, (execute pre out).1 = some v ∧
        (execute pre out).2.length =
          pre.length + (if j.facts.constant then 0 else ThorStageSnapshot.count v.shape) := by
  let k := key j
  let i := env k
  have eq := (ThorStageSchedule.correct inv ready enabled index j).1
  rw [eq] at hit
  unfold ThorStageSchedule.step stage at hit
  cases launch : choose k.options j.facts (ready k) with
  | deferCall | refuse => simp [k] at launch; simp [launch] at hit
  | start =>
    change (match choose k.options j.facts (ready k) with
      | .start => ThorStageExecute.publish j.facts (evaluate true env k)
      | .deferCall => Result.residual
      | .refuse why => Result.error j.facts.site why) = Result.ready out at hit
    rw [launch] at hit
    have eval : evaluate true env k =
        attempt true i.result i.resources (trace false i p i.loops i.calls) := by
      have legal : Legal (env k) k p := ok
      simp only [evaluate,ite_true,(admission ..).mpr legal,(histories legal).2.1]
      rfl
    simp only [eval] at hit
    rcases value : attempt true i.result i.resources (trace false i p i.loops i.calls)
        with (_|err|v)
    · simp [value,ThorStageExecute.publish] at hit
    · simp [value,ThorStageExecute.publish] at hit
    obtain ⟨clear,_,ty,shape,w,xs,x,step,head,payload⟩ := ThorStageExecute.captured value
    have output : emit j.facts.constant v = some out := by
      cases e : emit j.facts.constant v <;> simp [value,ThorStageExecute.publish,e] at hit ⊢ <;> grind
    exact ⟨launch,clear,w,xs,x,v,step,head,ty,shape,payload,output,ThorStageMaterial.materialized output⟩

-- A recorded stop is a diagnosed evaluation failure on every cache
-- path. It cannot turn into a residual call or an earlier good result.
theorem failure {env : Env} {j : Task} {p db}
    (ok : Legal (env (key j)) (key j) p) (inv : Sound (evaluate true env) db)
    {ready : Ready} (enabled index why)
    (start : choose (key j).options j.facts (ready (key j)) = .start)
    (failed : let i := env (key j)
              attempt false i.result i.resources (trace false i p i.loops i.calls) = some (.error why)) :
    (dispatch (evaluate true env) ready enabled index db j).1 = .error j.facts.site why := by
  rw [(ThorStageSchedule.correct inv ready enabled index j).1]
  apply ThorStageExecute.noRetry start
  rw [one ok]
  simpa only [evaluate,Bool.false_eq_true,ite_false,ok.2.1] using failed

-- A warm hit need not reproduce a cold helper's latency. Even if a
-- fresh attempt is interrupted, the previously committed content is
-- the value of the same source trace with no resource interruption.
theorem retimed {env : Env} {k p db candidate v}
    (ok : Legal (env k) k p) (inv : Sound (evaluate true env) db)
    (hit : ThorStageCache.lookup db k candidate = some v) (now : Resources) :
    let i := env k
    let out := trace false i p i.loops i.calls
    ThorStageExecute.read false i.result out = some (.ok v) ∧
    attempt true i.result now (trace true i p i.loops i.calls) =
      match ThorStageExecute.interrupt now with
      | none => some (.ok v)
      | some why => some (.error why) := by
  have prior := ThorStageCache.origin inv hit
  rw [one ok] at prior
  simp only [evaluate,Bool.false_eq_true,ite_false,ok.2.1,attempt] at prior
  cases h : ThorStageExecute.interrupt (env k).resources with
  | some why => simp [h] at prior
  | none =>
    simp only [h] at prior
    dsimp only
    rw [(histories ok).2.1,ThorStageExecute.same]
    simp only [attempt,prior]
    cases ThorStageExecute.interrupt now <;> exact ⟨trivial,rfl⟩

end ThorStageProgram
