import ThorHelperCode

/- Extend the actual 8.6 instruction sum with helper sites. The induction
   through the earlier expression, statement, call and recursion rules
   is reused, including the two independent observation indices. -/
namespace ThorHelperProgram
open ThorHelperCode (Runtime Site machine evaluate execute)
open ThorStageExecute (Spec Resources attempt)
open ThorStageCache (Key Sound)
open ThorStageSchedule (schedule spec)
open ThorCompositionPilot (World)
open ThorInvokeProgram (Support Program compile prepare)
open ThorInvokeHistory (History observe run Stable Completes Diverges)
open ThorInvokeLink (scalar scalarSupport)
open ThorStagePlan (discover demand)
open ThorTyped (Config)
set_option maxHeartbeats 3200000

abbrev Op := Sum ThorExpressionOps.Op (Site World (ThorHelperCode.Source World))
abbrev Native := Sum ThorExpressionOps.Op (Site World (ThorHelperCode.Instr World))
def source (rt lib c) := ThorExpressions.extend (scalar false lib c) (machine (evaluate rt))
def target (rt lib c) := ThorExpressions.extend (scalar true lib c) (machine (execute rt))
def emit (_ : Config) : Op → Native := Sum.map id ThorHelperCode.emit

theorem supported (rt lib) : Support (source rt lib) (target rt lib) emit :=
  fun cfg => ThorExpressions.combine (scalarSupport lib cfg) (ThorHelperCode.link rt)

structure Input where
  lib : ThorValues.MathPow
  program : Program Op
  call : ThorInvokePlan.Call
  args : ThorExpressions.Pack
  initial : World
  result : Spec
  resources : Resources
  loops : Nat
  depth : Nat

def history (native : Bool) (rt : Runtime) (i : Input) : History :=
  if native then run (target rt i.lib) i.lib (compile emit i.program)
    (prepare i.call) i.args i.initial
  else observe (source rt i.lib) i.lib i.program i.call i.args i.initial

theorem composition (rt i) :
    let t := history true rt i
    let s := history false rt i
    t = s ∧ Stable t ∧ (∀ r, Completes t r ↔ Completes s r) ∧
    (Diverges t ↔ Diverges s) ∧ (Diverges t ↔ ¬ ∃ r, Completes t r) :=
  ThorInvokeHistory.complete (supported rt i.lib) i.lib i.program i.call i.args i.initial

abbrev Env := Key → Input
def answer (native : Bool) (rt : Runtime) (env : Env) (k : Key) :=
  let i := env k
  attempt native i.result i.resources (history native rt i i.loops i.depth)

theorem staged (rt env) : answer true rt env = answer false rt env := by
  funext k
  simp only [answer,(composition rt (env k)).1,ThorStageExecute.same]

theorem replay {rt env db} (ok : Sound (answer false rt env) db) (ready enabled index p) :
    schedule (answer true rt env) ready enabled index db (discover p false []) =
      spec (answer false rt env) ready (demand p) := by
  rw [staged,ThorStageSchedule.replay ok]

-- A successful freeze from a helper-bearing program is typed and has
-- storage independent from any later materialization, including itself.
theorem stored {rt env k v} (ok : answer true rt env k = some (.ok v)) (pre post) :
    v.valid ∧ v.ty = (env k).result.ty ∧
    ThorStageSnapshot.capture (ThorStageMaterial.table ((ThorStageMaterial.allocate v pre).2 ++ post))
      v.shape (ThorStageMaterial.allocate v pre).1 = some v.data ∧
    (ThorStageMaterial.issued v pre ++
      ThorStageMaterial.issued v (ThorStageMaterial.allocate v pre).2).Nodup := by
  have h := ThorStageExecute.captured ok
  exact ⟨h.2.1,h.2.2.1,(ThorStageMaterial.fresh v pre post h.2.1).1,
    ThorStageMaterial.independent ..⟩


-- Conversely, a field, guard or callback can itself call a previously
-- elaborated and checked 8.7–8.9 program. Rebind its world at the point
-- of use, never at loop entry. An unresolved permission is not evidence.
structure Operand where
  input : ThorStageProgram.Input
  key : Key
  image : ThorStageProgram.Image
  legal : ThorStageProgram.Legal input key image

def operand (native : Bool) (o : Operand) :
    ThorHelperEffects.Act World ThorExpressions.Pack := fun w =>
  let i := {o.input with initial := w}
  let p := if native then ThorStageProgram.checked i o.key else ThorStageProgram.source i
  match p with
  | none => .leave 0 w
  | some image =>
    match ThorStageProgram.trace native i image i.loops i.calls with
    | .ok t vs => .ok t vs
    | .leave k t => .leave k t
    | .diverge t => .diverge t

theorem resolved (o : Operand) : operand true o = operand false o := by
  funext w
  have h : ThorStageProgram.Legal {o.input with initial := w} o.key o.image := o.legal
  simp only [operand,Bool.false_eq_true,↓reduceIte,(ThorStageProgram.admission ..).mpr h,h.2.1,(ThorStageProgram.histories h).2.1]

theorem field (o : Operand) (f : ThorHelperFormat.Hole World ThorExpressions.Pack V) :
    ThorHelperFormat.run (ThorHelperFormat.emit (.field {f with value := operand true o})) =
    ThorHelperFormat.spec (.field {f with value := operand false o}) := by
  rw [resolved,ThorHelperFormat.instruction]

theorem traversal (l : ThorHelperCollect.Loop World ThorExpressions.Pack V)
    (body : ThorExpressions.Pack → Operand) :
    ThorHelperCollect.execute {l with produce := fun x =>
        fun w => ThorHelperEffects.bind (operand true (body x) w) l.produce} =
    ThorHelperCollect.spec {l with produce := fun x =>
        fun w => ThorHelperEffects.bind (operand false (body x) w) l.produce} := by
  simp only [resolved,ThorHelperCollect.comprehension]

end ThorHelperProgram
