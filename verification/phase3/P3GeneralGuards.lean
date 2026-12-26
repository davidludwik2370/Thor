import P3GeneralPlacement
import P3GeneralChoice

namespace Production.Standard.General.Source.Sequence.Fold.Guards
open PartC Application Application.Callable Placement
set_option autoImplicit false

-- Use one installed target table throughout a selection.
structure Settings where
  command : Argv.Command
  decode : String → Option Machine

-- The reached selector and its labels have constant demand. Include
-- the enclosing path up to this call (including required operands).
-- A statement cannot supply the selector. The ordinary call judgment
-- still supplies every conversion, specialization and argument.
structure Call (cfg : Settings) (c : Context) where
  path : List Edge
  form : Form
  target : Machine
  request : Request
  storage : Storage
  header : Header
  valid : Placement.destination cfg.decode c.host cfg.command = some target
  active : (descend {} path).reach ≠ .no
  constant : (descend {} path).sink ≠ .runtime
  required : (useAt (descend {} path) form target).need = .constant ∨
    (useAt (descend {} path) form target).need = .explicitValue
  selected : Selected c (place (descend {} path) form target request) header storage

variable {cfg : Settings} {c : Context} {α β : Type}

noncomputable def job (q : Call cfg c) : Job :=
  Static.job (site c (profile cfg.command)
    (place (descend {} q.path) q.form q.target q.request) q.storage) q.header

-- No second guard evaluator. Compile a typed constant subexpression
-- with its remaining operand computations as the source continuation.
-- Use invalid for a diagnosed error, including a runtime-only guard.
-- Missing evidence for a derivation is never such a diagnosis.
inductive Pending (cfg : Settings) (c : Context) (β : Type) where
  | known (v : β)
  | invalid (why : Cause) (related : List Cause)
  | ask (q : Call cfg c) (next : List Value → Shared → Pending cfg c β)

-- A forced call inside #runtime still has to execute. Its successful
-- answer cannot discharge the surrounding constant guard until override.
def visible (q : Call cfg c) :=
  !(descend {} q.path).barrier || (profile cfg.command).mode == .override

theorem exposure (q : Call cfg c) (v : Value) :
    visible q = (exposed (profile cfg.command) (descend {} q.path).barrier (some v)).isSome := by
  unfold visible exposed
  cases (descend {} q.path).barrier <;> cases (profile cfg.command).mode <;> rfl

def after (q : Call cfg c) (step : Steps α) : Steps α :=
  if visible q then step
  else .invalid ⟨"check","phase-switch",q.request.atUse,[]⟩ []

noncomputable def plug (k : β → Steps α) : Pending cfg c β → Steps α
  | .known v => k v
  | .invalid why more => .invalid why more
  | .ask q next =>
    let unavailable := Steps.invalid ⟨"check","phase-run",q.request.atUse,[]⟩ []
    .stage (job q) unavailable unavailable (resume fun vs shared => after q (plug k (next vs shared)))

theorem ordinary (q : Call cfg c) (k : β → Steps α) (next) :
    let unavailable := Steps.invalid ⟨"check","phase-run",q.request.atUse,[]⟩ []
    Placement.compile cfg.decode cfg.command c q.path q.form q.request q.storage unavailable unavailable
      (fun vs shared => after q (plug k (next vs shared))) = some (plug k (.ask q next)) := by
  dsimp only
  rw [placed _ _ _ _ _ _ _ _ _ _ q.valid q.active]
  · exact selectedJob q.selected _ _ _
  · intro _ eq
    rcases q.required with h|h <;> rw [h] at eq <;> contradiction

-- Expression arms have already met the ordinary shape and coverage
-- conditions. Preserve source order, repeat the body for labels sharing
-- an arm, and put the default (or empty statement continuation) last.
-- Selectorless conditions test the omitted selector true. For selectors,
-- use the same typed comparison and interval rules as a runtime switch.
inductive Test (β : Type) where
  | condition (b : Bool)
  | against (op : Choice.Relation) (other : β)
  | range (closed : Bool) (low high : β)

def hit (d : Choice.Domain β) (x : β) : Test β → Bool
  | .condition b => b
  | .against op y => d.test op x y
  | .range closed lo hi => Choice.between d closed x lo hi

abbrev Label (cfg : Settings) (c : Context) (α β : Type) :=
  Pending cfg c (Test β) × Steps α

noncomputable def labels (d : Choice.Domain β) (x : β) (fallback : Steps α) :
    List (Label cfg c α β) → Steps α
  | [] => fallback
  | (guard,body)::rest =>
    plug (fun test => if hit d x test then body else labels d x fallback rest) guard

noncomputable def choose (d : Choice.Domain β) (selector : Pending cfg c β)
    (rows : List (Label cfg c α β)) (fallback : Steps α) :=
  plug (fun x => labels d x fallback rows) selector

-- The expression producing the selector has just one continuation.
-- The selected value and its logical store survive each preceding miss.
theorem once (dom : Choice.Domain β) (q : Call cfg c) (next) (rows : List (Label cfg c α β)) (fallback : Steps α)
    (usable : visible q) {d z vs} (run : policy (profile cfg.command) (job q) = .execute d)
    (result : Host.Process.result (job q).process = some z)
    (answer : Host.answer d z.reason = some vs) (w es) :
    Flow.resolve w es (plan (profile cfg.command) (choose dom (.ask q next) rows fallback)) =
      decision (finish (profile cfg.command)
        (choose dom (next vs (snapshot vs z.final)) rows fallback) (es ++ z.effects)) := by
  rw [agrees]
  simp only [choose,plug,finish,run,result,answer,resume,after,usable,ite_true]

theorem hidden (q : Call cfg c) (k : β → Steps α) (next) (blocked : visible q = false)
    {d z vs} (run : policy (profile cfg.command) (job q) = .execute d)
    (result : Host.Process.result (job q).process = some z)
    (answer : Host.answer d z.reason = some vs) (w es) :
    Flow.resolve w es (plan (profile cfg.command) (plug k (.ask q next))) =
      some (.invalid ⟨"check","phase-switch",q.request.atUse,[]⟩ []) := by
  rw [agrees]
  simp only [plug,finish,run,result,answer,resume,after,blocked,Bool.false_eq_true,ite_false]
  rfl

theorem stop (q : Call cfg c) (next) (k : β → Steps α)
    {d z} (run : policy (profile cfg.command) (job q) = .execute d)
    (result : Host.Process.result (job q).process = some z)
    (bad : Host.answer d z.reason = none) (w es) :
    Flow.resolve w es (plan (profile cfg.command) (plug k (.ask q next))) =
      some (.invalid (Host.jobCause q.request.atUse z.reason) []) := by
  rw [agrees]
  simp only [plug,finish,run,result,bad]
  rfl

theorem first (d : Choice.Domain β) (x : β) (test : Test β) (ok : hit d x test = true)
    (body fallback : Steps α) (rest : List (Label cfg c α β)) :
    labels d x fallback ((.known test,body)::rest) = body := by
  simp only [labels,plug,ok,ite_true]

theorem later (d : Choice.Domain β) (x : β) (test : Test β) (miss : hit d x test = false)
    (body fallback : Steps α) (rest : List (Label cfg c α β)) :
    labels d x fallback ((.known test,body)::rest) = labels d x fallback rest := by
  simp [labels,plug,miss]

-- A runtime-only guard cannot be used to choose declarations. Keep the
-- cause at the guard, even in a chain with a later, certain match.
def condition (atGuard : Site) : Staging.Truth → Pending cfg c (Test β)
  | .yes => .known (.condition true)
  | .no => .known (.condition false)
  | .maybe => .invalid ⟨"check","phase-switch",atGuard,[]⟩ []

theorem staticChoice (cfg : Settings) (c : Context) (d : Choice.Domain β)
    {γ : Type} (p : Site) (body : γ → Steps α) (fallback : γ) (rows : List (Staging.Truth × γ)) :
    choose (cfg := cfg) (c := c) d (.known (d.bit true))
      (rows.map fun r => (condition p r.1,body r.2)) (body fallback) =
      (match Staging.select fallback rows with
       | some selected => body selected
       | none => Steps.invalid ⟨"check","phase-switch",p,[]⟩ []) := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨t,item⟩
    cases t with
    | yes | maybe => rfl
    | no => exact ih

end Production.Standard.General.Source.Sequence.Fold.Guards

