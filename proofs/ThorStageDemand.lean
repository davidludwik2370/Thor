import ThorPermitProgram
import ThorRunPackage

/- Core 8.9. A site's obligation and its storage context are independent.
   In particular, a runtime binding can contain a mandatory #run. -/
namespace ThorStageDemand
open ThorSemantics (Mode Demand Phase Request selectPhase)
open ThorTyped (Site)
set_option maxHeartbeats 2400000

inductive Family where
  | plain | text | owned | number | aggregateNumber | opaque
  deriving DecidableEq

structure Options where
  mode : Mode := .normal
  debug : Bool := false
  host : Bool := true
  deriving DecidableEq

structure Facts where
  site : Site
  explicitRun : Bool := false
  constant : Bool := false
  pureFn : Bool := false
  barrier : Bool := false
  resolved : Bool := true
  known : Bool := true
  clean : Bool := true
  noAlloc : Bool := true
  single : Bool := true
  family : Family := .plain
  deriving DecidableEq

inductive Problem where
  | unresolved | arity | unknown | effect | result | allocator | target | runtime | policy
  | preparation | timeout | oversized | failed | malformed | constant
  deriving DecidableEq, Repr

inductive Decision where
  | deferCall | refuse (why : Problem) | start
  deriving DecidableEq, Repr

def demand (s : Facts) : Demand :=
  if s.explicitRun then .explicitRun else if s.constant then .constant else .optional

def optional (s : Facts) : Bool := !s.explicitRun && !s.constant

def eligible (o : Options) (s : Facts) :=
  s.resolved && s.single && s.known && s.clean && o.host && s.family != .opaque &&
    (s.pureFn || s.explicitRun || (s.noAlloc && s.family == .plain))

def request (o : Options) (s : Facts) : Request :=
  ⟨o.mode,demand s,s.pureFn,eligible o s,s.barrier,o.debug⟩

-- Operational checks produce a reason, instead of a bare phase.
def disallow (o : Options) (s : Facts) : Option Problem :=
  if !s.resolved then some .unresolved
  else if !s.single then some .arity
  else if !s.known then some .unknown
  else if !s.clean then some .effect
  else if !o.host then some .target
  else if s.family == .opaque then some .result
  else if !s.pureFn && !s.explicitRun then
    if !s.noAlloc then some .allocator
    else if s.family != .plain then some .result else none
  else none

def enabled (o : Options) (s : Facts) : Bool :=
  match o.mode with
  | .override | .aggressive => true
  | .normal => s.explicitRun || (s.pureFn && (s.constant || !o.debug))
  | .required => s.explicitRun || (s.pureFn && s.constant)

def decline (s : Facts) (why : Problem) : Decision :=
  if optional s then .deferCall else .refuse why

def select (o : Options) (s : Facts) : Decision :=
  match disallow o s with
  | some why => decline s why
  | none =>
    if s.barrier && o.mode != .override then decline s .runtime
    else if enabled o s then .start else decline s .policy

def Decision.phase : Decision → Phase
  | .deferCall => .runtime
  | .refuse _ => .reject
  | .start => .execute

theorem classification (o s) : disallow o s = none ↔ eligible o s := by
  simp [disallow,eligible]
  grind

theorem fallback (s r) :
    (decline s r).phase = if demand s = .optional then .runtime else .reject := by
  cases h : s.explicitRun <;> cases k : s.constant <;> simp [decline,Decision.phase,optional,demand,h,k]

theorem modes (o s) :
    enabled o s = (demand s == .explicitRun || (o.mode == .aggressive || o.mode == .override) ||
    (s.pureFn && (demand s == .constant || (o.mode == .normal && !o.debug)))) := by
  cases hm : o.mode <;> cases he : s.explicitRun <;> cases hc : s.constant <;>
    cases hp : s.pureFn <;> cases hd : o.debug <;> simp only [enabled,demand,hm,he,hc,hp,hd] <;> rfl

theorem policy (o s) : (select o s).phase = selectPhase (request o s) := by
  simp only [selectPhase,request,← modes]
  unfold select
  cases d : disallow o s <;> simp only [fallback] <;>
    (repeat' first | rw [fallback] | split) <;> simp_all [Decision.phase,← classification] <;> grind

theorem mandatory {o s} (req : s.explicitRun = true ∨ s.constant = true) :
    select o s ≠ .deferCall := by
  intro h
  have bad := policy o s
  rw [h] at bad
  exact ThorSemantics.mandatory _ (by simp [request,demand]; grind) bad.symm

theorem admitted {o s} (h : select o s = .start) :
    eligible o s ∧ (s.barrier → o.mode = .override) := by
  have a := policy o s
  rw [h] at a
  exact ThorSemantics.phase_guard _ a.symm

theorem ordinary {o s} (h : select o s = .start)
    (proc : s.pureFn = false) (auto : s.explicitRun = false) :
    s.clean ∧ s.noAlloc ∧ s.family = .plain ∧ (o.mode = .aggressive ∨ o.mode = .override) := by
  have e := (admitted h).1
  simp [eligible,proc,auto] at e
  have a := policy o s
  rw [h] at a
  simp [Decision.phase,selectPhase,request,demand,proc,auto] at a
  grind

-- Only preparation failure of a speculative proc is recoverable.
def preparation (s : Facts) : Decision :=
  if optional s && !s.pureFn then .deferCall else .refuse .preparation

theorem prepared (s) : preparation s = .deferCall ↔
    s.explicitRun = false ∧ s.constant = false ∧ s.pureFn = false := by
  simp [preparation,optional,and_assoc]

end ThorStageDemand
