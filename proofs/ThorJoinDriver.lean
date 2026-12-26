import ThorJoinEntry
import ThorShipBoundary
import ThorScalarDriver

namespace ThorJoinDriver
open ThorJoinPlan ThorShipCall ThorShipInput

-- Only a declined probe may fall through. Failure after accepting the
-- input (including backend failure) does not re-run the source loader.
inductive Choice (α ε : Type) where
  | declined
  | accepted (output : α)
  | failed (error : ε)
  deriving DecidableEq, Repr

def select (a : ThorShipPlan.Action) (probe : Choice α ε)
    (general : Except ε α) : Except ε α :=
  if a != .build then general else
  match probe with
  | .declined => general
  | .accepted out => .ok out
  | .failed e => .error e

theorem failure (e : ε) (m : Except ε α) :
    select .build (.failed e) m = .error e := rfl

theorem decline (a) (m : Except ε α) : select a .declined m = m := by
  cases a <;> rfl

theorem restricted {a} (ne : a ≠ .build) (p : Choice α ε) (m) :
    select a p m = m := by simp [select,ne]

theorem casesOfSuccess {a p m x} (h : select (α:=α) (ε:=ε) a p m = .ok x) :
    (a = .build ∧ p = .accepted x) ∨ ((a ≠ .build ∨ p = .declined) ∧ m = .ok x) := by
  by_cases eq : a = .build
  · subst a; cases p <;> simp_all [select]
  · exact .inr ⟨.inl eq,(restricted eq p m).symm.trans h⟩

-- The result is a handoff, not the external compiler's exit status.
-- Publish obtains its own project. AST inspection stops before lowering.
inductive Exit where
  | syntax (records : Bool)
  | files (certificate : Bool)
  | policy (status : Int)
  | invoke (action : ThorShipPlan.Action) (command : Call)
  deriving DecidableEq, Repr

def finish (r : Request) (certificate only : Bool) (status : Int) (o : Options) : Exit :=
  if route r.action == .transpile then .files certificate
  else if status != 0 || only then .policy status
  else match call r o with
    | none => .files certificate
    | some c => .invoke r.action c

theorem reaches {r cert only status o a c} :
    finish r cert only status o = .invoke a c ↔
      a = r.action ∧ only = false ∧ status = 0 ∧ call r o = some c := by
  by_cases h : r.action = .transpile
  · simp [finish,h,route,(noBackend r o).mpr h]
  have ne : route r.action ≠ .transpile := by
    revert h; cases r.action <;> decide
  cases eq : call r o with
  | none => exact False.elim (h ((noBackend r o).mp eq))
  | some k =>
    by_cases z : status = 0 <;> cases only <;>
      simp [finish,ne,z,eq] <;> grind

def drive (r : Request) (cert only : Bool) (probe : Choice Options ε)
    (general packaging : Except ε Options) (validate : Options → Except ε Int) :
    Except ε Exit :=
  (if route r.action == .publish then packaging else select r.action probe general).bind fun o =>
  if route r.action == .transpile then .ok (.files cert)
  else (validate o).bind fun t => .ok (finish r cert only t o)

theorem stop {r cert only error p m b v}
    (h : (if route r.action == .publish then b else select r.action p m) =
      (Except.error error : Except ε Options)) :
    drive r cert only p m b v = .error error := by
  unfold drive; rw [h]; rfl

theorem invocation {r cert only p m b v a c}
    (h : drive (ε:=ε) r cert only p m b v = .ok (.invoke a c)) :
    ∃ o, (if route r.action == .publish then b else select r.action p m) = .ok o ∧
    v o = .ok 0 ∧ only = false ∧ a = r.action ∧ call r o = some c := by
  unfold drive at h
  cases ho : (if route r.action == .publish then b else select r.action p m) with
  | error e => rw [ho] at h; contradiction
  | ok o =>
    rw [ho] at h
    change (if route r.action == .transpile then Except.ok (.files cert)
      else (v o).bind (fun t => .ok (finish r cert only t o))) = _ at h
    split at h
    · cases h
    cases hv : v o with
    | error e => rw [hv] at h; contradiction
    | ok n =>
      rw [hv] at h
      obtain ⟨eq,q,z,hc⟩ := reaches.mp (Except.ok.inj h)
      exact ⟨o,rfl,by rw [hv,z],q,eq,hc⟩

end ThorJoinDriver
