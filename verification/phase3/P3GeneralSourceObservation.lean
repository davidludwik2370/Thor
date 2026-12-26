import P3GeneralSourceResponse

namespace Production.Standard.General.Source.Raw.Process
open PartC (Effect Platform Input Context Public Observation)
set_option autoImplicit false

-- A finite witness for one context. Missing discovery, an unsettled
-- program and an unfinished run cannot create a witness. Do not use
-- this bound to decide validity, completeness or vet safety.
def witness (p : Platform) (x : Input) (depth steps : Nat) (ctx : Context) :
    Option (Public × Flow.Answer) := do
  let .executable r ← trial p x depth | none
  let q ← Flow.enter r.project.machine ctx
  return (r.publicNames,← Flow.finish steps q)

theorem observedCommand {env p x i depth steps ctx api answer} (start : Scope.Entry env p x i)
    (hit : witness p x depth steps ctx = some (api,answer)) :
    ∃ r, trial p x depth = some (.executable r) ∧
      ∃ b, (∀ rest, language env (extend rest) p x = some (i.settings p,.valid b)) ∧
        b.publicNames = api ∧ b.host [] ∧ b.memory = Flow.memory r.project.machine ∧
        b.permits ctx ∧
        b.must ctx (.finite answer.output answer.result answer.shared) ∧
        b.may ctx (.finite answer.output answer.result answer.shared) := by
  unfold witness at hit
  cases read : trial p x depth with
  | none => rw [read] at hit; contradiction
  | some leaf =>
    rw [read] at hit
    cases leaf with
    | invalid => contradiction
    | executable r =>
      simp only [Bind.bind,Option.bind_some,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨q,entered,z,run,rfl,rfl⟩ := hit
      refine ⟨r,rfl,Flow.runtime r.runtime [],fun rest => fromBytes start read rest,
        rfl,rfl,rfl,?_,observed entered run []⟩
      change (Flow.enter r.project.machine ctx).isSome
      rw [entered]; rfl

def rejects (p : Platform) (x : Input) (depth : Nat) : Option (Cause × List Cause) := do
  let .invalid c cs ← trial p x depth | none
  return (c,cs)

theorem rejectedCommand {env p x i depth c cs} (start : Scope.Entry env p x i)
    (hit : rejects p x depth = some (c,cs)) (rest) :
    language env (extend rest) p x = some (i.settings p,.invalid c cs) := by
  unfold rejects at hit
  cases read : trial p x depth with
  | none => rw [read] at hit; contradiction
  | some leaf =>
    rw [read] at hit
    cases leaf with
    | executable => contradiction
    | invalid first more =>
      have same : (first, more) = (c,cs) := Option.some.inj hit
      cases same
      exact fromBytes start read rest

end Production.Standard.General.Source.Raw.Process
