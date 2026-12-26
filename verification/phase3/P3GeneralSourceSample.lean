import P3GeneralSourceJobs

/- An execution witness may be finite. The bound never enters the
   language or classifies a timeout, a failure or a diverging process. -/
namespace Production.Standard.General.Source.Raw.Compile
open PartC (Site Value Effect)
open Process
set_option autoImplicit false

structure Sample where
  leaf : Leaf
  log : List Effect
  calls : List (Site × List Value)

def Sample.decision (s : Sample) : Decision :=
  match s.leaf with
  | .invalid c cs => .invalid c cs
  | .executable r => .valid (Flow.runtime r.runtime s.log)

def Script.sample (n : Nat) : Script → List Effect → List (Site × List Value) → Option Sample
  | .gap,_,_ => none
  | .finish leaf,es,seen => some ⟨leaf,es,seen.reverse⟩
  | .request p job next,es,seen => do
    let z ← job.eval n 0 job.initial
    match Host.answer .value z.reason with
    | none => return ⟨.invalid (Flow.jobCause p z.reason) [],es,((p,[])::seen).reverse⟩
    | some vs => (next vs z.final).sample n (es ++ z.effects) ((p,vs)::seen)

theorem sound {s n es seen out} (w : ThorShipReads.World) (rest : Flow.Plan)
    (hit : Script.sample n s es seen = some out) :
    Flow.resolve w es (s.plan rest) = some out.decision := by
  induction s generalizing es seen with
  | gap => contradiction
  | finish leaf =>
    rw [Script.sample] at hit
    cases hit
    cases leaf <;> rfl
  | request p job next ih =>
    rw [Script.sample] at hit
    obtain ⟨z,ran,more⟩ := Option.bind_eq_some_iff.mp hit
    have done : Host.Process.result job = some z := Host.Process.finished.mpr ⟨n,ran⟩
    cases status : Host.answer .value z.reason with
    | none =>
      simp only [status,Option.pure_def,Option.some.injEq] at more
      subst out
      exact failure done status _ _ _
    | some vs =>
      rw [delivers done status]
      exact ih vs z.final (by simpa only [status] using more)

theorem observed {sample : Sample} {r : Process.Image} (ok : sample.leaf = .executable r)
    {n i q answer}
    (start : Flow.enter r.project.machine i = some q) (run : Flow.finish n q = some answer) :
    let b := Flow.runtime r.runtime sample.log
    let result := PartC.Observation.finite answer.output answer.result answer.shared
    sample.decision = .valid b ∧ b.memory = Flow.memory r.project.machine ∧
      b.host sample.log ∧ b.must i result ∧ b.may i result := by
  exact ⟨by simp [Sample.decision,ok],rfl,rfl,Process.observed start run sample.log⟩

end Production.Standard.General.Source.Raw.Compile
