import P3Plan
import P3HostAlignment

/- Transport the language decision to the source classifier by
   matching the local actions requested by each plan. The relation
   contains no compiler observations, successful-run requirement or
   timeout. An unavailable host read is not a negative read. -/
namespace Production.Standard.Flow.Bridge
open PartC
open ThorShipReads (World run)
set_option autoImplicit false

def Outcome : Decision → Reading → Prop
  | .valid b,.accepts s => describes b s
  | .invalid c cs,.rejects d ds => c = d ∧ cs = ds
  | _,_ => False

def Agrees : Option Decision → Option (Option Reading) → Prop
  | none,some none => True
  | some d,some (some r) => Outcome d r
  | _,_ => False

-- Matching arbitrary reached subplans makes a later computation depend
-- on the actual value vector and final state. An unreachable continuation
-- after a stop need not agree. No constructor for Host.Plan.unsupported.
inductive Related (w : World) : Plan → Host.Plan → Prop
  | ready {f h} : (∀ es, describes (runtime f es) (Host.Runtime.program h es)) →
      Related w (.accept f) (.ready h)
  | denied (c cs) : Related w (.reject c cs) (.refuse c cs)
  | ask {q v f h} : w q = some v → Related w (f (some v)) (h v) →
      Related w (.ask q f) (.ask q h)
  | graph {root edges f h} : Related w (f (Discovery.discover w edges root)) h →
      Related w (.graph root edges f) h
  | job {m pos f h} {p : Host.Process} {j : Host.Job} :
      Host.Alignment.Equivalent p j.process →
      (∀ z vs, p.result = some z → Host.answer m z.reason = some vs →
        Related w (f vs z.final) (h vs z.final)) →
      Related w (.demand m pos p f) (.compute m pos j h)

variable {w : World} {f : Plan} {h : Host.Plan}

theorem matched (paired : Related w f h) (es) :
    Agrees (resolve w es f) (run w (Host.schedule es h)) := by
  induction paired generalizing es with
  | ready ok => exact ok es
  | denied => exact ⟨rfl,rfl⟩
  | ask hit _ ih =>
    simp only [resolve,Host.schedule,run,hit,Option.bind_some]
    exact ih es
  | graph _ ih => exact ih es
  | @job m pos f h p j same _ ih =>
    have eq : Host.result j = p.result := (Host.Alignment.exactResult same).symm
    rw [resolve,Host.schedule,eq]
    cases done : p.result with
    | none => trivial
    | some z =>
      simp only
      cases out : Host.answer m z.reason with
      | none => exact ⟨rfl,rfl⟩
      | some vs => exact ih z vs done out (es ++ z.effects)

theorem divergence (paired : Related w f h) :
    Infinite w f ↔ run w (Host.schedule [] h) = some none := by
  rw [← onlyDivergence (es := [])]
  have eq := matched paired []
  cases a : resolve w [] f <;> cases b : run w (Host.schedule [] h) with
  | none => simp [a,b,Agrees] at eq
  | some z => cases z <;> simp_all [Agrees]

theorem classified (paired : Related w f h) {d} (ok : resolve w [] f = some d) :
    ∃ r, run w (Host.analyze h) = some r ∧ Outcome d r := by
  have eq := matched paired []
  rw [ok] at eq
  cases s : run w (Host.schedule [] h) with
  | none => rw [s] at eq; contradiction
  | some r =>
    rw [s] at eq
    cases r with
    | none => contradiction
    | some answer => exact ⟨answer,Host.returns.mpr s,eq⟩

theorem excluded (w : World) (f : Plan) : ¬Related w f .unsupported := by
  intro h
  have bad := matched h []
  cases e : resolve w [] f <;> rw [e,Host.schedule,run] at bad <;> contradiction

end Production.Standard.Flow.Bridge
