import TargetOdin

namespace Production.Standard.Final.Binding.OdinReview
open Boundary Boundary.Contracts Provision Provision.Process
set_option autoImplicit false

-- Project a completed response to exactly what the exit status and file
-- receipt expose. The file's intended use is not encoded by its path.
def receipt : Contracts.Decision → Option (Option String)
  | .rejected | .accepted _ .linkError => none
  | .accepted _ .checkOnly => some none
  | .accepted _ (.executable path) | .accepted _ (.otherFile path) => some (some path)

def observed (r : Driver.Return) : Option (Option String) :=
  if clean r then some (r.output.map (·.path)) else none

private theorem failure {r : Driver.Return} (h : failed r) : observed r = none := by
  unfold failed at h
  unfold observed clean
  cases hs : r.status <;> simp [hs] at h ⊢
  simp [h.1.1.1]

private theorem file {r : Driver.Return} {path : String} (ok : clean r) (atp : atPath r path) :
    observed r = some (some path) := by
  obtain ⟨f,eq,h⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp atp).2
  simp [observed,ok,eq,beq_iff_eq.mp h]

theorem receiptOfCompleted {host p call r d} (done : Completed host p call r d) :
    observed r = receipt d := by
  cases d with
  | rejected => exact failure done
  | accepted c o =>
    cases o with
    | linkError => exact failure done
    | checkOnly => simp [observed,receipt,done.1,done.2]
    | executable _ => exact file done.1 done.2.1
    | otherFile _ => exact file done.1 done.2

theorem uniqueService {a b reply} (ha : responds a reply) (hb : responds b reply) : a = b := by
  cases reply with
  | none => cases a <;> cases b <;> simp_all [responds]
  | some r =>
    cases a <;> cases b <;> simp_all [responds] <;>
      cases ht : r.timedOut <;> cases ho : r.oversized <;> simp_all

-- Relate public meanings, never the two implementations' private code.
def sameDecision : Contracts.Decision → Contracts.Decision → Prop
  | .rejected, .rejected => True
  | .accepted a _, .accepted b _ =>
    Launch.Agrees a b ∧
    (∀ i, a.accepts i → ∀ o, a.requiredChoices i o ↔ b.requiredChoices i o) ∧
    ∀ es, a.hostEffects es ↔ b.hostEffects es
  | _,_ => False

theorem agreement {a b actual} (ha : Checks a actual) (hb : Checks b actual) :
    sameDecision a b := by
  cases a <;> cases b <;> cases actual <;> simp only [Checks,sameDecision] at *
  all_goals try contradiction
  obtain ⟨x,r,s⟩ := ha
  obtain ⟨y,t,u⟩ := hb
  have calls i := (x.calls i).trans (y.calls i).symm
  exact ⟨⟨y.interfaceEq.symm.trans x.interfaceEq,calls,
      fun i h o => (x.traces i h o).trans (y.traces i ((calls i).mp h) o).symm⟩,
    fun i h o => (r i h o).trans (t i ((calls i).mp h) o).symm,
    fun e => (s e).trans (u e).symm⟩

def shared (p : PartC.Platform) : Option OdinRequest → Option OdinRequest → Prop
  | none,none => True
  | some a,some b => sameDecision a.decision b.decision ∧ ∀ n,
    let l := External.limits p n
    a.service l = b.service l ∧
      (a.service l = .normal → receipt a.decision = receipt b.decision)
  | _,_ => False

theorem coincident {host p call a b txn} (ha : Serves host p call a txn)
    (hb : Serves host p call b txn) : shared p a b := by
  cases a <;> cases b <;> cases txn <;> simp only [Serves,shared] at *
  all_goals try contradiction
  refine ⟨agreement ha.1 hb.1,fun n => ?_⟩
  have x := (ha.2 n).2
  have y := (hb.2 n).2
  have eq := uniqueService x.1 y.1
  refine ⟨eq,fun normal => ?_⟩
  have good := x.1
  rw [normal] at good
  generalize h : External.Transaction.finish _ _ = r at good
  cases r with
  | none => contradiction
  | some result =>
    exact (receiptOfCompleted ((x.2 result h).2 normal)).symm.trans
      (receiptOfCompleted ((y.2 result h).2 (eq.symm.trans normal)))

theorem sameTool {s t w} (a : Laws s w) (b : Laws t w) (p exe cwd) (call : ThorShipCall.Call) (roots disk)
    (uses : Contracts.selected s p call.1 exe) :
    shared p (reading s p exe cwd call roots disk) (reading t p exe cwd call roots disk) := by
  have same : t.site = s.site := b.installation.symm.trans a.installation
  apply coincident (a.odin p exe cwd call roots disk uses)
  apply b.odin
  unfold Contracts.selected
  rw [same]
  exact uses

end Production.Standard.Final.Binding.OdinReview
