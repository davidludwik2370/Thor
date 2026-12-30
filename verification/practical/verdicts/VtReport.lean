import VtReasons

namespace Practical.Verdicts.Report
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Native Decision

variable {meaning : Meaning} (r : Review meaning) (fs : List Finding)

def visits : List Visit :=
  if first r then (Alternative.output r.execution).visits
  else if Startup.mains r.project = 1 then [.blocked] else []

def analysis : Analysis where
  mains := Startup.mains r.project
  preflight := first r
  visits := visits r
  startup := Startup.late r.project r.audit
  reasons := Reasons.gaps r
  cleanup := fs

def render : Report where
  verdict := verdict r
  trace := shownTrace r
  gaps := (Reasons.gaps r).length
  leaks := fs.count .definite
  possibleLeaks := fs.count .possible
  cleanupStops := fs.count .cleanupStop
  shown := if Replay.details (context r) then Reasons.gaps r else []
  analysis := analysis r fs

def status := code (verdict r)

theorem emitted : Emitted (render r fs) (status r) := by
  simp only [render,status,Emitted]
  cases eq : verdict r with
  | safe =>
    exact ⟨rfl,traceFree r (by rw [eq]; decide),by rw [Reasons.clear r eq]; rfl⟩
  | unsafeCode => rfl
  | undetermined => exact ⟨rfl,traceFree r (by rw [eq]; decide),Reasons.positive r eq⟩

theorem sound : Sound (memory (model r)) (render r fs) (status r) :=
  justified (agrees r rfl rfl) (emitted r fs)

theorem ran :
    Replay.run (analysis r fs) = some (if first r then result r else .unresolved) := by
  simp only [Replay.run,analysis,visits]
  by_cases h : first r
  · simp only [ite_eq_left h,ite_eq_left (Startup.selectedEntry h).2.2.1]
    exact Alternative.history
  · simp only [ite_eq_right h]
    by_cases one : Startup.mains r.project = 1
    · simp only [ite_eq_left one]; rfl
    · simp only [ite_eq_right one]; rfl

theorem started : Replay.ready (analysis r fs) = ready r := by
  change (_ == 1 && first r && _) = (first r && _)
  cases h : first r with
  | true => simp [analysis,(Startup.selectedEntry h).2.2.1]
  | false => simp

theorem prediction :
    Replay.prediction (analysis r fs) = some (verdict r,shownTrace r) := by
  unfold Replay.prediction
  rw [ran]
  simp only [Replay.decision,started,show (analysis r fs).preflight = first r from rfl]
  cases h : first r with
  | true => simp [guard,verdict,shownTrace]
  | false =>
    have off : ready r = false := by change (first r && _) = false; rw [h]; rfl
    simp [guard,verdict,shownTrace,off,Replay.Finish.witness,VetVerdict.decideProject]

theorem configured : Configuration.agrees (context r) (analysis r fs) := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.isPrefixOf_iff_prefix.mpr (Reasons.included r)⟩
  change (!first r || _) = true
  cases h : first r with
  | false => rfl
  | true => exact (Startup.selectedEntry h).2.1

theorem consistent : Replay.consistent (context r) (render r fs) := by
  obtain ⟨messages,unique⟩ := Reasons.distinct r
  simp only [Replay.consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨prediction r fs,configured r fs⟩,messages⟩,unique⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem delivered :
    VetDelivery.Verdict (memory (model r)) (render r fs) (status r) ∧
    VetDelivery.Findings (context r) (render r fs) :=
  ⟨VetDelivery.required (consistent r fs) (sound r fs),VetDelivery.counted (consistent r fs)⟩

end Practical.Verdicts.Report
