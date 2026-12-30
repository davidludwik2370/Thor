import VtAdvisory
import VtRoutes

namespace Practical.Verdicts.Guarantee
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Decision General General.Source General.Source.Sequence.Fold
variable {m : Machine} {meaning : Meaning} (r : Review meaning)

-- Strengthen Safe: even a missing semantics step (which is not itself
-- a memory attempt) is ruled out on every path covered by the analysis.
theorem begins (s : Region.Local m) {q} (entry : Entry m q) : Reach.entire m q :=
  Reach.inductiveRegion s.next (s.entry q entry)

theorem alternative {proof : Alternative.Proof m}
    (ok : Alternative.check proof) {q} (start : Entry m q) : Reach.entire m q := by
  cases proof with
  | absent => contradiction
  | table t =>
    obtain ⟨s⟩ := Table.region (t := t) ok
    exact begins (Region.localOf s) start
  | symbolic s => exact begins (Region.localOf s) start
  | composed c => exact begins (Composition.region c) start

theorem prefixComplete (yes : verdict r = .safe) {q hist}
    (prefixOK : Vetting.Reach (memory (model r)) q hist) : Reach.entire (model r) q := by
  induction prefixOK with
  | start h =>
    rcases ((Decision.safe r).mp yes).2 with path|other
    · exact (Search.full (Alternative.exhausted path).1).2 _ h
    · exact alternative (Alternative.independent other).2.1 h
  | next _ hit _ ih =>
    obtain ⟨e,tried,_,_,rfl⟩ := hit
    exact (Reach.access ih tried).2

theorem noFailed {q hist i why}
    (prefixOK : Vetting.Reach (memory (model r)) q hist)
    (stop : Path.action (m := model r) q i = .inl (.failed why)) : verdict r ≠ .safe := by
  intro yes
  have endStep := prefixComplete r yes prefixOK 1 i
  rw [stop] at endStep
  exact endStep

theorem clear (yes : verdict r = .safe) :
    Path.Started (model r) ∧ ∀ w, Path.clear (model r) w :=
  Path.safe.mp (allEntries r yes)

-- An optional certificate is a proposal for validation only. Its
-- choice list cannot provide its own entry, code, heap or trace.
def confirms (w : Path.Witness) :=
  verdict r == .unsafeCode && Path.witness (model r) w (shownTrace r)

theorem certified {w} (yes : confirms r w) :
    ready r ∧ Failure (memory (model r)) (shownTrace r) ∧
      ∃ pos e, Path.follow (model r) w.start w.choices = some pos ∧
        Path.action (m := model r) pos.1 w.last = .inr e ∧
        Path.matchesMove (m := model r) pos.1 pos.2 e (shownTrace r) := by
  obtain ⟨label,actual⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨((failure r).mp (beq_iff_eq.mp label)).1,Path.failure.mpr ⟨w,actual⟩,?_⟩
  unfold Path.witness at actual
  obtain ⟨⟨pos,e⟩,atStep,matched⟩ := Rights.existsAny.mp actual
  exact ⟨_,_,(Path.found.mp atStep).1,(Path.found.mp atStep).2,matched⟩

theorem feasible :
    verdict r = .unsafeCode ↔ ∃ w, confirms r w := by
  constructor
  · intro bad
    obtain ⟨w,ok⟩ := unsafeWitness r bad
    exact ⟨w,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr bad,ok⟩⟩
  · rintro ⟨_,hit⟩
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1

-- Assembly from a resolved request through an emitted model report.
-- 'meaning' is fixed independently of all search and certificate data.
theorem project {w p i a} (loaded : Selection.load w p i a = some r.project.input)
    (fs : List Native.Finding) (yes : (Report.render r fs).verdict = .safe) :
    r.project.input.request = i ∧ r.project.input.host = p.host ∧
    (∃ k, r.audit.inspected = some k ∧
      k.pages = r.project.input.files.files.map (·.1.file) ∧
      k.globals = Selection.declarations r.project.input ∧
      k.cmd = Requests.project i.command ∧
      General.Source.Raw.entry i r.project.input.files a = some k.main) ∧
    Configuration.eligible i.command ∧
    Report.status r = 0 ∧ Safe (memory (meaning r.project)) ∧
    ∀ x, Path.clear (meaning r.project) x := by
  obtain ⟨request,host,_⟩ := Selection.selected loaded
  have answers : r.project.input.answers = a := by
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp loaded
    exact (congrArg Selection.Input.answers eq).symm
  obtain ⟨_,seen,globals,pages,cmd,_,_,entry⟩ :=
    Startup.complete ((Decision.safe r).mp yes).1
  rw [answers,request] at entry
  have allowed := VetDelivery.necessary (Report.consistent r fs) (by rw [yes]; decide)
  change Configuration.eligible r.project.input.request.command at allowed
  change _ = Requests.project r.project.input.request.command at cmd
  rw [request] at allowed cmd
  change verdict r = _ at yes
  exact ⟨request,host,⟨_,seen,pages,globals,cmd,entry⟩,allowed,
    by rw [Report.status,yes]; rfl,allEntries r yes,(clear r yes).2⟩

end Practical.Verdicts.Guarantee
