import VtReport
import P3EditSyntax

namespace Practical.Verdicts.Separation
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Decision Attributes

-- Editing eligibility is local to original content. A candidate batch
-- carries no evidence about either version of the executable.
structure Suggestions where
  file : Native.SourceWrite
  changes : List Corrections.Change
  applyEdits : Bool

def proposals (s : Suggestions) :=
  if s.applyEdits && Corrections.replay s.file s.changes then s.changes else []

theorem localEdit {s : Suggestions} {ps e z tokens}
    (read : ThorFrontLex.scan s.file.prior 0 = some tokens)
    (parsed : Corrections.zones s.file.prior tokens = some ps)
    (site : z ∈ ps) (chosen : e ∈ proposals s) :
    s.applyEdits ∧ Corrections.Protected.permitsEdit z s.file.prior e := by
  unfold proposals at chosen
  split at chosen
  · rename_i ok
    obtain ⟨applyNow,allowed⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨applyNow,Corrections.eachChange ?_ parsed chosen site⟩
    simp only [Corrections.replay,read,Id.run] at allowed
    split at allowed
    · split at allowed
      · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
      · contradiction
    · contradiction
  · contradiction

def visible (ps : Policies) (ds : List Finding) := ds.filter fun d => !quiet ps d

theorem compulsory (ps : Policies) (ds : List Finding) (d) :
    Finding.mandatory d ∈ visible ps ds ↔ Finding.mandatory d ∈ ds := by
  simp [visible,quiet]

theorem concrete (ps : Policies) (ds : List Finding) (p) :
    Finding.confirmed p ∈ visible ps ds ↔ Finding.confirmed p ∈ ds := by
  simp [visible,quiet]

theorem advice (ps : Policies) (ds : List Finding) (p k) :
    Finding.recommendation p k ∈ visible ps ds ↔
      Finding.recommendation p k ∈ ds ∧ muted ps p k = false := by
  simp [visible,quiet]

def blocking : Finding → Bool
  | .mandatory _ => true
  | _ => false

theorem mandatory (ps : Policies) (ds : List Finding) :
    (visible ps ds).any blocking = ds.any blocking := by
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨d,h,ok⟩; exact ⟨_,(List.mem_filter.mp h).1,ok⟩
  · rintro ⟨d,h,ok⟩
    cases d <;> first | contradiction | exact ⟨_,(compulsory ps ds _).mpr h,ok⟩

structure Output where
  diagnostics : List Finding
  edits : List Corrections.Change
  outcome : Option (Native.Report × Int)

variable {meaning : Meaning} (r : Review meaning) (fs : List Native.Finding)
    (ps : Policies) (ds : List Finding) (s : Suggestions)

def errors (items : Policies) :=
  items.filterMap fun item => item.2.problem.map Finding.mandatory

def deliver : Output :=
  let posted := visible ps (errors ps ++ ds)
  if posted.any blocking then ⟨posted,[],none⟩
  else ⟨posted,proposals s,some (Report.render r fs,Report.status r)⟩

theorem compileError (yes : ds.any blocking) :
    (deliver r fs ps ds s).outcome = none ∧ (deliver r fs ps ds s).edits = [] := by
  simp [deliver,mandatory,List.any_append,yes]

theorem malformed {atSite policy cause} (here : (atSite,policy) ∈ ps)
    (bad : policy.problem = some cause) :
    (deliver r fs ps ds s).outcome = none ∧ (deliver r fs ps ds s).edits = [] := by
  have fault : (errors ps).any blocking :=
    List.any_eq_true.mpr ⟨.mandatory cause,
      List.mem_filterMap.mpr ⟨_,here,by simp [bad]⟩,rfl⟩
  simp [deliver,mandatory,List.any_append,fault]

theorem independent (ps' s') (valid : errors ps = errors ps') :
    (deliver r fs ps ds s).outcome = (deliver r fs ps' ds s').outcome := by
  simp only [deliver,mandatory,valid]
  split <;> rfl

theorem original {report n} (ok : (deliver r fs ps ds s).outcome = some (report,n)) :
    ds.any blocking = false ∧ Sound (memory (model r)) report n ∧
      Replay.consistent (context r) report := by
  simp only [deliver,mandatory,List.any_append,Bool.or_eq_true] at ok
  split at ok
  · contradiction
  · rename_i no
    obtain ⟨rfl,rfl⟩ := Option.some.inj ok |> Prod.mk.inj
    exact ⟨Bool.eq_false_iff.mpr (fun yes => no (.inr yes)),Report.sound r fs,Report.consistent r fs⟩

-- An invocation on a different snapshot has its own model and analysis.
theorem changed {later : Review meaning}
    (stale : later.audit.inspected = Startup.selected r.project)
    (diff : Startup.selected r.project ≠ Startup.selected later.project) :
    verdict later = .undetermined ∧ shownTrace later = [] := by
  have off : ready later = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,_,_,_,hit,inspected⟩ := Startup.selectedEntry (Bool.and_eq_true_iff.mp yes).1
    exact diff (stale.symm.trans (inspected.trans hit.symm))
  exact ⟨(pending later).mpr (.inl off),by simp [shownTrace,off]⟩

end Practical.Verdicts.Separation
