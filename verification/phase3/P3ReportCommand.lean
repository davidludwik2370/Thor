import P3Carry
import P3Client

/- Ordinary, non-editing report policy. For source-level rows already
   at their final positions and spelling. Arbitrary expansion diagnostics
   still require proof of the translation and cascade-removal pass. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorShipCall (Call)
open Output (Json)
set_option autoImplicit false

namespace Report

-- The suppression key used by vet::run is compared *before* formatting,
-- separately from the report key. A matching error must never disappear.
def Entry.sameWarning (e x : Entry) :=
  e.atSite.file == x.atSite.file && e.atSite.offset == x.atSite.offset &&
    e.messages == x.messages

def retain (memoryAndUnused : List Entry) (e : Entry) :=
  e.level != some "warning" || !memoryAndUnused.any e.sameWarning

structure AnalysisRows where
  memoryAndUnused : List Entry := []
  emitted : List Entry := []

def promote (cmd : Argv.Command) (e : Entry) :=
  if cmd.action == .build && !e.unverified then {e with level := some "error"} else e

def runsVet (cmd : Argv.Command) :=
  cmd.action == .vet || cmd.options.any fun o =>
    o.operand.isNone && (o.head == "--vet" || o.head.startsWith "--vet=")

def join (cmd : Argv.Command) (t : Transcript) (analysis : AnalysisRows) :=
  if t.backend == 0 && runsVet cmd then
    analysis.emitted.map (promote cmd) ++ t.emitted.filter (retain analysis.memoryAndUnused)
  else t.emitted

def finalRows (cmd : Argv.Command) (t : Transcript) (analysis : AnalysisRows) :=
  result (settings cmd false) (join cmd t analysis)

-- Exit of the compiler before a separately observed child process.
-- A gap inside the project verdict alone does not trigger --unverified=error.
def compilerExit (backend : Int) (rows : List Entry) (verdict : Option Native.Verdict) : Int :=
  if backend ≠ 0 then backend
  else if rows.any (·.level == some "error") then 1
  else if verdict == some .unsafeCode then 3 else 0

-- Plain vet runs the lifetime and leak checks together. Correction mode
-- is outside this projection because it may change the analyzed program.
def expectsReport (cmd : Argv.Command) (t : Transcript) :=
  cmd.action == .vet && t.backend == 0 && !invalid cmd.flags t.emitted

def observed (cmd : Argv.Command) (t : Transcript) (analysis : AnalysisRows)
    (verdict : Option Native.Report) (status : Int) :=
  Client.ordinary cmd ∧ verdict.isSome = expectsReport cmd t ∧
  (∀ v ∈ verdict, Vetting.Replay.consistent cmd v) ∧
  status = compilerExit t.backend (finalRows cmd t analysis) (verdict.map (·.verdict))

theorem errorKept {cmd t a e} (here : e ∈ t.emitted)
    (severity : e.level = some "error") (regular : e.unverified = false) :
    (findings (finalRows cmd t a)).errors ≠ [] := by
  apply reported (e := e) _ regular severity
  unfold join
  split
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨here,by simp [retain,severity]⟩)
  · exact here

theorem separate {backend rows v} (clean : backend = 0)
    (noneLeft : rows.any (fun e : Entry => e.level == some "error") = false) :
    compilerExit backend rows v = if v == some .unsafeCode then 3 else 0 := by
  simp [compilerExit,clean,noneLeft]

theorem failure {backend rows verdict} (failed : backend ≠ 0) :
    compilerExit backend rows verdict = backend := by simp [compilerExit,failed]

theorem priority {rows v} (failed : (findings rows).errors ≠ []) : compilerExit 0 rows v = 1 := by
  have someError : rows.any (·.level == some "error") := by
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro h
    have empty : rows.filter (·.level == some "error") = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      exact h ⟨x,List.mem_filter.mp mem⟩
    exact failed (by simp [findings,empty])
  simp [compilerExit,someError]

theorem project {cmd t a v status} (ok : observed cmd t a (some v) status)
    (clean : (finalRows cmd t a).any (·.level == some "error") = false) :
    cmd.action = .vet ∧ Vetting.Replay.prediction v.analysis = some (v.verdict,v.trace) ∧
    status = if v.verdict == .unsafeCode then 3 else 0 := by
  obtain ⟨_,asked,recorded,exit⟩ := ok
  simp [expectsReport] at asked
  refine ⟨asked.1.1,Vetting.Replay.recorded (recorded v rfl),?_⟩
  rw [exit,separate asked.1.2 clean]
  rfl

end Report
end Production.Delivery.Child
