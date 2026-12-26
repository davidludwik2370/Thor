import P3CalibrationCases
import P3OwnerProofs

namespace Production.Standard.Packages.Owned
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/owners/main.thor"
def out := [Blocks.newline 4,Blocks.newline 8]

theorem ok : trial raw 120 190 = some out := by decide +kernel
-- An alias of a borrowed argument still refers to that parameter.
-- These spans identify the declared result and the original binder.
def active := "package main\nfoo :: fn(xs: []int) -> []int { hold := xs; return hold }\nmain :: proc() {}\n"
def site : Cause := ⟨"check","fn-result",("/p/main.thor",37,42),[("/p/main.thor",23,25)]⟩
theorem invalid : refusal active 120 = some site := by decide +kernel

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask raw .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared :=
  Calibration.built ok correct platform fair ready args stdin

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask raw .run) (.done y) s 0 ∧ s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial :=
  Calibration.ran ok correct platform fair ready

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask raw .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Calibration.vetted ok correct platform fair ready

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t active act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [site] ∧ OriginalReport (ask active act) ds ∧
      Client.Exit t.processor a (ask active act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.blocked invalid correct platform fair member ready


-- Success of this search witnesses a concrete source execution. A
-- failure to find a trace establishes neither safety nor invalidity.
def path (text : String) (jobs steps : Nat) : Option (List Site) := do
  let src ← visit text
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay jobs (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  guard (!Calls.Mapping.enabled w.code)
  violation steps (Calls.Tests.root w.code []) []

theorem sourceFault {text jobs steps trace}
    (hit : path text jobs steps = some trace) :
    ∃ b : Behavior, Vetting.Failure b.memory trace ∧
      ∀ (env : Scope.Equipment) (more : Source),
        ∀ act ∈ [ThorShipPlan.Action.build,.run,.vet],
          env host (Scope.profile host (Reviewed.Tests.prepared text act).command) →
          Reviewed.standard env more host (ask text act) =
            some ((Reviewed.Tests.prepared text act).settings host,.valid b) := by
  simp [path,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨p,seen,clean,w,computed,⟨silent,main⟩,sequential,fault⟩ := hit
  have clear : p.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have found : (w.code.lookup "main").isSome := by simpa using main
  refine ⟨runtime ({p with code := w.code} : Program).runtime [],?_,?_⟩
  · exact failed (m := Calls.machine w.code)
      (.start ⟨[],[],Flow.emptyInput,Calls.Tests.initialState found [] []⟩) fault
  · intro env extra act mem state
    rw [Calibration.first extra mem state seen,Program.staged clear computed,silent,Program.serial sequential]
    rfl

-- Insert immediately after the declaration of a. The matching
-- regression independently edits the same source by declaration text.
def early := String.ofList (raw.toList.take 243 ++ "; delete(a)".toList ++ raw.toList.drop 243)
def trace := (path early 120 190).getD []
theorem observedFault : path early 120 190 = some trace := by
  have found : (path early 120 190).isSome := by decide +kernel
  unfold trace
  cases h : path early 120 190 with
  | none => simp [h] at found
  | some xs => rfl

theorem unsafeReport (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t early .vet) :
    ∃ y s n report, Client.Exit t.processor a (ask early .vet) (.done y) s n ∧
      s.reports = [report] ∧ report.verdict ≠ .safe := by
  obtain ⟨b,proof,selected⟩ := sourceFault observedFault
  have good := selected t.equipment more .vet (by simp) ready
  have req : Client.Request (ask early .vet) (Reviewed.Tests.prepared early .vet).command .vet :=
    ⟨rfl,rfl,rfl⟩
  have checkedReport := verification (a := a) (opt := (Reviewed.Tests.prepared early .vet).settings host)
    (b := b) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,s,n,r,exit,shown,_,_,alternative⟩ := checkedReport
  exact ⟨y,s,n,r,exit,shown,alternative _ proof⟩

end Production.Standard.Packages.Owned
