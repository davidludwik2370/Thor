import P3CalibrationCases

/- A runtime trap is an observable stop. It proves neither a
   compiler refusal nor an illegal memory access. The result may still
   contain owners, as a trap does not run a normal scope exit. -/
namespace Production.Standard.Packages.Stops
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (prepared ask)
open Calls.Tests (root initialState supports)
open Calibration (visit)
set_option autoImplicit false

def completed (text : String) (jobs steps : Nat) : Option Answer := do
  let src ← visit text
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay jobs (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  guard (!Calls.Mapping.enabled w.code)
  Flow.finish steps (root w.code [])

def trap (text : String) (jobs steps : Nat) (message := "bounds") : Option (List Effect × Site × Nat) := do
  let ans ← completed text jobs steps
  let .trapped p why := ans.result | none
  guard (why == message)
  return (ans.output,p,ans.shared.owners.length)

variable {text : String} {jobs steps : Nat} {es : List Effect} {p : Site} {count : Nat} {message : String}

theorem source (hit : trap text jobs steps message = some (es,p,count)) :
    ∃ b : Behavior, Vetting.Safe b.memory ∧
      b.permits (initial [] []) ∧
      (∀ o, b.may (initial [] []) o →
        ∃ state : Shared, o = .finite es (.trapped p message) state ∧ state.owners.length = count) ∧
      ∀ (env : Scope.Equipment) (more : Source),
        ∀ act ∈ [ThorShipPlan.Action.build,.run,.vet],
          env host (Scope.profile host (prepared text act).command) →
          Reviewed.standard env more host (ask text act) =
            some ((prepared text act).settings host,.valid b) := by
  unfold trap at hit
  obtain ⟨ans,complete,last⟩ := Option.bind_eq_some_iff.mp hit
  split at last <;> try contradiction
  rename_i point why reason
  simp [guard,Option.bind_eq_some_iff] at last
  obtain ⟨rfl,rfl,rfl,rfl⟩ := last
  simp [completed,guard,Option.bind_eq_some_iff] at complete
  obtain ⟨pkg,seen,clean,w,computed,⟨silent,main⟩,sequential,stopped⟩ := complete
  have clear : pkg.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have found : (w.code.lookup "main").isSome := by simpa using main
  have enterMain := initialState found
  have safe : Vetting.Safe (memory (Calls.machine w.code)) := by
    apply invariant (fun _ _ => rfl)
    · exact ⟨_,[],[],Flow.emptyInput,enterMain [] []⟩
    · rintro q ⟨args,stdin,_,h⟩
      rw [← Option.some.inj ((enterMain args stdin).symm.trans h)]
      refine ⟨steps,adjust stdin ans,?_⟩
      change Flow.finish steps (outside stdin (root w.code [])) = _
      rw [changeInput,stopped]
      rfl
  refine ⟨runtime ({pkg with code := w.code} : Program).runtime [],safe,?_,?_,?_⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,enterMain [] []⟩
  · rintro o ⟨q,begins,effects⟩
    cases Option.some.inj (begins.symm.trans (enterMain [] []))
    have fixed := exclusive (fun _ _ => rfl) stopped effects
    exact ⟨ans.shared,by rw [fixed,reason],rfl⟩
  · intro env extra act mem state
    rw [Calibration.first extra mem state seen,Program.staged clear computed,silent,Program.serial sequential]
    rfl

variable {t : Tools} {more : Source} {a : Attempt}

-- Require a source-mapped trap with this exact message from the actual binary for
-- every possible execution. A program that never executes fails.
def Traps (t : Tools) (a : Attempt) (y : Target) (image : Native.Binary)
    (es : List Effect) (p : Site) (count : Nat) (message : String) :=
  (∃ o, t.processor.execute a.platform image (initial [] []) o) ∧
  ∀ o, t.processor.execute a.platform image (initial [] []) o →
    ∃ loc state, o = .finite es (.trapped loc message) state ∧
      (y.origins.lookup loc).getD loc = p ∧ state.owners.length = count

abbrev Bounds (t : Tools) (a : Attempt) (y : Target) (image : Native.Binary)
    (es : List Effect) (p : Site) (count : Nat) :=
  Traps t a y image es p count "bounds"

theorem exactTrap {b : Behavior} {y image}
    (permit : b.permits (initial [] []))
    (only : ∀ o, b.may (initial [] []) o →
      ∃ state : Shared, o = .finite es (.trapped p message) state ∧ state.owners.length = count)
    (linked : Executable t a b y image) : Traps t a y image es p count message := by
  obtain ⟨existsRun,allows,_⟩ := linked [] Literal.initial permit
  refine ⟨existsRun,?_⟩
  intro o run
  obtain ⟨state,result,owners⟩ := only _ (allows o run)
  cases o with
  | silent | infinite => contradiction
  | finite events why final =>
    cases why <;> simp only [backMap,Observation.finite.injEq,Stop.trapped.injEq,
      reduceCtorEq,false_and,and_false] at result
    obtain ⟨rfl,⟨same,rfl⟩,rfl⟩ := result
    exact ⟨_,_,rfl,same,owners⟩

theorem built (hit : trap text jobs steps message = some (es,p,count))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .build) :
    ∃ y s image, Client.Exit t.processor a (ask text .build) (.done y) s 0 ∧
      s.published = [image] ∧ Traps t a y image es p count message := by
  obtain ⟨b,_,permit,only,selected⟩ := source hit
  have good := selected t.equipment more .build (by simp) ready
  rw [← platform] at good
  have req : Client.Request (ask text .build) (prepared text .build).command .build :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,_,s,_,_,_,_,exit,⟨rfl,_,_,_,image,_,pub⟩,_,all⟩ :=
    correct.build a _ _ _ _ fair good req
  exact ⟨_,_,_,exit,pub,exactTrap permit only (all image (by rw [pub]; simp))⟩

theorem ran (hit : trap text jobs steps message = some (es,p,count))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .run) :
    ∃ y s child last, Client.Exit t.processor a (ask text .run) (.done y) s 0 ∧
      s.children = [child] ∧ Traps t a y child.image es p count message ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask text .run) binary)) (Native.empty (ask text .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 := by
  obtain ⟨b,_,permit,only,selected⟩ := source hit
  have good := selected t.equipment more .run (by simp) ready
  rw [← platform] at good
  have req : Client.Request (ask text .run) (prepared text .run).command .run :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,_,s,_,_,_,_,exit,⟨rfl,_,_,image,_,kids⟩,_,all⟩ :=
    correct.run a _ _ _ _ fair good req
  let child : Native.Spawn := ⟨image,(ask text .run).cwd,[],[],true,true⟩
  obtain ⟨linked,bin,last,_,made,path,_,wait⟩ := all child (by rw [kids]; exact List.mem_singleton_self _)
  have actual := exactTrap permit only linked
  refine ⟨y,s,child,last,exit,kids,actual,⟨bin,made,path⟩,?_⟩
  intro o launched
  obtain ⟨_,_,rfl,_,_⟩ := actual.2 o launched
  exact wait _ launched

theorem vetted (hit : trap text jobs steps message = some (es,p,count))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .vet) :
    ∃ y s report, Client.Exit t.processor a (ask text .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  obtain ⟨b,safe,_,_,selected⟩ := source hit
  have good := selected t.equipment more .vet (by simp) ready
  rw [← platform] at good
  have req : Client.Request (ask text .vet) (prepared text .vet).command .vet :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ := verification correct fair good req
  obtain ⟨rfl,ok⟩ := legal safe
  exact ⟨y,s,r,exit,shown,ok⟩

end Production.Standard.Packages.Stops
