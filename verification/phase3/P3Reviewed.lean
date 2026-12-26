import P3PackageLink
import P3WorkerRuntime
import P3NumberRuntime

/- The actual worksheet uses this binding. Further rules supply a source
   plan, not a partial map of desired compiler results. -/
namespace Production.Standard.Reviewed
open PartC
set_option autoImplicit false

-- Runtime arguments belong to the entry context. The five plain
-- commands observe one project semantics. Keep the original command
-- for native settings, tool support, launch and delivery obligations.
def canonical (i : Origins.Prepared) : Origins.Prepared :=
  let c := i.command
  if [.build,.run,.vet,.check,.transpile].contains c.action && c.options.all (Client.presentation c.action) &&
      c.flags.all (fun flag => (Argv.collection flag).isSome) then
    {i with command := {c with action := .build, options := [], arguments := []}}
  else i

def sharedSource (more : Flow.Source) : Flow.Source := fun p i =>
  Calls.extend (Packages.extend (Workers.extend (Numbers.extend more))) p (canonical i)

noncomputable def standard (env : Scope.Equipment) (more : Flow.Source) : Book :=
  Reference.extend env (Flow.book env (Blocks.extend (sharedSource more)))

theorem scalar {env p x input f} (used : Reference.Applies env p x input f)
    (more : Flow.Source) :
    standard env more p x = some (input.settings p,.valid (Reference.scalar f)) :=
  Reference.fixed used _

theorem afterScalar {env p x input} (e : Scope.Entry env p x input)
    (other : Reference.readFile p input = none) (more : Flow.Source) :
    standard env more p x =
      (Flow.resolve (Physical.effective x) [] (Blocks.extend (sharedSource more) p input)).map
        (input.settings p,·) := by
  rw [standard,Reference.elsewhere _ _,Flow.selected e]
  rintro src f ⟨same,hit⟩
  cases Option.some.inj (e.1.symm.trans same.1)
  rw [other] at hit
  contradiction

theorem domain {env more p x} : (standard env more p x).isSome ↔
    ∃ input, Scope.Entry env p x input ∧
      ((Reference.readFile p input).isSome ∨
       ¬Flow.Infinite (Physical.effective x) (Blocks.extend (sharedSource more) p input)) := by
  by_cases h : ∃ z : Origins.Prepared × ThorScalar.File, Reference.Applies env p x z.1 z.2
  · obtain ⟨⟨input,f⟩,used⟩ := h
    rw [scalar used]
    exact iff_of_true rfl ⟨input,used.1,.inl (by rw [used.2]; rfl)⟩
  · rw [standard,Reference.elsewhere (fun i f a => h ⟨(i,f),a⟩),Flow.admitted]
    refine ⟨fun ⟨i,e,n⟩ => ⟨i,e,.inr n⟩,?_⟩
    rintro ⟨i,e,yes | no⟩
    · obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp yes
      exact (h ⟨(i,f),e,hit⟩).elim
    · exact ⟨i,e,no⟩

structure Parsed (env : Scope.Equipment) (p : Platform) (x : Input)
    (input : Origins.Prepared) (script : Blocks.Script) : Prop where
  entry : Scope.Entry env p x input
  other : Reference.readFile p input = none
  body : Blocks.recognize p input = some script

variable {env : Scope.Equipment} {more : Flow.Source} {p : Platform} {x : Input}
variable {input : Origins.Prepared} {script : Blocks.Script}

theorem accepted (parsed : Parsed env p x input script) (good : script.errors = [])
    (rest : Flow.Source) :
    standard env rest p x = some (input.settings p,.valid (Flow.runtime (Blocks.run script) [])) := by
  rw [afterScalar parsed.entry parsed.other]
  simp [Blocks.extend,parsed.body,Blocks.plan,good,Flow.resolve]

theorem rejected (parsed : Parsed env p x input script) {c cs} (bad : script.errors = c::cs)
    (rest : Flow.Source) :
    standard env rest p x = some (input.settings p,.invalid c cs) := by
  rw [afterScalar parsed.entry parsed.other]
  simp [Blocks.extend,parsed.body,Blocks.plan,bad,Flow.resolve]

variable {t : Tools} {a : Attempt} {cmd : Argv.Command}

-- Independent of whether a checked command uses the fast path or cache.
-- One witness ties the actual program launch to the specified run.
theorem run (correct : Correct (standard t.equipment more) t)
    (fair : Schedule.Fair a.choices) (parsed : Parsed t.equipment a.platform x input script)
    (good : script.errors = []) (request : Client.Request x cmd .run) :
    ∃ y log child, Client.Exit t.processor a x (.done y) log 0 ∧ log.children = [child] ∧
      Client.Waits t.processor a x cmd log child ∧
      (∃ o, t.processor.execute a.platform child.image (Client.entry x cmd) o) ∧
      ∀ o, t.processor.execute a.platform child.image (Client.entry x cmd) o →
        (Flow.runtime (Blocks.run script) []).may (Client.entry x cmd) (backMap y o) := by
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,image,_,one⟩,permit,exec⟩ :=
    correct.run a x _ _ cmd fair (accepted parsed good more) request
  let child : Native.Spawn := ⟨image,x.cwd,cmd.arguments,x.stdin,true,true⟩
  obtain ⟨ex,wait⟩ := exec child (by rw [one]; exact List.mem_singleton_self _)
  obtain ⟨existsRun,allowed,_⟩ := ex cmd.arguments ⟨[],[],[],[],[],x.stdin⟩ permit
  exact ⟨y,log,child,exit,one,wait,existsRun,allowed⟩

theorem build (correct : Correct (standard t.equipment more) t)
    (fair : Schedule.Fair a.choices) (parsed : Parsed t.equipment a.platform x input script)
    (good : script.errors = []) (request : Client.Request x cmd .build) :
    ∃ y log image, Client.Exit t.processor a x (.done y) log 0 ∧ log.published = [image] ∧
      Executable t a (Flow.runtime (Blocks.run script) []) y image := by
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,_,image,_,one⟩,_,exec⟩ :=
    correct.build a x _ _ cmd fair (accepted parsed good more) request
  exact ⟨y,log,image,exit,one,exec image (by rw [one]; simp)⟩

-- A safe verdict rules out the undefined suffix of every startup.
-- An unsafe verdict supplies a feasible execution up to the violation.
def Honest (m : Flow.Machine) (report : Native.Report) (status : Int) :=
  Vetting.Sound (Flow.memory m) report status ∧
  (report.verdict = .safe → ∀ q o, Flow.Entry m q →
    (Flow.Allows m q o ↔ Observed (Flow.motion m) q o)) ∧
  (report.verdict = .unsafeCode → ∃ q es r,
    Flow.Entry m q ∧ Steps (Flow.motion m) q es r ∧ Flow.Fault m r)

theorem vet (correct : Correct (standard t.equipment more) t)
    (fair : Schedule.Fair a.choices) (parsed : Parsed t.equipment a.platform x input script)
    (good : script.errors = []) (request : Client.Request x cmd .vet) :
    ∃ y log n report, Client.Exit t.processor a x (.done y) log n ∧
      log.reports = [report] ∧ Honest (Blocks.machine script) report n := by
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,report,shown,ok,_⟩ :=
    correct.vet a x _ _ cmd fair (accepted parsed good more) request
  refine ⟨y,log,n,report,exit,shown,ok,?_,?_⟩
  · intro eq q o entry
    rw [Vetting.Sound,eq] at ok
    exact Flow.soundStartup _ ok.2.2.2 entry
  · intro eq
    rw [Vetting.Sound,eq] at ok
    exact Flow.actualFailure _ ok.2

end Production.Standard.Reviewed
