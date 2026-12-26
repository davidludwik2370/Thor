import P3CallProofs
import P3SameProjectTests

namespace Production.Standard.Calls.Tests
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
open Reviewed.Tests (installed ask prepared)
open Blocks.Tests (file initialHeap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def raw := include_str "fixtures/calls.thor"
def stale := include_str "fixtures/call_stale.thor"
def input (text : String) := prepared text .build
def pkg (text : String) := (recognize host (input text)).getD []
def valid := pkg raw
def invalid := pkg stale

theorem read {s} (hit : (recognize host (input s)).isSome) :
    recognize host (input s) = some (pkg s) := by
  unfold pkg
  cases h : recognize host (input s) <;> simp_all

theorem safeRead : recognize host (input raw) = some valid := read (by decide +kernel)
theorem staleRead : recognize host (input stale) = some invalid := read (by decide +kernel)

theorem fixed {env : Production.Scope.Equipment} (more : Source) {s a} (caseOf : s ∈ [raw,stale])
    (act : a ∈ [.build,.run,.vet])
    (ready : env host (Production.Scope.profile host (prepared s a).command)) :
    Reviewed.standard env more host (ask s a) =
      some ((prepared s a).settings host,.valid (runtime (run (pkg s)) [])) := by
  have known : recognize host (input s) = some (pkg s) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at caseOf
    rcases caseOf with rfl|rfl
    · exact safeRead
    · exact staleRead
  have canonical : Reviewed.canonical (prepared s a) = input s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> rfl
  have select : Production.Scope.Entry env host (ask s a) (prepared s a) := by
    refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,by simp [prepared,Reference.Tests.selected],ready⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act caseOf
    rcases act with rfl|rfl|rfl <;> rcases caseOf with rfl|rfl <;> decide +kernel
  have other : Reference.readFile host (prepared s a) = none ∧ Blocks.recognize host (prepared s a) = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act caseOf
    rcases act with rfl|rfl|rfl <;> rcases caseOf with rfl|rfl <;> decide +kernel
  have clean : (pkg s).flatMap (fun f => f.2.errors) = [] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at caseOf
    rcases caseOf with rfl|rfl <;> decide +kernel
  rw [selected select other.1 other.2 (canonical.symm ▸ known : recognize host (Reviewed.canonical (prepared s a)) = some (pkg s))]
  have plain : (Stage.locations (pkg s)).isEmpty = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at caseOf
    rcases caseOf with rfl|rfl <;> decide +kernel
  have sequential : Mapping.enabled (pkg s) = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at caseOf
    rcases caseOf with rfl|rfl <;> decide +kernel
  simp only [plan,clean,Stage.schedule,plain,↓reduceIte,Stage.plan,resolve,Option.map,
    Mapping.serial sequential]

def start (fs : Package) : State :=
  (Calls.enter fs (initial [] [])).getD ⟨⟨[],[],[],false⟩,[]⟩
def root (fs : Package) (stdin : ThorInput.Bytes) : Config (machine fs) :=
  (initialHeap stdin,start fs)

theorem initialState {fs} (hasMain : (fs.lookup "main").isSome) (args stdin) :
    Flow.enter (machine fs) (initial args stdin) = some (root fs stdin) := by
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp hasMain
  simp only [Flow.enter,initial,machine,Calls.enter,h,root,start,Option.getD,Option.map]
  rfl

def result (stdin : ThorInput.Bytes) : Answer :=
  ⟨[Blocks.newline 2,Blocks.newline 3,Blocks.newline 29],.returned [],(initialHeap stdin).shared⟩

theorem answer (stdin) : finish 210 (root valid stdin) = some (result stdin) := by
  have closed : finish 210 (root valid []) = some (result []) := by decide +kernel
  change finish 210 (outside stdin (root valid [])) = _
  rw [changeInput,closed]
  rfl

theorem begins (args stdin) :
    Flow.enter (machine valid) (initial args stdin) = some (root valid stdin) :=
  initialState (by decide +kernel) args stdin

theorem safe : Vetting.Safe (memory (machine valid)) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨_,[],[],Flow.emptyInput,begins [] []⟩
  · rintro q ⟨args,stdin,_,h⟩
    rw [← Option.some.inj ((begins args stdin).symm.trans h)]
    exact ⟨_,_,answer stdin⟩

theorem only (args stdin o) :
    (runtime (run valid) []).may (initial args stdin) o ↔
      o = .finite (result stdin).output (.returned []) (initialHeap stdin).shared := by
  constructor
  · rintro ⟨q,first,allowed⟩
    cases Option.some.inj ((begins args stdin).symm.trans first)
    exact exclusive (fun _ _ => rfl) (answer _) allowed
  · rintro rfl
    exact ⟨_,begins args stdin,Or.inl (observed (answer stdin))⟩

-- Swapping argument evaluation, preserving the wrong actual order,
-- or executing either suppressed branch is observably different.
example : ¬(runtime (run valid) []).may (initial [] [])
    (.finite [Blocks.newline 3,Blocks.newline 2,Blocks.newline 29] (.returned []) Literal.initial) := by
  rw [only]
  intro h
  have diff : [Blocks.newline 3,Blocks.newline 2,Blocks.newline 29] ≠
      (result []).output := by decide +kernel
  exact diff (Observation.finite.inj h).1

def trace : List Site := [(file,40,139),(file,58,72),(file,53,54),(file,77,78),
  (file,91,100),(file,110,118),(file,187,193)]

theorem staleArgument : Vetting.Failure (memory (machine invalid)) trace := by
  have bad : violation 45 (root invalid []) [] = some trace := by decide +kernel
  exact failed (.start ⟨[],[],Flow.emptyInput,initialState (by decide +kernel) [] []⟩) bad

example : ¬Vetting.Safe (memory (machine invalid)) :=
  fun h => Vetting.incompatible h staleArgument

end Production.Standard.Calls.Tests

namespace Production.Standard.Calls.Tests
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask prepared)
open Blocks.Tests (initialHeap)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

-- No assumption of acceptance, safety, termination, output, or verdict
-- from the compiler. The proof inputs are the general theorem, a
-- supported installation and a fair schedule for the original command.
variable {t : Tools} {more : Flow.Source} {a : Attempt}
def supports (t : Tools) (text : String) (act : ThorShipPlan.Action) :=
  t.equipment host (Production.Scope.profile host (prepared text act).command)

theorem built (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask raw .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite [Blocks.newline 2,Blocks.newline 3,Blocks.newline 29]
          (.returned []) (initialHeap stdin).shared := by
  have good := fixed (env := t.equipment) more (s := raw) (a := .build) (by simp) (by simp) ready
  have req : Client.Request (ask raw .build) (prepared raw .build).command .build :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := run valid) (fun _ _ => rfl) (begins args stdin) (answer stdin) []
  exact publication (opt := (prepared raw .build).settings host) (b := runtime (run valid) []) correct fair (by rw [platform]; exact good) req ret

theorem unsafeReport (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t stale .vet) :
    ∃ y s n report, Client.Exit t.processor a (ask stale .vet) (.done y) s n ∧
      s.reports = [report] ∧ report.verdict ≠ .safe ∧
      Vetting.Sound (memory (machine invalid)) report n := by
  have good := fixed (env := t.equipment) more (s := stale) (a := .vet) (by simp) (by simp) ready
  have req : Client.Request (ask stale .vet) (prepared stale .vet).command .vet :=
    ⟨by decide +kernel,rfl,rfl⟩
  have h := verification (a := a) (opt := (prepared stale .vet).settings host)
    (b := runtime (run invalid) []) correct fair (by rw [platform]; exact good) req
  obtain ⟨y,s,n,r,exit,shown,sound,_,alternative⟩ := h
  exact ⟨y,s,n,r,exit,shown,alternative _ staleArgument,sound⟩

end Production.Standard.Calls.Tests

namespace Production.Standard.Calls.Tests
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask prepared)
set_option autoImplicit false

theorem ran {t : Tools} {more : Source} {a : Attempt}
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child last bin, Client.Exit t.processor a (ask raw .run) (.done y) s 0 ∧
      s.children = [child] ∧
      Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a (ask raw .run) bin))
        (Native.empty (ask raw .run)) last s ∧
      let out := Observation.finite [Blocks.newline 2,Blocks.newline 3,Blocks.newline 29]
        (.returned []) Literal.initial
      (∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔ o = out) ∧
      ∀ n, t.processor.resume last child out n ↔ n = some 0 := by
  have good := fixed (env := t.equipment) more (s := raw) (a := .run) (by simp) (by simp) ready
  have req : Client.Request (ask raw .run) (prepared raw .run).command .run :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := run valid) (fun _ _ => rfl) (begins [] []) (answer []) []
  obtain ⟨y,s,child,last,bin,_,exit,spawn,_,path,_,resultEq,resume⟩ :=
    invocation (opt := (prepared raw .run).settings host) (b := runtime (run valid) [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,last,bin,exit,spawn,path,resultEq,resume⟩

end Production.Standard.Calls.Tests
