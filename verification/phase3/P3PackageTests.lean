import P3PackageProofs
import P3CallCases

namespace Production.Standard.Packages.Tests
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
open Reviewed.Tests (prepared)
open Calls.Tests (prints)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

def raw := include_str "fixtures/modules/main.thor"
def arithmetic := include_str "fixtures/modules/calc/math.thor"
def leaf := include_str "fixtures/modules/leaf/base.thor"

def disk (src math tip : String) : ThorShipReads.World
  | .binding "/p/." | .binding "/p" => some (.resolved "/p")
  | .binding "/p/calc" => some (.resolved "/p/calc")
  | .binding "/p/calc/../leaf" | .binding "/p/leaf" => some (.resolved "/p/leaf")
  | .listing dir =>
    if dir = "/p" then some (.members ["main.thor"])
    else if dir = "/p/calc" then some (.members ["math.thor"])
    else if dir = "/p/leaf" then some (.members ["base.thor"])
    else some .missing
  | .file dir name =>
    if dir = "/p" ∧ name = "main.thor" then some (.data (spelling src))
    else if dir = "/p/calc" ∧ name = "math.thor" then some (.data (spelling math))
    else if dir = "/p/leaf" ∧ name = "base.thor" then some (.data (spelling tip))
    else some .missing
  | _ => some .missing

def ask (a : ThorShipPlan.Action) : Input :=
  ⟨"/p",[ThorShipPlan.name a],[],[],disk raw arithmetic leaf⟩

theorem store (a) : Scope.Store (ask a) := by
  refine ⟨by simp [Scope.bytes,ask],by simp [ask],⟨["/p","/p/calc","/p/leaf"],?_⟩,
    ⟨[("/p","main.thor"),("/p/calc","math.thor"),("/p/leaf","base.thor")],?_⟩,?_⟩
  · intro dir names h
    simp only [Physical.effective,ask,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/calc" <;> by_cases l : dir = "/p/leaf" <;> simp_all
  · intro dir name data h
    simp [Physical.effective,ask,disk,Physical.overrideAt] at h
    repeat' first | split at h
    all_goals simp_all <;> subst data <;> exact Reference.Tests.byteValues _
  · intro dir names h
    simp only [Physical.effective,ask,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/calc" <;> by_cases l : dir = "/p/leaf" <;> simp_all
    all_goals
      subst names
      intro name mem
      cases List.mem_singleton.mp mem
      exact ⟨_,rfl⟩

def input := prepared raw .build
def w := Physical.effective (ask .build)
def sourceGraph := (probe w host input 4).getD ⟨[],[],[],[]⟩

theorem linkedRead : probe w host input 4 = some sourceGraph := by
  have ok : (probe w host input 4).isSome := by decide +kernel
  unfold sourceGraph
  cases h : probe w host input 4 <;> simp_all

def computed := Stage.replay 160 (Stage.schedule sourceGraph.code)
def proofRun := computed.getD ⟨[],[],[]⟩
def graph := {sourceGraph with code := proofRun.code}

theorem preparedCode : computed = some proofRun := by
  have ok : computed.isSome := by decide +kernel
  unfold proofRun
  cases h : computed <;> simp_all

theorem fixed {env : Scope.Equipment} (more : Source) {a} (act : a ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared raw a).command)) :
    Reviewed.standard env more host (ask a) =
      some ((prepared raw a).settings host,.valid (runtime graph.runtime [])) := by
  have select : Scope.Entry env host (ask a) (prepared raw a) := by
    refine ⟨?_,store _,by simp [prepared,Reference.Tests.selected],ready⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have eq : Reviewed.canonical (prepared raw a) = input := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> rfl
  have other : Reference.readFile host (prepared raw a) = none ∧
      Blocks.recognize host (prepared raw a) = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have single : Calls.recognize host input = none := by decide +kernel
  have diskEq : Physical.effective (ask a) = w := by
    funext q
    cases q <;> rfl
  have hit : probe (Physical.effective (ask a)) host (Reviewed.canonical (prepared raw a)) 4 =
      some sourceGraph := by rw [diskEq,eq]; exact linkedRead
  have clean : sourceGraph.code.flatMap (fun f => f.2.errors) = [] := by decide +kernel
  rw [chosen select other.1 other.2 (by rw [eq]; exact single) hit]
  have silent : proofRun.events = [] := by decide +kernel
  have seq : Calls.Mapping.enabled proofRun.code = false := by decide +kernel
  rw [Program.staged clean preparedCode,silent,Program.serial seq]
  rfl

example : graph.code.map Prod.fst = ["main","calc.answer","calc.twice","leaf.bump"] := by
  decide +kernel
example : probe w host input 3 = none := by
  have h : (probe w host input 3).isNone := by decide +kernel
  exact Option.isNone_iff_eq_none.mp h
example (n) : probe w host input (4+n) = some sourceGraph := persists linkedRead n

def evaluate (rawCode : Calls.Package) : Option Answer := do
  let done ← Stage.replay 160 (Stage.schedule rawCode)
  let fs := done.code
  guard ((fs.flatMap (fun f => f.2.errors)).isEmpty)
  let q ← Flow.enter (Calls.machine fs) (initial [] [])
  Flow.finish 120 q

theorem prints21 : evaluate graph.code = prints 21 := by decide +kernel

open Calls.Tests (initialState root supports)
open Blocks.Tests (initialHeap)

theorem begins (args stdin) :
    enter graph.runtime.machine (initial args stdin) = some (root graph.code stdin) :=
  initialState (fs := graph.code) (by decide +kernel) args stdin

theorem terminates (stdin) :
    Flow.finish 120 (root graph.code stdin) =
      some ⟨[Blocks.newline 21],.returned [],(initialHeap stdin).shared⟩ := by
  have closed : Flow.finish 120 (root graph.code []) = prints 21 := by decide +kernel
  change Flow.finish 120 (outside stdin (root graph.code [])) = _
  rw [changeInput,closed]
  rfl

theorem safe : Vetting.Safe (memory graph.runtime.machine) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨_,[],[],Flow.emptyInput,begins [] []⟩
  · rintro q ⟨args,stdin,_,h⟩
    rw [← Option.some.inj ((begins args stdin).symm.trans h)]
    exact ⟨_,_,terminates stdin⟩

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite [Blocks.newline 21] (.returned []) (initialHeap stdin).shared := by
  have good := fixed (env := t.equipment) more (a := .build) (by simp) ready
  have req : Client.Request (ask .build) (prepared raw .build).command .build :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins args stdin) (terminates stdin) []
  exact publication (opt := (prepared raw .build).settings host) (b := runtime graph.runtime [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite [Blocks.newline 21] (.returned []) Literal.initial := by
  have good := fixed (env := t.equipment) more (a := .run) (by simp) ready
  have req : Client.Request (ask .run) (prepared raw .run).command .run :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins [] []) (terminates []) []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (prepared raw .run).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  have good := fixed (env := t.equipment) more (a := .vet) (by simp) ready
  have req : Client.Request (ask .vet) (prepared raw .vet).command .vet :=
    ⟨by decide +kernel,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (prepared raw .vet).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal safe
  exact ⟨y,s,r,exit,shown,ok⟩

end Production.Standard.Packages.Tests
