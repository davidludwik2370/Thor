import P3StageProofs
import P3PackageProofs
import P3PackageCases

namespace Production.Standard.Packages.Staged
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
open Reviewed.Tests (prepared ask)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

def raw := include_str "fixtures/staging/main.thor"
def entry := prepared raw
def input := entry .build
def w := Physical.effective (ask raw .build)
def sourceGraph := (probe w host input 1).getD ⟨[],[],[],[]⟩

theorem linkedRead : probe w host input 1 = some sourceGraph := by
  have ok : (probe w host input 1).isSome := by decide +kernel
  unfold sourceGraph
  cases h : probe w host input 1 <;> simp_all

def computed := Stage.replay 160 (Stage.schedule sourceGraph.code)
def proofRun := computed.getD ⟨[],[],[]⟩
def graph := {sourceGraph with code := proofRun.code}

theorem preparedCode : computed = some proofRun := by
  have ok : computed.isSome := by decide +kernel
  unfold proofRun
  cases h : computed <;> simp_all

theorem fixed {env : Scope.Equipment} (more : Source) {a} (act : a ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (entry a).command)) :
    Reviewed.standard env more host (ask raw a) =
      some ((entry a).settings host,.valid (runtime graph.runtime [])) := by
  have select : Scope.Entry env host (ask raw a) (entry a) := by
    refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,by simp [entry,prepared,Reference.Tests.selected],ready⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have eq : Reviewed.canonical (entry a) = input := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> rfl
  have other : Reference.readFile host (entry a) = none ∧
      Blocks.recognize host (entry a) = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have single : Calls.recognize host input = none := by decide +kernel
  have diskEq : Physical.effective (ask raw a) = w := by
    funext q
    cases q <;> rfl
  have hit : probe (Physical.effective (ask raw a)) host (Reviewed.canonical (entry a)) 1 =
      some sourceGraph := by rw [diskEq,eq]; exact linkedRead
  have clean : sourceGraph.code.flatMap (fun f => f.2.errors) = [] := by decide +kernel
  rw [chosen select other.1 other.2 (by rw [eq]; exact single) hit]
  have silent : proofRun.events = [] := by decide +kernel
  have seq : Calls.Mapping.enabled proofRun.code = false := by decide +kernel
  rw [Program.staged clean preparedCode,silent,Program.serial seq]
  rfl

def output := [Blocks.newline 6,Blocks.newline 9,Blocks.newline 10]

open Calls.Tests (initialState root supports)
open Blocks.Tests (initialHeap)

theorem begins (args stdin) :
    enter graph.runtime.machine (initial args stdin) = some (root graph.code stdin) :=
  initialState (fs := graph.code) (by decide +kernel) args stdin

theorem terminates (stdin) :
    Flow.finish 260 (root graph.code stdin) =
      some ⟨output,.returned [],(initialHeap stdin).shared⟩ := by
  have closed : Flow.finish 260 (root graph.code []) = some ⟨output,.returned [],Literal.initial⟩ := by decide +kernel
  change Flow.finish 260 (outside stdin (root graph.code [])) = _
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
    ∃ y s image, Client.Exit t.processor a (ask raw .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite output (.returned []) (initialHeap stdin).shared := by
  have good := fixed (env := t.equipment) more (a := .build) (by simp) ready
  have req : Client.Request (ask raw .build) (entry .build).command .build :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins args stdin) (terminates stdin) []
  exact publication (opt := (entry .build).settings host) (b := runtime graph.runtime [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask raw .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite output (.returned []) Literal.initial := by
  have good := fixed (env := t.equipment) more (a := .run) (by simp) ready
  have req : Client.Request (ask raw .run) (entry .run).command .run :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins [] []) (terminates []) []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (entry .run).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask raw .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  have good := fixed (env := t.equipment) more (a := .vet) (by simp) ready
  have req : Client.Request (ask raw .vet) (entry .vet).command .vet :=
    ⟨by decide +kernel,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (entry .vet).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal safe
  exact ⟨y,s,r,exit,shown,ok⟩

end Production.Standard.Packages.Staged
