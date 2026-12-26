import P3TypeProofs
import P3PackageCases

namespace Production.Standard.Packages.Polymorphic
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
open Reviewed.Tests (prepared)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

def raw := include_str "fixtures/specialize/main.thor"
def helper := include_str "fixtures/specialize/helper.thor"
def data := include_str "fixtures/specialize/models/data.thor"

def disk (src second models : String) : ThorShipReads.World
  | .binding "/p/." | .binding "/p" => some (.resolved "/p")
  | .binding "/p/models" => some (.resolved "/p/models")
  | .listing dir =>
    if dir = "/p" then some (.members ["helper.thor","main.thor"])
    else if dir = "/p/models" then some (.members ["data.thor"])
    else some .missing
  | .file dir name =>
    if dir = "/p" ∧ name = "main.thor" then some (.data (spelling src))
    else if dir = "/p" ∧ name = "helper.thor" then some (.data (spelling second))
    else if dir = "/p/models" ∧ name = "data.thor" then some (.data (spelling models))
    else some .missing
  | _ => some .missing

def ask (a : ThorShipPlan.Action) : Input :=
  ⟨"/p",[ThorShipPlan.name a],[],[],disk raw helper data⟩

def request (a : ThorShipPlan.Action) (src second : String) :=
  let x := prepared src a
  {x with entries := ⟨"/p","helper.thor",spelling second⟩::x.entries}

def entry (a : ThorShipPlan.Action) := request a raw helper
def input := entry .build
def w := Physical.effective (ask .build)
def sourceGraph := (probe w host input 3).getD ⟨[],[],[],[]⟩

theorem store (a) : Scope.Store (ask a) := by
  refine ⟨by simp [Scope.bytes,ask],by simp [ask],⟨["/p","/p/models"],?_⟩,
    ⟨[("/p","main.thor"),("/p","helper.thor"),("/p/models","data.thor")],?_⟩,?_⟩
  · intro dir names h
    simp only [Physical.effective,ask,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/models" <;> simp_all
  · intro dir name data h
    simp [Physical.effective,ask,disk,Physical.overrideAt] at h
    repeat' first | split at h
    all_goals simp_all <;> subst data <;> exact Reference.Tests.byteValues _
  · intro dir names h
    simp only [Physical.effective,ask,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/models" <;> simp_all
    all_goals
      subst names
      intro name mem
      first
      | (cases List.mem_singleton.mp mem; exact ⟨_,rfl⟩)
      | (rcases List.mem_cons.mp mem with rfl | tail
         · exact ⟨_,rfl⟩
         · cases List.mem_singleton.mp tail; exact ⟨_,rfl⟩)

theorem linkedRead : probe w host input 3 = some sourceGraph := by
  have ok : (probe w host input 3).isSome := by decide +kernel
  unfold sourceGraph
  cases h : probe w host input 3 <;> simp_all

def computed := Stage.replay 160 (Stage.schedule sourceGraph.code)
def proofRun := computed.getD ⟨[],[],[]⟩
def graph := {sourceGraph with code := proofRun.code}

theorem preparedCode : computed = some proofRun := by
  have ok : computed.isSome := by decide +kernel
  unfold proofRun
  cases h : computed <;> simp_all

theorem fixed {env : Scope.Equipment} (more : Source) {a} (act : a ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (entry a).command)) :
    Reviewed.standard env more host (ask a) =
      some ((entry a).settings host,.valid (runtime graph.runtime [])) := by
  have select : Scope.Entry env host (ask a) (entry a) := by
    refine ⟨?_,store _,by simp [entry,request,prepared,Reference.Tests.selected],ready⟩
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
  have diskEq : Physical.effective (ask a) = w := by
    funext q
    cases q <;> rfl
  have hit : probe (Physical.effective (ask a)) host (Reviewed.canonical (entry a)) 3 =
      some sourceGraph := by rw [diskEq,eq]; exact linkedRead
  have clean : sourceGraph.code.flatMap (fun f => f.2.errors) = [] := by decide +kernel
  rw [chosen select other.1 other.2 (by rw [eq]; exact single) hit]
  have silent : proofRun.events = [] := by decide +kernel
  have seq : Calls.Mapping.enabled proofRun.code = false := by decide +kernel
  rw [Program.staged clean preparedCode,silent,Program.serial seq]
  rfl

def output := [Blocks.newline 2,Blocks.newline 3,Blocks.newline 2]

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
    ∃ y s image, Client.Exit t.processor a (ask .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite output (.returned []) (initialHeap stdin).shared := by
  have good := fixed (env := t.equipment) more (a := .build) (by simp) ready
  have req : Client.Request (ask .build) (entry .build).command .build :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins args stdin) (terminates stdin) []
  exact publication (opt := (entry .build).settings host) (b := runtime graph.runtime [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite output (.returned []) Literal.initial := by
  have good := fixed (env := t.equipment) more (a := .run) (by simp) ready
  have req : Client.Request (ask .run) (entry .run).command .run :=
    ⟨by decide +kernel,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (begins [] []) (terminates []) []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (entry .run).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  have good := fixed (env := t.equipment) more (a := .vet) (by simp) ready
  have req : Client.Request (ask .vet) (entry .vet).command .vet :=
    ⟨by decide +kernel,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (entry .vet).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal safe
  exact ⟨y,s,r,exit,shown,ok⟩

end Production.Standard.Packages.Polymorphic
