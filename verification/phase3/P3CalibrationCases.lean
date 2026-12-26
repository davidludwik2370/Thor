import P3PackageProofs
import P3CallTests
import P3StageProofs

/- A reusable route from kernel evaluation of arbitrary input text to
   the ordinary command claims. Evidence has to come from the source
   readers, including import discovery and every earlier alternative.
   A timeout in a witness establishes no command claim. -/
namespace Production.Standard.Packages.Calibration
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (prepared ask)
open Calls.Tests (root initialState supports)
open Blocks.Tests (initialHeap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def single (text : String) := prepared text .build
def store (text : String) := Physical.effective (ask text .build)

def loaded (text : String) : Bool :=
  ([.build,.run,.vet] : List ThorShipPlan.Action).all fun act =>
    let x := ask text act
    decide (ThorShipReads.run (Physical.effective x) (Origins.prepare host (Origins.request x)) =
      some (prepared text act))

-- Preserve the ordinary direct-call reader's ABI, including the
-- replacement of its signatures after a required evaluation.
def direct (fs : Calls.Package) : Program := ⟨["main"],fs,[],[]⟩

theorem directPlan (fs : Calls.Package) : (direct fs).plan = Calls.plan fs := by rfl

-- Imports can include core:fmt. A project with additional files must
-- use the multi-file world rather than this one-file calibration.
def visit (text : String) : Option Program :=
  let i := single text
  if loaded text && (Reference.readFile host i).isNone &&
    (Blocks.recognize host i).isNone then
    match Calls.recognize host i with
    | some fs => some (direct fs)
    | none => probe (store text) host i 1
  else none

def trial (text : String) (jobs steps : Nat) : Option (List Effect) := do
  let src ← visit text
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay jobs (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  guard (!Calls.Mapping.enabled w.code)
  let result ← Flow.finish steps (root w.code [])
  guard (result.result == .returned [] && result.shared == Literal.initial)
  return result.output

def refusal (text : String) (jobs : Nat) : Option Cause := do
  let src ← visit text
  match src.code.flatMap (fun f => f.2.errors) with
  | [] => Stage.rejection jobs (Stage.schedule src.code)
  | [c] => some c
  | _ => none

variable {text : String} {src : Program} {act : ThorShipPlan.Action}

theorem entry {env : Scope.Equipment} (ok : loaded text) (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command)) :
    Scope.Entry env host (ask text act) (prepared text act) := by
  refine ⟨?_,Reference.Tests.store (Reference.Tests.byteValues _) _,
    by simp [prepared,Reference.Tests.selected],ready⟩
  exact of_decide_eq_true (List.all_eq_true.mp ok act member)

theorem first {env : Scope.Equipment} (more : Source)
    (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command))
    (hit : visit text = some src) :
    Reviewed.standard env more host (ask text act) =
      (Flow.resolve (store text) [] src.plan).map ((prepared text act).settings host,·) := by
  unfold visit at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨load,scalar⟩,block⟩ := ok
  have canon : Reviewed.canonical (prepared text act) = single text := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have same : Physical.effective (ask text act) = store text := by funext q; cases q <;> rfl
  rw [Reviewed.atEntry (entry load member ready) more,canon,same]
  unfold Reviewed.decideSource
  cases calls : Calls.recognize host (single text) with
  | some fs =>
    simp only [calls,Option.some.injEq] at hit
    rw [← hit,directPlan]
    simp only [scalar,Blocks.extend,block,Calls.extend,calls]
  | none =>
    simp only [calls] at hit
    simp only [scalar,Blocks.extend,block,Calls.extend,calls,sufficient hit]

structure Accepted (text : String) (out : List Effect) (steps : Nat) (g : Program) : Prop where
  verdict : ∀ {env : Scope.Equipment} (more : Source) {act : ThorShipPlan.Action},
    act ∈ [.build,.run,.vet] → env host (Scope.profile host (prepared text act).command) →
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.valid (runtime g.runtime []))
  hasMain : (g.code.lookup "main").isSome
  ran : Flow.finish steps (root g.code []) = some ⟨out,.returned [],Literal.initial⟩

variable {jobs steps : Nat} {out : List Effect} {g : Program}
theorem full (ok : trial text jobs steps = some out) : ∃ graph, Accepted text out steps graph := by
  simp [trial,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,hit,clean,w,computed,⟨silent,main⟩,sequential,z,done,⟨returned,state⟩,rfl⟩ := ok
  have noErrors : p.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have found : (w.code.lookup "main").isSome := by simpa using main
  refine ⟨{p with code := w.code},?_,found,?_⟩
  · intro env more a member ready
    rw [first more member ready hit, Program.staged noErrors computed,silent,Program.serial sequential]
    rfl
  · cases z
    simp_all

theorem Accepted.begins (e : Accepted text out steps g) (args stdin) :
    enter g.runtime.machine (initial args stdin) = some (root g.code stdin) :=
  initialState (fs := g.code) e.hasMain args stdin

theorem Accepted.terminates (e : Accepted text out steps g) (stdin) :
    Flow.finish steps (root g.code stdin) =
      some ⟨out,.returned [],(initialHeap stdin).shared⟩ := by
  change Flow.finish steps (outside stdin (root g.code [])) = _
  rw [changeInput,e.ran]
  rfl

theorem Accepted.safe (e : Accepted text out steps g) : Vetting.Safe (memory g.runtime.machine) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨_,[],[],Flow.emptyInput,e.begins [] []⟩
  · rintro q ⟨args,stdin,_,h⟩
    rw [← Option.some.inj ((e.begins args stdin).symm.trans h)]
    exact ⟨_,_,e.terminates stdin⟩

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (ran : trial text jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask text .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .build) (by simp) ready
  have req : Client.Request (ask text .build) (prepared text .build).command .build :=
    ⟨rfl,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (e.begins args stdin) (e.terminates stdin) []
  exact publication (opt := (prepared text .build).settings host) (b := runtime graph.runtime [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (ran : trial text jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .run) :
    ∃ y s child, Client.Exit t.processor a (ask text .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .run) (by simp) ready
  have req : Client.Request (ask text .run) (prepared text .run).command .run :=
    ⟨rfl,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (e.begins [] []) (e.terminates []) []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (prepared text .run).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (ran : trial text jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t text .vet) :
    ∃ y s report, Client.Exit t.processor a (ask text .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .vet) (by simp) ready
  have req : Client.Request (ask text .vet) (prepared text .vet).command .vet :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (prepared text .vet).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal e.safe
  exact ⟨y,s,r,exit,shown,ok⟩


theorem refused {c : Cause} (denial : refusal text jobs = some c)
    {env : Scope.Equipment} (more : Source) (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command)) :
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.invalid c []) := by
  obtain ⟨program,hit,detail⟩ := Option.bind_eq_some_iff.mp denial
  rw [first more member ready hit]
  unfold Program.plan
  cases errors : program.code.flatMap (fun f => f.2.errors) with
  | nil =>
    rw [errors] at detail
    simp only [Stage.rejects detail,Option.map_some]
  | cons front rest =>
    cases rest with
    | nil =>
      rw [errors] at detail
      cases detail
      rfl
    | cons =>
      rw [errors] at detail
      contradiction

theorem reportAt {t : Tools} {more : Source} {a : Attempt} {act} {atRead : Cause}
    (bad : Reviewed.standard t.equipment more host (ask text act) =
      some ((prepared text act).settings host,.invalid atRead []))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [atRead] ∧ OriginalReport (ask text act) ds ∧
      Client.Exit t.processor a (ask text act) (.refused ds) log n ∧ Client.Refused log n := by
  rw [← platform] at bad
  have req : Client.Request (ask text act) (prepared text act).command act := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,report⟩ := correct.invalid _ _ _ _ _ fair bad
  obtain ⟨ds,log,n,failed,original,exited,refusal⟩ := correct.rejected _ _ _ _ _ _ _ fair bad member req
  rcases report with ⟨other,denied,why,_⟩ | ⟨generationOnly,_⟩
  · rw [failed] at denied
    cases denied
    exact ⟨ds,log,n,why,original,exited,refusal⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;>
      simp [generation,ask,Reference.Tests.request,ThorShipPlan.name] at generationOnly

theorem blocked {t : Tools} {more : Source} {a : Attempt} {act} {atRead : Cause}
    (denial : refusal text jobs = some atRead)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : Calls.Tests.supports t text act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [atRead] ∧ OriginalReport (ask text act) ds ∧
      Client.Exit t.processor a (ask text act) (.refused ds) log n ∧ Client.Refused log n := by
  exact reportAt (refused denial (env := t.equipment) more member ready) correct platform fair member

end Production.Standard.Packages.Calibration
