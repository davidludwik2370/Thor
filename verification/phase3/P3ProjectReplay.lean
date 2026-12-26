import P3CalibrationCases
import P3Ordinary

/- Reusable multi-file calibration. Verify the raw command, the ordered
   selection, misses of all earlier readers, the import walk, mandatory
   checks, host schedule, output and final storage. Fuel is for finding
   evidence only. No timed-out calculation produces a theorem. -/
namespace Production.Standard.Packages.Replay
open PartC Flow
open RequestTests (host)
open Calls.Tests (root initialState)
open Blocks.Tests (initialHeap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

abbrev Files := List (String × String)

def world (fs : Files) : ThorShipReads.World
  | .binding "/p/." | .binding "/p" => some (.resolved "/p")
  | .listing dir => if dir == "/p" then some (.members (fs.map Prod.fst)) else some .missing
  | .file dir name => if dir == "/p" then
      match fs.lookup name with
      | some text => some (.data (ThorFrontResolve.spelling text))
      | none => some .missing
    else some .missing
  | _ => some .missing

def ask (fs : Files) (a : ThorShipPlan.Action) : Input := ⟨"/p",[ThorShipPlan.name a],[],[],world fs⟩
def input (fs : Files) (a : ThorShipPlan.Action) : Origins.Prepared :=
  ⟨"/p",[],[],⟨a,".",[],[],[]⟩,.package "/p" .entry,
    fs.map fun (name,text) => ⟨"/p",name,ThorFrontResolve.spelling text⟩⟩

theorem store (fs : Files) (a) : Production.Scope.Store (ask fs a) := by
  refine ⟨by simp [Production.Scope.bytes,ask],by simp [ask],⟨["/p"],?_⟩,
    ⟨fs.map (fun x => ("/p",x.1)),?_⟩,?_⟩
  · intro dir names h
    by_cases eq : dir = "/p" <;> simp [Physical.effective,ask,world,eq] at *
  · intro dir name data h
    by_cases eq : dir = "/p"
    · subst dir
      cases hit : fs.lookup name with
      | none => simp [Physical.effective,ask,world,Physical.overrideAt,hit] at h
      | some text =>
        simp [Physical.effective,ask,world,Physical.overrideAt,hit] at h
        subst data
        refine ⟨?_,Reference.Tests.byteValues _⟩
        obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp hit
        exact List.mem_map.mpr ⟨(name,text),by rw [e]; simp,rfl⟩
    · simp [Physical.effective,ask,world,Physical.overrideAt,eq] at h
  · intro dir names h
    by_cases eq : dir = "/p"
    · subst dir
      simp [Physical.effective,ask,world] at h
      subst names
      intro name mem
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
      obtain ⟨text,hit⟩ := Option.isSome_iff_exists.mp
        ((List.lookup_isSome_iff (l := fs) (k := p.1)).mpr ⟨p,pm,by simp⟩)
      exact ⟨ThorFrontResolve.spelling text,by simp [Physical.effective,ask,world,Physical.overrideAt,hit]⟩
    · simp [Physical.effective,ask,world,eq] at h

def modes : List ThorShipPlan.Action := [.build,.run,.vet]

def inspect (fs : Files) (n : Nat) : Option Program := do
  guard (!fs.isEmpty && (fs.map Prod.fst).Nodup)
  let x := ask fs .build
  let i := input fs .build
  guard (modes.all fun a =>
    let req := ask fs a
    let sel := input fs a
    decide (ThorShipReads.run (Physical.effective req) (Origins.prepare host (Origins.request req)) =
      some sel) && (Reference.readFile host sel).isNone && (Blocks.recognize host sel).isNone)
  guard (Calls.recognize host i).isNone
  probe (Physical.effective x) host i n

def trial (fs : Files) (n jobs steps : Nat) : Option (List Effect) := do
  let src ← inspect fs n
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay jobs (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  guard (!Calls.Mapping.enabled w.code)
  let result ← Flow.finish steps (root w.code [])
  guard (result.result == .returned [] && result.shared == Literal.initial)
  return result.output


variable {fs : Files} {n jobs steps : Nat} {out : List Effect} {g : Program}

theorem selection (hit : inspect fs n = some g)
    {env : Production.Scope.Equipment} (more : Source) {a : ThorShipPlan.Action}
    (member : a ∈ modes) (ready : env host (Production.Scope.profile host (input fs a).command)) :
    Reviewed.standard env more host (ask fs a) =
      (Flow.resolve (Physical.effective (ask fs a)) [] g.plan).map ((input fs a).settings host,·) := by
  simp [inspect,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨nonempty,_⟩,loaded,single,walk⟩ := hit
  obtain ⟨sel,scalar,block⟩ := loaded a member
  have entry : Production.Scope.Entry env host (ask fs a) (input fs a) :=
    ⟨sel,store _ _,by simpa [input] using nonempty,ready⟩
  have canon : Reviewed.canonical (input fs a) = input fs .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have same : Physical.effective (ask fs a) = Physical.effective (ask fs .build) := by
    funext q; cases q <;> rfl
  exact chosen entry scalar block (by rw [canon]; exact single) (n := n)
    (by rw [canon,same]; exact walk) more

structure Accepted (fs : Files) (out : List Effect) (steps : Nat) (g : Program) : Prop where
  verdict : ∀ {env : Production.Scope.Equipment} (more : Source) {act : ThorShipPlan.Action},
    act ∈ [.build,.run,.vet] → env host (Production.Scope.profile host (input fs act).command) →
    Reviewed.standard env more host (ask fs act) =
      some ((input fs act).settings host,.valid (runtime g.runtime []))
  hasMain : (g.code.lookup "main").isSome
  ran : Flow.finish steps (root g.code []) = some ⟨out,.returned [],Literal.initial⟩

theorem full (ok : trial fs n jobs steps = some out) : ∃ graph, Accepted fs out steps graph := by
  simp [trial,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,hit,clean,w,computed,⟨silent,main⟩,sequential,z,done,⟨returned,state⟩,rfl⟩ := ok
  have noErrors : p.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have found : (w.code.lookup "main").isSome := by simpa using main
  refine ⟨{p with code := w.code},?_,found,?_⟩
  · intro env more a member ready
    rw [selection hit more member ready, Program.staged noErrors computed,silent,Program.serial sequential]
    rfl
  · cases z
    simp_all

theorem Accepted.begins (e : Accepted fs out steps g) (args stdin) :
    enter g.runtime.machine (initial args stdin) = some (root g.code stdin) :=
  initialState (fs := g.code) e.hasMain args stdin

theorem Accepted.terminates (e : Accepted fs out steps g) (stdin) :
    Flow.finish steps (root g.code stdin) =
      some ⟨out,.returned [],(initialHeap stdin).shared⟩ := by
  change Flow.finish steps (outside stdin (root g.code [])) = _
  rw [changeInput,e.ran]
  rfl

theorem Accepted.safe (e : Accepted fs out steps g) : Vetting.Safe (memory g.runtime.machine) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨_,[],[],Flow.emptyInput,e.begins [] []⟩
  · rintro q ⟨args,stdin,_,h⟩
    rw [← Option.some.inj ((e.begins args stdin).symm.trans h)]
    exact ⟨_,_,e.terminates stdin⟩

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (ran : trial fs n jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : t.equipment host (Production.Scope.profile host (input fs .build).command)) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask fs .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .build) (by simp) ready
  have req : Client.Request (ask fs .build) (input fs .build).command .build :=
    ⟨rfl,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (e.begins args stdin) (e.terminates stdin) []
  exact publication (opt := (input fs .build).settings host) (b := runtime graph.runtime [])
    correct fair (by rw [platform]; exact good) req ret

theorem ran (ran : trial fs n jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : t.equipment host (Production.Scope.profile host (input fs .run).command)) :
    ∃ y s child, Client.Exit t.processor a (ask fs .run) (.done y) s 0 ∧
      s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .run) (by simp) ready
  have req : Client.Request (ask fs .run) (input fs .run).command .run :=
    ⟨rfl,rfl,rfl⟩
  have ret := checked (r := graph.runtime) (fun _ _ => rfl) (e.begins [] []) (e.terminates []) []
  obtain ⟨y,s,child,_,_,_,exit,children,_,_,_,result,_⟩ :=
    invocation (opt := (input fs .run).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req ret
  exact ⟨y,s,child,exit,children,result⟩

theorem vetted (ran : trial fs n jobs steps = some out)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : t.equipment host (Production.Scope.profile host (input fs .vet).command)) :
    ∃ y s report, Client.Exit t.processor a (ask fs .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode := by
  obtain ⟨graph,e⟩ := full ran
  have good := e.verdict (env := t.equipment) more (act := .vet) (by simp) ready
  have req : Client.Request (ask fs .vet) (input fs .vet).command .vet :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨y,s,n,r,exit,shown,_,legal,_⟩ :=
    verification (a := a) (opt := (input fs .vet).settings host) (b := runtime graph.runtime [])
      correct fair (by rw [platform]; exact good) req
  obtain ⟨rfl,ok⟩ := legal e.safe
  exact ⟨y,s,r,exit,shown,ok⟩



-- Do not conflate host failure or missing support with a mandatory
-- rejection. Require the full ordered list of static diagnostics.
def causes (fs : Files) (n : Nat) : Option (List Cause) := do
  let program ← inspect fs n
  return program.code.flatMap (fun f => f.2.errors)

theorem blocked {act c cs} (hit : causes fs n = some (c::cs))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ modes)
    (ready : t.equipment host (Production.Scope.profile host (input fs act).command)) :
    Reviewed.Denial t a (ask fs act) (c::cs) := by
  obtain ⟨g,h,actual⟩ := Option.bind_eq_some_iff.mp hit
  have errors : g.code.flatMap (fun f => f.2.errors) = c::cs := Option.some.inj actual
  have bad := selection (env := t.equipment) h more member ready
  rw [Program.plan,errors,Flow.resolve,Option.map_some] at bad
  have req : Client.Request (ask fs act) (input fs act).command act := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  rw [← platform] at bad
  exact Reviewed.denial correct fair bad member req

end Production.Standard.Packages.Replay
