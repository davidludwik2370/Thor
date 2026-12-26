import P3VetReplay
import P3Input

/- Bind a command outcome to the same execution as the ordinary compiler.
   The toolchain observes link output, publication and child process creation
   separately. No rerun or unrelated successful process can stand in. -/
namespace Production.Client
open PartC Native
set_option autoImplicit false

def Exit (cpu : Processor) (a : Attempt) (x : Input) (result : Answer Target)
    (s : Record) (status : Int) :=
  ∃ binary last out, cpu.build a.platform Revision.sources buildArgs = some binary ∧
    Prefix cpu (cpu.start (initial Revision.sources a x binary)) (empty x) last s ∧
    cpu.step last = .exit status out ∧ finalize s status out = result

theorem observed {cpu a x y} (ok : evaluate cpu Revision.sources a x = .done y) :
    ∃ s n, Exit cpu a x (.done y) s n := by
  obtain ⟨bin,built,ran⟩ := executionRequired ok
  obtain ⟨last,log,n,out,path,exit,done⟩ := terminal ran _ _ _ rfl rfl
  exact ⟨log,n,bin,last,out,built,path,exit,done⟩

theorem sameTerminal {cpu : Processor} {q log last store n out}
    (prefix1 : Prefix cpu q log last store)
    (exit1 : cpu.step last = .exit n out) {last' store' n' out'}
    (prefix2 : Prefix cpu q log last' store')
    (exit2 : cpu.step last' = .exit n' out') :
    last = last' ∧ store = store' ∧ n = n' ∧ out = out' := by
  induction prefix1 with
  | here =>
    cases prefix2 with
    | here => rw [exit1] at exit2; cases exit2; exact ⟨rfl,rfl,rfl,rfl⟩
    | step moved _ | query moved _ => rw [exit1] at moved; contradiction
  | step moved rest ih | query moved rest ih =>
    cases prefix2 with
    | here => rw [moved] at exit2; contradiction
    | step other tail | query other tail =>
      rw [moved] at other
      cases other <;> exact ih exit1 tail

theorem unique {cpu a x r s n r' s' n'} (l : Exit cpu a x r s n) (h : Exit cpu a x r' s' n') :
    s = s' ∧ n = n' ∧ r = r' := by
  obtain ⟨bin,_,_,built,path,ended,rfl⟩ := l
  obtain ⟨other,_,_,also,path',ended',rfl⟩ := h
  cases Option.some.inj (built.symm.trans also)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := sameTerminal path ended path' ended'
  exact ⟨rfl,rfl,rfl⟩

-- These options affect reporting or cache use, never the language.
-- Only plain vet activates analysis here. --unverified=error changes
-- the exit policy and cannot be included in this set.
def presentation (action : ThorShipPlan.Action) (f : Argv.Field) : Bool :=
  match f.operand with
  | some v => (f.head == "--cache-dir" && !v.isEmpty) ||
      (f.head == "--diagnostic-format" && ["text","json"].contains v)
  | none => ["--no-cache","-json-errors"].contains f.head ||
      (action == .vet && ["--unverified","--unverified=show","--unverified=summary"].contains f.head)

-- Plain executable requests. The translation theorem continues to cover
-- other build modes, explicit lint-failure or editing policies and tests.
def ordinary (c : Argv.Command) :=
  (c.options.all fun f => presentation c.action f ||
    (["--odin","--output-dir"].contains f.head && f.operand.isSome)) &&
  (c.flags.all fun f => !(f.startsWith "-build-mode:" || f == "-no-entry-point" ||
     f.startsWith "-target:" || f.startsWith "-vet-" || f == "-vet"))

def Request (x : Input) (c : Argv.Command) (action : ThorShipPlan.Action) :=
  Argv.parse x.argv = some c ∧ ordinary c ∧ c.action = action

def outFlags (flags : List String) : List String :=
  flags.filterMap fun f => if f.startsWith "-out:" then some (f.drop 5).toString else none

def defaultPath (p : Platform) (cwd : String) :=
  let win := p.host.1 == "windows"
  Origins.key cwd ((Origins.components win cwd).2 ++ if win then ".exe" else "")

def placed (p : Platform) (x : Input) (c : Argv.Command) (file : String) : Prop :=
  match outFlags c.flags with
  | [] => c.action = .run ∨ file = defaultPath p x.cwd
  | [path] => file = Origins.absolute (p.host.1 == "windows") x.cwd path
  | _ => False

def Product (p : Platform) (x : Input) (c : Argv.Command) (tool : String)
    (s : Record) (image : Binary) :=
  image.path ≠ "" ∧ image.contents ≠ [] ∧ s.product = some image ∧
  placed p x c image.path ∧
  ∃ root flags env files, s.launches.getLast? = some ((tool,"build"::root::flags,env),files) ∧
    root ≠ "" ∧ ∃ out, outFlags flags = [out] ∧
      Origins.absolute (p.host.1 == "windows") x.cwd out = image.path

def Built (p : Platform) (x : Input) (c : Argv.Command) (tool : String) (s : Record) (n : Int) :=
  n = 0 ∧ s.issued ∧ s.children = [] ∧ s.reports = [] ∧
    ∃ image, Product p x c tool s image ∧ s.published = [image]

def Ran (p : Platform) (x : Input) (c : Argv.Command) (tool : String) (s : Record) (n : Int) :=
  n = 0 ∧ s.issued ∧ s.reports = [] ∧
    ∃ image, Product p x c tool s image ∧
      s.children = [⟨image,x.cwd,c.arguments,x.stdin,true,true⟩]

-- The compiler can hand off to a program that never returns. Its handoff
-- status is distinct from the final shell status. An explicit exit code
-- here is the platform-observable code, after OS normalization.
def shell : Observation → Option Int → Prop
  | .finite _ (.returned _) _, code => code = some 0
  | .finite _ (.exit n) _, code => code = some n
  | .finite _ (.trapped ..) _, code | .finite _ (.failed _) _, code =>
    ∃ n, code = some n ∧ n ≠ 0
  | .silent _, code | .infinite _, code => code = none

def entry (x : Input) (c : Argv.Command) : Context :=
  .start c.arguments ⟨[],[],[],[],[],x.stdin⟩

-- Require an actual continuation for every native observation. In
-- particular an empty continuation relation cannot explain a child exit.
def Waits (cpu : Processor) (a : Attempt) (x : Input) (c : Argv.Command)
    (log : Record) (child : Spawn) : Prop :=
  ∃ binary last out, cpu.build a.platform Revision.sources buildArgs = some binary ∧
    Prefix cpu (cpu.start (initial Revision.sources a x binary)) (empty x) last log ∧
    cpu.step last = .exit 0 out ∧
    ∀ o, cpu.execute a.platform child.image (entry x c) o →
      (∃ n, cpu.resume last child o n) ∧ ∀ n, cpu.resume last child o n → shell o n

theorem forwards {cpu a x c log child} (wait : Waits cpu a x c log child)
    {observed status bin st out}
    (built : cpu.build a.platform Revision.sources buildArgs = some bin)
    (path : Prefix cpu (cpu.start (initial Revision.sources a x bin)) (empty x) st log)
    (exit : cpu.step st = .exit 0 out)
    (ran : cpu.execute a.platform child.image (entry x c) observed)
    (done : cpu.resume st child observed status) : shell observed status := by
  obtain ⟨_,last,_,same,follow,finish,ok⟩ := wait
  cases Option.some.inj (built.symm.trans same)
  suffices st = last by
    subst st
    exact (ok observed ran).2 status done
  exact (sameTerminal path exit follow finish).1

def Vetted (src : Vetting.Source) (c : Argv.Command) (s : Record) (n : Int) :=
  s.vetting ∧ s.issued = false ∧ s.children = [] ∧ s.published = [] ∧
    ∃ r, s.reports = [r] ∧ Vetting.Sound src r n ∧
      (r.verdict = .safe → "-no-bounds-check" ∉ c.flags) ∧ Vetting.Replay.consistent c r

def Refused (s : Record) (n : Int) :=
  n ≠ 0 ∧ s.issued = false ∧ s.children = [] ∧ s.published = [] ∧ s.reports = []

theorem runOnce {p x c tool s n} (good : Ran p x c tool s n) :
    s.children.length = 1 ∧ ∀ child ∈ s.children, s.product = some child.image ∧
      child.argv = c.arguments ∧ child.cwd = x.cwd ∧ child.stdin = x.stdin ∧
      child.inheritStdout ∧ child.inheritStderr := by
  obtain ⟨_,_,_,image,prod,children⟩ := good
  rw [children]
  refine ⟨rfl,?_⟩
  intro child mem
  cases List.mem_singleton.mp mem
  exact ⟨prod.2.2.1,rfl,rfl,rfl,rfl,rfl⟩

theorem noStaleBuild {p x c tool s n} (good : Built p x c tool s n) :
    ∀ published ∈ s.published, s.product = some published := by
  obtain ⟨_,_,_,_,image,prod,files⟩ := good
  rw [files]
  intro out mem
  cases List.mem_singleton.mp mem
  exact prod.2.2.1

theorem noVerdictOnError {s n src m c} (bad : Refused s n) : ¬Vetted src c s m := by
  rintro ⟨_,_,_,_,_,report,_⟩
  rw [bad.2.2.2.2] at report
  contradiction

end Production.Client
