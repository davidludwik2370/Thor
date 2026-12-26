import P3DriverProofs
import P3Discovery
import P3Inventory

namespace Production.Load.Bound
open PartC Physical
open ThorShipReads (World run capture)
open ThorFrontDiscovery (Image Entry)
set_option autoImplicit false
set_option maxHeartbeats 1700000

-- This discriminates a translation invocation from requests for help,
-- metadata and administration. It inspects only the original command.
def launches (x : Input) (cmd : Argv.Command) : Prop :=
  ThorJoinEntry.classify (ThorShipPlan.name cmd.action) x.argv.tail
    cmd.flagsForSelection (cmd.flags.any (["--help","-h","-help","-full"].contains ·)) true =
      .translate (ThorJoinPlan.route cmd.action)

def job (p : Platform) (x : Input) (src : Origins.Prepared) : ThorShipInput.Request :=
  ⟨src.command.action,p.host,src.command.flagsForSelection,(src.settings p).collections,x.overlays⟩

theorem selectedJob {p x src}
    (entry : run (effective x) (Origins.prepare p (Origins.request x)) = some src)
    (go : launches x src.command) :
    request p x (options p src) = some (job p x src) := by
  have parsed : Argv.parse x.argv = some src.command := (Origins.prepared entry).1
  have first := Argv.action parsed
  unfold launches at go
  unfold request
  cases h : x.argv with
  | nil => rw [h] at first; contradiction
  | cons cmd args =>
    rw [h] at first go
    have same : cmd = ThorShipPlan.name src.command.action := Option.some.inj first
    subst cmd
    have listed : (ThorJoinPlan.actions.find? fun k =>
        ThorShipPlan.name k == ThorShipPlan.name src.command.action) = some src.command.action := by
      cases src.command.action <;> decide +kernel
    simp at go
    simp only [listed,bind,Option.bind_some]
    simp [options,Origins.Prepared.settings,go,job,guard]

def session (p : Platform) (x : Input) (src : Origins.Prepared) (img : ThorFrontDiscovery.Image)
    (log : ThorShipReads.Trace) : Session :=
  ⟨x,src.root,(src.settings p).tool,job p x src,img,Imports.library p src.root,log⟩

theorem starts {p x src img}
    (entry : run (effective x) (Origins.prepare p (Origins.request x)) = some src)
    (go : launches x src.command)
    (config : Syntax.config p x src = some img) (fail : Early) :
    ∃ log, capture (effective x) (Origins.prepare p (Origins.request x)) = some (src,log) ∧
      readOptions (driver fail) p x = some (session p x src img log) := by
  have selected := selectedJob entry go
  rw [← ThorShipReads.agreement] at entry
  obtain ⟨⟨s,log⟩,read,eq⟩ := Option.map_eq_some_iff.mp entry
  change s = src at eq
  subst s
  refine ⟨log,read,?_⟩
  change Imports.setup (job p x src) = some img at config
  simp only [readOptions,observe,read,Option.map_some,bind,Option.bind_some,selected,config]
  rfl

-- A successful independent derivation reaches precisely its original
-- files, settings and packets through the bound selection machine. No
-- assumption of pass success, compiler acceptance or timeout bound.
theorem available {a : Attempt} {x src ts}
    (entry : run (effective x) (Origins.prepare a.platform (Origins.request x)) = some src)
    (go : launches x src.command) (parsed : Syntax.Project a.platform x ts) (fail : Early) :
    ∃ s, execute (loader (driver fail)) a x = .done s ∧
      Syntax.trees s.image s.image.disk = some ts ∧
      s.boundsPerFile = policies src.command s.image s.image.disk ∧
      s.flags = invocation x ∧ s.sdk = a.platform.sdk ∧ ThorShipReads.valid (effective x) s.observations := by
  obtain ⟨other,img,q,read,config,walk,closed,trees⟩ := parsed
  have eq := Option.some.inj (read.symm.trans entry)
  subst other
  obtain ⟨log,_,beginAt⟩ := starts read go config fail
  let start := session a.platform x src img log
  obtain ⟨log',arrive⟩ := liftWalk (s := start) walk (driver fail) a
  let queue : Queue := ⟨start,q,log'⟩
  let aux : Settings := ⟨policies src.command img q.sources,[]⟩
  let snap := assemble a.platform queue aux []
  have settingsRead : readSettings (driver fail) queue = some (aux,[]) := by
    have args : Argv.parse x.argv = some src.command := (Origins.prepared read).1
    change Imports.setup (job a.platform x src) = some img at config
    have exactTable := covered (scanned walk) src.command
    change capture (effective x) (settings x.argv (job a.platform x src) q.sources) = _
    simp [settings,args,config,exactTable,aux,capture]
  have delivered : execute (loader (driver fail)) a x = .done snap := by
    apply reached
    refine .next (t := State.directory (enqueue start)) ?_ (arrive _ ?_)
    · simp [loader,step,beginAt,start]
    refine .next (t := State.resources queue) ?_
      (.next (t := State.prepared queue aux []) ?_ (.halt rfl))
    · simp [loader,step,queue,closed]
    · unfold readSettings at settingsRead
      simp [loader,step,settingsRead]
  exact ⟨snap,delivered,trees,rfl,rfl,rfl,(collected delivered).2.2.2.2.1⟩

end Production.Load.Bound
