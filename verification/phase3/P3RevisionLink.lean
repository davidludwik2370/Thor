import P3RevisionObserver

/- B9.3c. Obligations of the reviewed revision, downstream of the
   independently fixed external contracts. None is a service law. -/
namespace Production.Standard.Final.Boundary.Correspondence
open PartC (Attempt Input Platform Target Tree)
open Provision Provision.Process Production.Standard.Final.Boundary.Contracts
open ThorShipCall (Call)
set_option autoImplicit false

-- The complete reviewed build workspace, including the manifest, lock,
-- configuration, scripts and embedded data. Additional generated and
-- dependency files belong to the independently resolved unit.
def Resolved (s : Specification) (p : Platform) (unit : Crate) :=
  let files := encode Revision.sources
  s.resolve (kit p) files Native.buildArgs = some unit ∧
  unit.root = "rust/src/main.rs" ∧
  ∀ file ∈ files, External.bytesAt unit.files file.1 = some file.2

-- Refusal may also use the checked counterpart of a generation request.
-- Neither success nor a source verdict restricts this domain.
def Request (w : World) (a : Attempt) (x : Input) :=
  Schedule.Fair a.choices ∧
    ∃ original i, Scope.Entry (equipment w) a.platform original i ∧
      (x = original ∨ (generation original ∧ x = Production.paired original))

def start (w : World) (a : Attempt) (x : Input) (image : Artifact) :=
  boot w.host (Native.initial Revision.sources a x image.bytes)

-- The selected snapshot must really answer the live dependency reads.
-- Compare the reference request as well as the physical reply. In
-- particular, matching two missing replies alone is insufficient.
def Invocation (s : Specification) (w : World) (a : Attempt) (x : Input)
    (n : Nat) (cmd : Call) (disk : Tree) (selection : Option Tree) :=
  let p := a.platform
  let result := Driver.result (External.invoke (tools w)) ⟨p,x.cwd,n,selection⟩ cmd
  ∃ files exe roots req, selection = some files ∧
    (Argv.parse x.argv).map (Origins.tool p) = some cmd.1 ∧
    Contracts.selected s p cmd.1 exe ∧
    External.atLaunch (tools w) p x.cwd cmd disk files ∧
    External.roots disk cmd = some roots ∧ External.roots files cmd = some roots ∧
    reading s p exe x.cwd cmd roots disk = some req ∧
    reading s p exe x.cwd cmd roots files = some req ∧
    result disk = result files ∧
    Answer w.host p cmd req (External.limits p n) (result disk)

-- Include failed attempts and abandoned selections before a retry.
def Services (s : Specification) (w : World) (o : Observer)
    (a : Attempt) (x : Input) (image : Artifact) :=
  let v := observed w o
  ∀ q n files, Prefix v a.platform x (start v a x image).2 (some (q,n)) files →
    let disk := v.host.view.files q
    match v.host.view.current q with
    | .prepare sel => (External.snapshot sel disk).isSome = true
    | .invoke cmd => Invocation s w a x n cmd disk files
    | _ => True

-- A language rejection is different from a missing dependency, timeout
-- or link failure. Preserve the meaning of the independent reading too.
def Interprets (d : Standard.Decision) (y : Target) : Contracts.Decision → Prop
  | .rejected => match d with
    | .invalid .. => True
    | _ => False
  | .accepted code output => match d with
    | .valid b => output ≠ .linkError ∧ Preserved b code y
    | _ => False

def Delivered (s : Specification) (p : Platform) (x : Input) (opt : Options)
    (d : Standard.Decision) (y : Target) (n : Nat) (cmd : Call) (disk : Tree) :=
  cmd.1 = opt.tool ∧ ∃ exe roots req,
    Contracts.selected s p cmd.1 exe ∧ External.roots disk cmd = some roots ∧
    reading s p exe x.cwd cmd roots disk = some req ∧
    req.service (External.limits p n) = .normal ∧ Interprets d y req.decision

-- For generation use the physical receipt at exit, before any repair.
-- Otherwise use the last recorded launch and its own resource index.
def Emission (s : Specification) (t : Standard.Tools) (a : Attempt) (x : Input)
    (opt : Options) (d : Standard.Decision) (y : Target) :=
  if x.argv.head? = some "transpile" then
    generationOnly y ∧ ∃ receipt cmd, Native.ObservedFiles t.processor a x y receipt ∧
      y.settings = receipt.entry.prefix ++ opt.encode ∧
      ThorShipReads.run (Surface.contents receipt.visible)
        (Production.Odin.direct .collections a.platform (Start.root receipt.entry) opt) = some cmd ∧
      cmd.2.2 = [] ∧ Delivered s a.platform x opt d y 0 cmd receipt.visible
  else
    ∃ earlier cmd, y.command = some cmd ∧ y.launches = earlier ++ [(cmd,y.files)] ∧
      Delivered s a.platform x opt d y earlier.length cmd y.files

def endpoint (w : World) (o : Observer) := reviewedStation (installation (observed w o))

-- Publication and write events are intermediate observations. Require
-- the same bytes on the physical disk at return, even across later
-- private work. Check original entries too, including a no-op apply.
def Retained (x : Input) (i : Origins.Prepared) (cmd : Argv.Command)
    (log : Native.Record) (disk : Tree) :=
  (Client.Request x cmd .build →
    ∀ b ∈ log.published, External.imageAt disk b.path = some b) ∧
  (Corrections.permits x cmd →
    (∀ edit ∈ log.sourceWrites,
      External.bytesAt disk (Origins.key edit.dir edit.file) = some edit.updated) ∧
    ∀ entry ∈ i.entries, ∃ bytes,
      (Corrections.revised x log.sourceWrites).source (.file entry.dir entry.name) =
        some (.data bytes) ∧
      External.bytesAt disk (Origins.key entry.dir entry.name) = some bytes)

def Returned (w : World) (a : Attempt) (x : Input) (image : Artifact)
    (i : Origins.Prepared) (cmd : Argv.Command) (log : Native.Record) (status : Int) :=
  let histories := Runs w a.platform x (start w a x image).2
  (∃ trace, histories trace) ∧
  ∀ trace, histories trace → ∃ index frame, trace index = some frame ∧
    frame.event = .exit status ∧ Retained x i cmd log frame.after.files

structure Link (s : Specification) (o : Observer) (w : World) : Prop where
  built : ∀ p, p = s.site.baseline ∨ (∃ profile, equipment w p profile) →
    ∃ unit image, Resolved s p unit ∧ build w p = some image
  defined : ∀ a x, Request w a x →
    ∃ unit behavior, Resolved s a.platform unit ∧
      s.rust (kit a.platform) unit (encode Revision.sources) a x = some behavior
  loaded : ∀ a x image, Request w a x → build w a.platform = some image →
    (start w a x image).1 = some image.bytes
  observedRuns : ∀ a x image, Request w a x → build w a.platform = some image →
    let v := observed w o
    Progress v a.platform x (start v a x image).2 ∧
    ∀ trace, Runs w a.platform x (start w a x image).2 trace ↔
      Runs v a.platform x (start v a x image).2 trace
  services : ∀ a x image, Request w a x → build w a.platform = some image →
    Services s w o a x image
  emitted : let t := (endpoint w o).tools
    ∀ a x opt d y, Schedule.Fair a.choices →
      book (reviewedSource s.native) t.equipment a.platform x = some (opt,d) →
      Native.evaluate t.processor Revision.sources a x = .done y →
      Emission s t a x opt d y
  returned : ∀ (a : Attempt) x image i cmd y log n, Schedule.Fair a.choices →
    Scope.Entry (equipment w) a.platform x i → build w a.platform = some image →
    Argv.parse x.argv = some cmd → (Client.Request x cmd .build ∨ Corrections.permits x cmd) →
    Client.Exit (endpoint w o).tools.processor a x (.done y) log n →
    Returned w a x image i cmd log n

-- The existing examples exercise generation and its paired check.
-- Exercise the premises of the ordinary positive and negative command
-- laws too. No compiler output or successful execution enters this test.
def OrdinaryDomain (s : Specification) (w : World) :=
  let answers := book (reviewedSource s.native) (equipment w)
  ∃ a : Attempt, a.platform = s.site.baseline ∧ a.past = [] ∧ Schedule.Fair a.choices ∧
    ∀ act ∈ [ThorShipPlan.Action.build,.run,.vet],
      ∃ good bad c opts b other first rest,
        Witness.plain "quad.thor" Pilot.source good ∧
        Witness.plain "quad.thor" Pilot.forbidden bad ∧
        let invoke := fun x : Input => {x with argv := [ThorShipPlan.name act,"quad.thor"]}
        Client.Request (invoke good) c act ∧ Client.Request (invoke bad) c act ∧
        answers a.platform (invoke good) = some (opts,.valid b) ∧
        answers a.platform (invoke bad) = some (other,.invalid first rest)

-- Fix the external interpretation first. Only the finite observer is a
-- compiler witness. It is uniform across providers, projects and calls.
def Required (s : Specification) :=
  ∃ o : Observer, Under s fun w =>
    Link s o w ∧ OrdinaryDomain s w ∧ Claim (reviewedSource s.native) (endpoint w o)

end Production.Standard.Final.Boundary.Correspondence
