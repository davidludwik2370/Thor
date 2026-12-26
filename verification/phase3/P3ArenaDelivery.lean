import P3ArenaCases
import P3HostTrace

/- Replay arena inputs through the ordinary theorem on the provisioned
   site. No assertion about the compiler or vet output is a premise. -/
namespace Production.Standard.Arena.Delivery
open PartC Reviewed Provision Installation.Floor
open ThorFrontResolve (spelling)
open Arena.Tests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {s : System} {p : Platform} {act : ThorShipPlan.Action}
    {a ab ar : Attempt} {text : String} {program : Blocks.Script}

theorem parsed (ready : Regular s p) (mode : Primary.member act)
    (raw : Blocks.read (Installation.Floor.root (win p)) (spelling text) = some program)
    (distinct : Reference.parse (spelling text) = none) :
    Parsed s.direct.equipment p (request p (spelling text) act)
      (prep p (spelling text) act) program := by
  have same : Origins.key (cwd (win p)) file = Installation.Floor.root (win p) := by
    cases win p <;> decide +kernel
  refine ⟨Provision.readable ready (Reference.Tests.byteValues _) (Provision.mode mode),?_,?_⟩
  · simp [Reference.readFile,prep,fileSource,plain ready mode,guard,file,distinct]
  · simp only [Blocks.recognize,prep,fileSource,plain ready mode]
    rw [← same] at raw
    simpa [guard,file] using raw

-- Distinct fair schedules and build histories for all three commands.
theorem together (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices)
    (raw : Blocks.read (Installation.Floor.root (win a.platform)) (spelling text) = some program)
    (unique : Reference.parse (spelling text) = none) (valid : program.errors = []) :
    Products s.direct a ab ar (request a.platform (spelling text) .vet)
      (request a.platform (spelling text) .build) (request a.platform (spelling text) .run)
      (cmd .run) (Flow.runtime (Blocks.run program) []) := by
  have vet : Primary.member .vet := by simp [Primary.member]
  have build : Primary.member .build := by simp [Primary.member]
  have run : Primary.member .run := by simp [Primary.member]
  have v := parsed ready vet raw unique
  have b := parsed ready build raw unique
  have r := parsed ready run raw unique
  exact Primary.joint (a := a) (ab := ab) (ar := ar) (x := request a.platform (spelling text) .vet)
    (y := request a.platform (spelling text) .build) (z := request a.platform (spelling text) .run)
    (i := prep a.platform (spelling text) .vet) (j := prep a.platform (spelling text) .build)
    (k := prep a.platform (spelling text) .run) (c := cmd .vet) (buildCmd := cmd .build)
    (runCmd := cmd .run) (unmonitored proof) (accepted v valid) fv bp rp fb fr
    ⟨v.entry,b.entry,rfl,rfl⟩ ⟨v.entry,r.entry,rfl,rfl⟩
    (ordinary vet _) (ordinary build _) (ordinary run _)

def ask (p : Platform) (text : String) := request p (spelling text)

theorem nestedCommands (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices) :
    Products s.direct a ab ar (ask a.platform nested .vet)
      (ask a.platform nested .build) (ask a.platform nested .run) (cmd .run)
      (Flow.runtime (Blocks.run (good (win a.platform))) []) :=
  together (text := nested) proof ready bp rp fv fb fr (nestedRead _)
    (by decide +kernel) (valid _).1

-- From the six duties alone a report on this input must not be safe.
-- A verifier may still decline to prove the counterexample.
theorem expiredVerdict (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (fair : Schedule.Fair a.choices) :
    ∃ y log n r, Client.Exit s.direct.processor a (ask a.platform expired .vet) (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ r.verdict ≠ .safe := by
  have member : Primary.member .vet := by simp [Primary.member]
  have test := parsed (text := expired) ready member (expiredRead _) (by decide +kernel)
  have fixed := accepted test (valid _).2
  have req := ordinary (p := a.platform) member (spelling expired)
  have duty := (Primary.exactTasks.mp (unmonitored proof)).vet a _ _ _ _ fair fixed req
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,shown,sound,_⟩ := Primary.vet duty req
  refine ⟨y,log,n,r,exit,duty.2 _ _ _ exit,shown,?_⟩
  intro safe
  rw [Vetting.Sound,safe] at sound
  exact cannotValidate _ sound.2.2.2

end Production.Standard.Arena.Delivery
