import P3Provision
import P3Floor
import P3BlockTests

/- Construct actual raw requests for every declared station, including
   a valid request and a mandatory refusal for each ordinary command.
   These facts do not assume any service proof or compiler result. -/
namespace Production.Standard.Provision
open PartC Installation.Floor Reviewed
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

variable {s : System} {p : Platform} {act : ThorShipPlan.Action}

def Regular (s : System) (p : Platform) :=
  Ready s.depot.registry p (defaultTool p) ∧
    ["amd64","arm64","aarch64"].contains p.host.2

theorem home (s : System) : Regular s s.depot.site :=
  ⟨s.depot.defaultReady,s.depot.width⟩

def request (p : Platform) (raw : ThorInput.Bytes) := fileInput (win p) raw
def prep (p : Platform) (raw : ThorInput.Bytes) := fileSource (win p) raw

theorem mode (h : Primary.member act) : act ∈ Installation.modes := by
  simp [Primary.member] at h
  rcases h with rfl|rfl|rfl <;> simp [Installation.modes]

theorem ordinary (h : Primary.member act) (raw) :
    Client.Request (request p raw act) (cmd act) act := by
  refine ⟨(argsOk (mode h)).1,?_,rfl⟩
  rfl

theorem readable (ready : Regular s p) {raw} (ok : Scope.bytes raw)
    (supported : act ∈ Installation.modes) :
    Scope.Entry s.tools.equipment p (request p raw act) (prep p raw act) :=
  fileEntry (s := s.install) raw ok (argsOk supported).1
    ((regular (s := s) (argsOk supported).2).mpr ⟨ready.1,.inl rfl⟩)

theorem plain (ready : Regular s p) (included : Primary.member act) :
    Reference.plain p (cmd act) := by
  simpa [Reference.plain,cmd,Installation.modes] using And.intro ready.2 (mode included)

def fixture := Reference.bytes Reference.Tests.sample

theorem positive (ready : Regular s p) (included : Primary.member act) (extra) :
    standard s.tools.equipment extra p (request p fixture act) =
      some ((prep p fixture act).settings p,.valid (Reference.scalar Reference.Tests.sample)) := by
  refine scalar (input := prep p fixture act) ⟨readable ready (Reference.Tests.byteValues _)
    (mode included),?_⟩ extra
  have reading : Reference.parse fixture = some Reference.Tests.sample :=
    Reference.parseIff.mpr ⟨(Reference.parseIff.mp Reference.Tests.raw).1,rfl⟩
  simp [Reference.readFile,prep,fileSource,plain ready included,guard,file,reading]

def invalidFile := spelling Blocks.Tests.locked

def invalidCause (p : Platform) : Cause :=
  ⟨"check","binding-immutable",(root (win p),88,89),[(root (win p),52,53)]⟩

theorem locked (ready : Regular s p) (included : Primary.member act) :
    ∃ script, Parsed s.tools.equipment p (request p invalidFile act) (prep p invalidFile act) script ∧
      script.errors = [invalidCause p] := by
  let script := (Blocks.read (root (win p)) invalidFile).getD Blocks.Tests.invalidScript
  have parsed : Blocks.read (root (win p)) invalidFile = some script := by
    have present : (Blocks.read (root (win p)) invalidFile).isSome := by
      cases win p <;> decide +kernel
    unfold script
    cases h : Blocks.read (root (win p)) invalidFile <;> simp_all
  have no : Reference.parse invalidFile = none := by decide +kernel
  have same : Origins.key (cwd (win p)) file = root (win p) := by
    cases win p <;> decide +kernel
  refine ⟨script,⟨readable ready (Reference.Tests.byteValues _) (mode included),?_,?_⟩,?_⟩
  · simp [Reference.readFile,prep,fileSource,plain ready included,guard,file,no]
  · simp only [Blocks.recognize,prep,fileSource,plain ready included]
    rw [← same] at parsed
    simpa [guard,file] using parsed
  · unfold script invalidCause
    cases win p <;> decide +kernel

theorem negative (ready : Regular s p) (included : Primary.member act) (extra) :
    standard s.tools.equipment extra p (request p invalidFile act) =
      some ((prep p invalidFile act).settings p,.invalid (invalidCause p) []) := by
  obtain ⟨_,chosen,bad⟩ := locked ready included
  exact rejected chosen bad extra

end Production.Standard.Provision
