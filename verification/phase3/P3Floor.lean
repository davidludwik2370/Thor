import P3Availability
import P3Transfer
import P3ReferenceTests

/- An existence statement for all depths, starting with the supported
   platform forced by the ordinary positive control. No assumption that
   arbitrary source was parsed, included, or accepted by the compiler. -/
namespace Production.Standard.Installation.Floor
open PartC
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def cwd (win : Bool) := if win then "C:/project" else "/project"
def file := "main.thor"
def root (win : Bool) := cwd win ++ "/" ++ file

def disk (win : Bool) (raw : ThorInput.Bytes) : ThorShipReads.World
  | .binding n => if n = root win || n = cwd win then some (.resolved n) else some .missing
  | .listing dir => if dir = cwd win then some (.members [file]) else some .missing
  | .file dir name =>
    if dir = cwd win ∧ name = file then some (.data raw) else some .missing
  | _ => none

def bytes (body : Literal.Block) := spelling (Literal.source body)
def args (a : ThorShipPlan.Action) := [ThorShipPlan.name a,file]
def cmd (a : ThorShipPlan.Action) : Argv.Command := ⟨a,file,[],[],[]⟩
def fileInput (win : Bool) (raw : ThorInput.Bytes) (a : ThorShipPlan.Action) : Input :=
  ⟨cwd win,args a,[],[],disk win raw⟩

def fileSource (win : Bool) (raw : ThorInput.Bytes) (a : ThorShipPlan.Action) : Origins.Prepared :=
  ⟨cwd win,[],[],cmd a,.single (cwd win) file,[⟨cwd win,file,raw⟩]⟩

theorem fileStore (win : Bool) (raw : ThorInput.Bytes) (a : ThorShipPlan.Action) :
    Scope.bytes raw → Scope.Store (fileInput win raw a) := by
  intro ok
  refine ⟨by simp [Scope.bytes,fileInput],by simp [fileInput],⟨[cwd win],?_⟩,
    ⟨[(cwd win,file)],?_⟩,?_⟩
  · intro dir names h
    by_cases eq : dir = cwd win <;> simp_all [Physical.effective,fileInput,disk]
  · intro dir name data h
    simp [Physical.effective,fileInput,disk,Physical.overrideAt] at h
    split at h <;> simp_all
  · intro dir names h
    by_cases eq : dir = cwd win <;> simp_all [Physical.effective,fileInput,Physical.overrideAt,disk]
    rw [← h]
    change ∀ name ∈ [file], _
    intro name mem
    cases List.mem_singleton.mp mem
    exact ⟨raw,rfl⟩

def input (win : Bool) (body : Literal.Block) (a : ThorShipPlan.Action) : Input :=
  fileInput win (bytes body) a

def prepared (win : Bool) (body : Literal.Block) (a : ThorShipPlan.Action) : Origins.Prepared :=
  fileSource win (bytes body) a

theorem store (win : Bool) (body : Literal.Block) (a : ThorShipPlan.Action) :
    Scope.Store (input win body a) :=
  fileStore win (bytes body) a (Reference.Tests.byteValues _)

def win (p : Platform) := p.host.1 == "windows"

variable {s : Installation} {more : Flow.Source} {p : Platform}

theorem available (correct : Correct (Reviewed.standard s.tools.equipment more) s.tools) :
    ∃ platform, s.supported platform (Origins.tool platform (cmd .transpile)) [] := by
  obtain ⟨platform,x,opt,b,_,plain,accepted,_⟩ := correct.ordinary
  obtain ⟨i,entry,_⟩ := Reviewed.domain.mp (Option.isSome_iff_exists.mpr ⟨_,accepted⟩)
  have parsed : Argv.parse x.argv = some i.command := (Origins.prepared entry.1).1
  rw [plain.1] at parsed
  have eq : i.command = quad .transpile :=
    (Option.some.inj (parsed.symm.trans (simple (act := .transpile) (by simp [modes])).1))
  have enabled := entry.2.2.2
  rw [eq] at enabled
  exact ⟨platform,(shared (q := Scope.profile platform (quad .transpile)) rfl).mp enabled⟩

theorem fileEntry (raw : ThorInput.Bytes) (ok : Scope.bytes raw) {a : ThorShipPlan.Action}
    (parsed : Argv.parse (args a) = some (cmd a))
    (installed : s.tools.equipment p (Scope.profile p (cmd a))) :
    Scope.Entry s.tools.equipment p (fileInput (win p) raw a) (fileSource (win p) raw a) := by
  refine ⟨?_,fileStore _ _ _ ok,by simp [fileSource],installed⟩
  have select : ThorShipReads.run (Physical.effective (fileInput (win p) raw a))
      (Origins.pick p (Origins.request (fileInput (win p) raw a)) (cmd a)) =
      some (.single (cwd (win p)) file) := by
    simp only [Origins.pick,Origins.request,fileInput,List.map_nil,List.not_mem_nil,↓reduceIte,
      Origins.resolve,ThorShipReads.chain,ThorShipReads.run,Physical.effective,win]
    have path (w : Bool) : Origins.absolute w (cwd w) (cmd a).entry = root w := by
      change Origins.absolute w (cwd w) file = root w
      cases w <;> decide +kernel
    have other (w : Bool) : root w ≠ cwd w := by cases w <;> decide +kernel
    have split (w : Bool) : Origins.components w (root w) = (cwd w,file) := by
      cases w <;> decide +kernel
    simp [path,disk,Origins.select,ThorShipReads.run,Physical.effective,other,split]
  have found : ThorShipReads.run (Physical.effective (fileInput (win p) raw a))
      (Physical.files (.single (cwd (win p)) file)) =
      some [⟨cwd (win p),file,raw⟩] := by
    simp [Physical.files,ThorShipInput.load,ThorShipReads.run,ThorShipReads.chain,Physical.effective,
      fileInput,disk,Physical.overrideAt]
  have head : Argv.parse (Origins.request (fileInput (win p) raw a)).argv =
      some (cmd a) := parsed
  simp only [Origins.prepare,head,ThorShipReads.chain,select,Option.bind,
    found,ThorShipReads.run]
  rfl

theorem physical (body : Literal.Block)
    (installed : s.supported p (Origins.tool p (cmd .transpile)) []) :
    Scope.Entry s.tools.equipment p (input (win p) body .transpile) (prepared (win p) body .transpile) :=
  fileEntry (bytes body) (Reference.Tests.byteValues _) (by decide +kernel)
    ((shared (q := Scope.profile p (cmd .transpile)) rfl).mpr installed)

theorem argsOk {act} (h : act ∈ modes) :
    Argv.parse (args act) = some (cmd act) ∧ standard (cmd act) = true := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- The platform is fixed BEFORE choosing the block. The physical tree
-- is constructed from that block. The same meaning is required for
-- all commands with no parse, host termination or success premise.
theorem allDepths (required : Obligations (Reviewed.standard s.tools.equipment more) s.tools) :
    ∃ platform, ∀ body : Literal.Block, ∃ b, Literal.Expected b ∧
      ∀ act ∈ modes, Reviewed.standard s.tools.equipment more platform
        (input (win platform) body act) =
        some ((prepared (win platform) body act).settings platform,.valid b) := by
  obtain ⟨platform,installed⟩ := available (discharge required)
  obtain ⟨rules,ref,_⟩ := required
  refine ⟨platform,?_⟩
  intro body
  have origin := physical body installed
  have entry : Literal.Request s.tools.equipment platform
      (input (win platform) body .transpile) body :=
    ⟨_,file,origin,by simp [file],.inl rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,b,ok,expected⟩ := ref.literals _ _ _ entry
  refine ⟨b,expected,?_⟩
  intro act h
  obtain ⟨parsed,allowed⟩ := argsOk h
  exact transfer origin (argsOk (act := .transpile) (by simp [modes])).2
    parsed allowed rfl rfl ok

end Production.Standard.Installation.Floor
