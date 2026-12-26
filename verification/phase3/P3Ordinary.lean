import P3Services
import P3Presentation
import P3AllResults

/- One claim about what the user gets from all three commands. Start
   with physical inputs and a terminating source computation. Do not
   assume that a command succeeds, a verdict is safe, or a program has
   just one possible observation. -/
namespace Production.Standard.Reviewed
open PartC
set_option autoImplicit false

def Denial (t : Tools) (a : Attempt) (x : Input) (causes : List Cause) :=
  ∃ log n ds, Client.Exit t.processor a x (.refused ds) log n ∧ Client.Refused log n ∧
    OriginalReport x ds ∧ ds.map cause = causes

theorem denial {t : Tools} {more : Flow.Source} {a : Attempt} {x opt first rest c act}
    (correct : Correct (standard t.equipment more) t)
    (fair : Schedule.Fair a.choices)
    (bad : standard t.equipment more a.platform x = some (opt,.invalid first rest))
    (mode : act ∈ [.build,.run,.vet]) (req : Client.Request x c act) :
    Denial t a x (first::rest) := by
  obtain ⟨ds,log,n,refused,original,exit,clean⟩ := correct.rejected _ _ _ _ _ _ _ fair bad mode req
  rcases (correct.invalid _ _ _ _ _ fair bad).2 with
    ⟨_,observed,why,_⟩ | ⟨_,_,observed,_⟩ <;> rw [refused] at observed
  · cases observed
    exact ⟨log,n,ds,exit,clean,original,why⟩
  · contradiction

-- Both images must admit execution under the run command's inputs.
-- Preserve required choices and account for every observed result,
-- including stops. A safe report removes the unconstrained fault suffix.
structure Product (t : Tools) (a : Attempt) (b : Behavior) (report : Native.Report)
    (target : Target) (image : Native.Binary) (args : List String)
    (stdin : ThorInput.Bytes) : Prop where
  runs : ∃ o, t.processor.execute a.platform image (Flow.initial args stdin) o
  all : ∀ o, t.processor.execute a.platform image (Flow.initial args stdin) o →
    b.may (Flow.initial args stdin) (backMap target o) ∧
    (report.verdict = .safe → Real b args stdin (backMap target o))
  required : ∀ o, b.must (Flow.initial args stdin) o →
    ∃ out, t.processor.execute a.platform image (Flow.initial args stdin) out ∧ backMap target out = o

theorem product {t : Tools} {a : Attempt} {b : Behavior} {report status target image args stdin}
    (ref : Grounded b) (physical : Scope.bytes stdin) (honest : Vetting.Sound b.memory report status)
    (ok : Executable t a b target image)
    (permitted : b.permits (Flow.initial args stdin)) :
    Product t a b report target image args stdin := by
  obtain ⟨existsRun,may,must⟩ := ok args {Literal.initial with external := stdin} permitted
  refine ⟨existsRun,fun o ran => ⟨may o ran,?_⟩,must⟩
  intro safe
  rw [Vetting.Sound,safe] at honest
  exact realExecution ref physical honest.2.2.2 (may o ran)

-- Observable equality requires an independent uniqueness argument.
-- For nondeterminism it would be incorrect to demand identical choices.
theorem agree {t : Tools} {a a' : Attempt} {b : Behavior} {report y y' bin bin' args stdin o o'}
    (one : Product t a b report y bin args stdin)
    (other : Product t a' b report y' bin' args stdin)
    (unique : ∀ u v, b.may (Flow.initial args stdin) u → b.may (Flow.initial args stdin) v → u = v)
    (built : t.processor.execute a.platform bin (Flow.initial args stdin) o)
    (ran : t.processor.execute a'.platform bin' (Flow.initial args stdin) o') :
    backMap y o = backMap y' o' :=
  unique _ _ (one.all o built).1 (other.all o' ran).1

def Products (t : Tools) (a ab ar : Attempt) (x y z : Input) (run : Argv.Command)
    (b : Behavior) :=
  ∃ vetTarget vetLog status report buildTarget buildLog image runTarget runLog child,
    Client.Exit t.processor a x (.done vetTarget) vetLog status ∧
    vetLog.reports = [report] ∧ Vetting.Sound b.memory report status ∧
    (report.verdict = .unsafeCode → ∃ r es q effects last, b = Flow.runtime r es ∧
      Flow.Entry r.machine q ∧ Steps (Flow.motion r.machine) q effects last ∧
      Flow.Fault r.machine last) ∧
    Client.Exit t.processor ab y (.done buildTarget) buildLog 0 ∧
    buildLog.published = [image] ∧ buildLog.product = some image ∧
    Client.Exit t.processor ar z (.done runTarget) runLog 0 ∧
    runLog.children = [child] ∧ runLog.product = some child.image ∧
    child.argv = run.arguments ∧ child.cwd = z.cwd ∧ child.stdin = z.stdin ∧
    Client.Waits t.processor ar z run runLog child ∧
    Product t ab b report buildTarget image run.arguments z.stdin ∧
    Product t ar b report runTarget child.image run.arguments z.stdin

theorem denied {t a x c opt d ds} (h : Primary.Duty t a x c opt (.invalid d ds)) :
    Denial t a x (d::ds) := by
  obtain ⟨ns,log,n,_,original,exit,clean,ordered⟩ := h.1
  exact ⟨log,n,ns,exit,clean,original,ordered⟩

-- No facts about edits, standalone Odin, or any other input are used.
theorem byRequest {t : Tools} {more : Flow.Source} {a ab ar : Attempt}
    {x y z : Input} {i j k : Origins.Prepared} {c d e : Argv.Command}
    (vetLaw : Primary.At (standard t.equipment more) t a x c)
    (buildLaw : Primary.At (standard t.equipment more) t ab y d)
    (runLaw : Primary.At (standard t.equipment more) t ar z e)
    (fair : Schedule.Fair a.choices)
    (bPlatform : ab.platform = a.platform) (rPlatform : ar.platform = a.platform)
    (bFair : Schedule.Fair ab.choices) (rFair : Schedule.Fair ar.choices)
    (sameBuild : Same t.equipment a.platform x y i j)
    (sameRun : Same t.equipment a.platform x z i k)
    (vetting : Client.Request x c .vet)
    (building : Client.Request y d .build) (running : Client.Request z e .run)
    (finite : (Reference.readFile a.platform i).isSome ∨
      ¬Flow.Infinite (Physical.effective x) (Blocks.extend (sharedSource more) a.platform i)) :
    (∃ cause rest, standard t.equipment more a.platform x =
        some (i.settings a.platform,.invalid cause rest) ∧
      Denial t a x (cause::rest) ∧ Denial t ab y (cause::rest) ∧ Denial t ar z (cause::rest)) ∨
    (∃ b, standard t.equipment more a.platform x = some (i.settings a.platform,.valid b) ∧
      Products t a ab ar x y z e b) := by
  have admitted := (domain (more := more)).mpr ⟨i,sameBuild.first,finite⟩
  obtain ⟨⟨opt,answer⟩,decided⟩ := Option.isSome_iff_exists.mp admitted
  have self : Same t.equipment a.platform x x i i := ⟨sameBuild.first,sameBuild.first,rfl,rfl⟩
  have second := transfer sameBuild decided
  have third := transfer sameRun decided
  rw [← bPlatform] at second
  rw [← rPlatform] at third
  have v := Primary.specific vetLaw fair decided vetting (by simp [Primary.member])
  have w := Primary.specific buildLaw bFair second building (by simp [Primary.member])
  have u := Primary.specific runLaw rFair third running (by simp [Primary.member])
  cases answer with
  | invalid first rest =>
    exact .inl ⟨first,rest,transfer self decided,denied v,denied w,denied u⟩
  | valid b =>
    obtain ⟨vy,_,vl,n,_,_,_,vx,_,_,_,_,r,shown,sound,_⟩ :=
      Primary.vet v vetting
    obtain ⟨by',_,bl,_,_,_,_,bx,⟨rfl,_,_,_,image,original,pub⟩,_,built⟩ :=
      Primary.build w building
    obtain ⟨ry,_,rl,_,_,_,_,rx,⟨rfl,_,_,binary,spawn,children⟩,permitted,ran⟩ :=
      Primary.run u running
    let child : Native.Spawn := ⟨binary,z.cwd,e.arguments,z.stdin,true,true⟩
    obtain ⟨ok,waited⟩ := ran child (by rw [children]; exact List.mem_singleton_self _)
    have ref := grounded decided
    refine .inr ⟨b,transfer self decided,vy,vl,n,r,by',bl,image,ry,rl,child,vx,shown,sound,?_,
      bx,pub,original.2.2.1,rx,children,spawn.2.2.1,rfl,rfl,rfl,waited,?_,?_⟩
    · intro unsafeVerdict
      rw [Vetting.Sound,unsafeVerdict] at sound
      exact feasible ref sound.2
    · exact product ref sameRun.second.2.1.1 sound (built image (by rw [pub]; simp)) permitted
    · exact product ref sameRun.second.2.1.1 sound ok permitted

theorem ordinary {t : Tools} {more : Flow.Source} {a ab ar : Attempt}
    {x y z : Input} {i j k : Origins.Prepared} {c d e : Argv.Command}
    (correct : Correct (standard t.equipment more) t) (fair : Schedule.Fair a.choices)
    (bPlatform : ab.platform = a.platform) (rPlatform : ar.platform = a.platform)
    (bFair : Schedule.Fair ab.choices) (rFair : Schedule.Fair ar.choices)
    (sameBuild : Same t.equipment a.platform x y i j)
    (sameRun : Same t.equipment a.platform x z i k)
    (vetting : Client.Request x c .vet)
    (building : Client.Request y d .build) (running : Client.Request z e .run)
    (finite : (Reference.readFile a.platform i).isSome ∨
      ¬Flow.Infinite (Physical.effective x) (Blocks.extend (sharedSource more) a.platform i)) :
    (∃ cause rest, standard t.equipment more a.platform x =
        some (i.settings a.platform,.invalid cause rest) ∧
      Denial t a x (cause::rest) ∧ Denial t ab y (cause::rest) ∧ Denial t ar z (cause::rest)) ∨
    (∃ b, standard t.equipment more a.platform x = some (i.settings a.platform,.valid b) ∧
      Products t a ab ar x y z e b) := by
  have all := Primary.project correct
  exact byRequest (Primary.atAll all) (Primary.atAll all) (Primary.atAll all)
    fair bPlatform rPlatform bFair rFair sameBuild sameRun vetting building running finite

end Production.Standard.Reviewed
