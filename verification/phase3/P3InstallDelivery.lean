import P3InstallInputs
import P3VetDelivery

/- Six active duties follow from one independently provided system.
   Recover the invocation and image from actual process observations.
   No premise assumes a compiler build, an exit, or a user verdict. -/
namespace Production.Standard.Provision
open PartC Installation.Floor
set_option autoImplicit false

variable {s : System} {a : Attempt} {act : ThorShipPlan.Action}
  {x : Input} {result : Answer Target} {log : Native.Record} {n : Int}

-- Derive the reviewed binary and the exact initialization, prefix,
-- final event and status from any terminal observation.
theorem compiled (observed : Client.Exit s.tools.processor a x result log n) :
    ∃ artifact last out,
      s.native.rust (kit a.platform) Revision.sources Native.buildArgs = some artifact ∧
      Scope.bytes artifact.bytes ∧ artifact.bytes ≠ [] ∧
      Native.Prefix s.native.processor
        (s.native.processor.start (Native.initial Revision.sources a x artifact.bytes))
        (Native.empty x) last log ∧ s.native.processor.step last = .exit n out ∧
      Native.finalize log n out = result := by
  obtain ⟨bin,last,out,built,steps,done,final⟩ := observed
  change (s.native.rust (kit a.platform) Revision.sources Native.buildArgs).map Artifact.bytes =
    some bin at built
  obtain ⟨artifact,got,rfl⟩ := Option.map_eq_some_iff.mp built
  exact ⟨artifact,last,out,got,artifact.physical.2,artifact.physical.1,steps,done,final⟩

-- Use the exact compiler and initial memory. Multiple choices of
-- observable behavior remain possible, including nontermination.
theorem image {img : Native.Binary} {ctx o}
    (started : s.tools.processor.execute a.platform img ctx o) :
    Scope.bytes img.contents ∧ img.contents ≠ [] ∧ s.native.execute a.platform img ctx o :=
  started

def exampleMeaning := Reference.scalar Reference.Tests.sample

theorem success (goals : Primary.Tasks s.tools)
    (ready : Regular s a.platform) (fair : Schedule.Fair a.choices) (tracked : Primary.member act) :
    Primary.Duty s.tools a (request a.platform fixture act) (cmd act)
      ((prep a.platform fixture act).settings a.platform) (.valid exampleMeaning) :=
  Primary.fromTasks goals _ _ _ _ _ fair (positive ready tracked)
    (ordinary tracked _) tracked

theorem refused (goals : Primary.Tasks s.tools)
    (ready : Regular s a.platform) (fair : Schedule.Fair a.choices) (tracked : Primary.member act) :
    let bad := request a.platform invalidFile act
    ∃ notices trace status,
      Client.Exit s.tools.processor a bad (.refused notices) trace status ∧
      Client.Refused trace status ∧ trace.sourceWrites = [] ∧
      OriginalReport bad notices ∧ notices.map cause = [invalidCause a.platform] := by
  have law := Primary.fromTasks goals _ _ _ _ _ fair (negative ready tracked)
    (ordinary tracked _) tracked
  obtain ⟨ds,r,n,_,old,exit,clean,reasons⟩ := law.1
  exact ⟨ds,r,n,exit,clean,law.2 _ _ _ exit,old,reasons⟩

theorem built (goals : Primary.Tasks s.tools)
    (ready : Regular s a.platform) (fair : Schedule.Fair a.choices) :
    ∃ y r bin, Client.Exit s.tools.processor a (request a.platform fixture .build) (.done y) r 0 ∧
      r.sourceWrites = [] ∧ r.published = [bin] ∧ r.product = some bin ∧
      Scope.bytes bin.contents ∧ bin.contents ≠ [] ∧ Executable s.tools a exampleMeaning y bin := by
  have mode : Primary.member .build := by simp [Primary.member]
  have law := success goals ready fair mode
  have service := Primary.build law (ordinary mode _)
  obtain ⟨y,_,r,_,_,_,_,exit,⟨rfl,_,_,_,bin,ok,pub⟩,permitted,all⟩ := service
  have run := all bin (by rw [pub]; simp)
  obtain ⟨o,ran⟩ := (run [] Literal.initial permitted).1
  exact ⟨y,r,bin,exit,law.2 _ _ _ exit,pub,ok.2.2.1,ran.1,ran.2.1,run⟩

theorem started (goals : Primary.Tasks s.tools)
    (ready : Regular s a.platform) (fair : Schedule.Fair a.choices) :
    let src := request a.platform fixture .run
    ∃ y r child, Client.Exit s.tools.processor a src (.done y) r 0 ∧
      r.sourceWrites = [] ∧ r.children = [child] ∧ r.product = some child.image ∧
      Scope.bytes child.image.contents ∧ child.image.contents ≠ [] ∧
      Executable s.tools a exampleMeaning y child.image ∧
      Client.Waits s.tools.processor a src (cmd .run) r child := by
  have mode : Primary.member .run := by simp [Primary.member]
  have law := success goals ready fair mode
  obtain ⟨y,_,r,_,_,_,_,exit,⟨rfl,_,_,bin,ok,spawn⟩,permitted,all⟩ :=
    Primary.run law (ordinary mode _)
  obtain ⟨run,waited⟩ := all _ (List.mem_of_mem_head? (by rw [spawn]; rfl))
  obtain ⟨o,ran⟩ := (run [] Literal.initial permitted).1
  exact ⟨y,r,_,exit,law.2 _ _ _ exit,spawn,ok.2.2.1,ran.1,ran.2.1,run,waited⟩

theorem vetted (goals : Primary.Tasks s.tools)
    (ready : Regular s a.platform) (fair : Schedule.Fair a.choices) :
    ∃ y r report, Client.Exit s.tools.processor a (request a.platform fixture .vet) (.done y) r 0 ∧
      r.sourceWrites = [] ∧ r.reports = [report] ∧ report.verdict ≠ .unsafeCode ∧
      Vetting.Sound exampleMeaning.memory report 0 ∧ VetDelivery.Findings (cmd .vet) report := by
  have mode : Primary.member .vet := by simp [Primary.member]
  have law := success goals ready fair mode
  obtain ⟨y,_,r,n,_,_,_,exit,_,_,_,_,report,issued,honest,_,seen⟩ :=
    Primary.vet law (ordinary mode _)
  have clear : report.verdict ≠ .unsafeCode := by
    intro mistake
    rw [Vetting.Sound,mistake] at honest
    exact Vetting.incompatible Reference.noAccess honest.2
  have status : n = 0 := by
    cases h : report.verdict <;> rw [Vetting.Sound,h] at honest <;> simp_all
  subst n
  exact ⟨y,r,report,exit,law.2 _ _ _ exit,issued,clear,honest,VetDelivery.counted seen⟩

-- Every finite scheduling prefix and cache history has a fair
-- extension. The provisioned site is chosen before any proof field.
def attempt (s : System) (past : List Edit) (others : Nat → List Edit) (prefixes : List Nat) :
    Attempt := ⟨s.depot.site,past,others,Schedule.extend prefixes⟩

theorem exercised (goals : Primary.Tasks s.tools) (past others prefixes) :
    let trial := attempt s past others prefixes
    (∃ product, s.native.rust (kit s.depot.site) Revision.sources Native.buildArgs = some product) ∧
    ∀ command, Primary.member command →
      (∃ y r n, Client.Exit s.tools.processor trial (request s.depot.site fixture command)
        (.done y) r n) ∧
      (∃ ds r n, Client.Exit s.tools.processor trial (request s.depot.site invalidFile command)
        (.refused ds) r n ∧ ds.map cause = [invalidCause s.depot.site]) := by
  let trial := attempt s past others prefixes
  have ready : Regular s trial.platform := home s
  have fair : Schedule.Fair trial.choices := (Schedule.extendsAny prefixes).1
  obtain ⟨y,log,_,exit,_⟩ := built goals ready fair
  obtain ⟨product,_,_,found,_⟩ := compiled (s := s) exit
  refine ⟨⟨product,found⟩,?_⟩
  intro command member
  obtain ⟨ds,r,n,denied,_,_,_,reports⟩ := refused goals ready fair member
  refine ⟨?_,ds,r,n,denied,reports⟩
  simp [Primary.member] at member
  rcases member with rfl|rfl|rfl
  · exact ⟨y,log,0,exit⟩
  · obtain ⟨target,record,_,done,_⟩ := started goals ready fair
    exact ⟨target,record,0,done⟩
  · obtain ⟨target,record,_,done,_⟩ := vetted goals ready fair
    exact ⟨target,record,0,done⟩

end Production.Standard.Provision
