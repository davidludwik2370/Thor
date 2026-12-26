import P3ProcessOrigin

/- End-to-end consequences for the directly observed process, on the
   existing six command obligations. No extra assumption about the output
   of the driver, installed compiler, vet renderer or shell continuation. -/
namespace Production.Standard.Provision.Process
open PartC Native
set_option autoImplicit false

variable {m : SiteModel} {a : Attempt} {x : Input} {opt : Options} {b : Behavior}
    {c : Argv.Command}

def Settled (m : SiteModel) (a : Attempt) (x : Input) (opt : Options) (b : Behavior) :=
  ∀ extra, Reviewed.standard m.tools.equipment extra a.platform x = some (opt,.valid b)

theorem built (goals : Primary.Tasks m.tools) (fair : Schedule.Fair a.choices)
    (known : Settled m a x opt b) (request : Client.Request x c .build) :
    ∃ y log img, Client.Exit m.direct.processor a x (.done y) log 0 ∧
      log.published = [img] ∧ log.product = some img ∧
      ∀ args state, let ctx := Context.start args state
        b.permits ctx →
        (∃ o, m.kernel.engine.runs a.platform img ctx o) ∧
        (∀ o, m.kernel.engine.runs a.platform img ctx o → b.may ctx (backMap y o)) ∧
        ∀ o, b.must ctx o → ∃ native, m.kernel.engine.runs a.platform img ctx native ∧
          backMap y native = o := by
  have duty := eraseDuty (s := m.system) (goals.build a x c opt b fair known request)
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,_,img,product,pub⟩,_,ok⟩ := Primary.build duty request
  exact ⟨y,log,img,exit,pub,product.2.2.1,ok img (by simp [pub])⟩

def Forward (m : SiteModel) (a : Attempt) (x : Input) (c : Argv.Command)
    (b : Behavior) (y : Target) (child : Spawn) (q : m.kernel.parent.State) :=
  let ctx := Client.entry x c
  (∃ o, m.kernel.engine.runs a.platform child.image ctx o) ∧
  ∀ o, m.kernel.engine.runs a.platform child.image ctx o →
    b.may ctx (backMap y o) ∧ ∃ status, m.kernel.parent.Outcome q (notify o) status ∧
      Client.shell o status ∧ ∀ other, m.kernel.parent.Outcome q (notify o) other → other = status

theorem run (goals : Primary.Tasks m.tools) (fair : Schedule.Fair a.choices)
    (known : Settled m a x opt b) (request : Client.Request x c .run) :
    ∃ y log img binary q,
      let child : Spawn := ⟨img,x.cwd,c.arguments,x.stdin,true,true⟩
      Client.Exit m.direct.processor a x (.done y) log 0 ∧
      log.children = [child] ∧ log.product = some img ∧
      m.direct.processor.build a.platform Revision.sources buildArgs = some binary ∧
      Prefix m.direct.processor (m.direct.processor.start (initial Revision.sources a x binary))
        (empty x) (.waiting child q : Cursor m.kernel) log ∧ Forward m a x c b y child q := by
  have duty := eraseDuty (s := m.system) (goals.run a x c opt b fair known request)
  obtain ⟨y,_,log,_,_,_,_,exit,⟨rfl,_,_,img,product,children⟩,permitted,all⟩ :=
    Primary.run duty request
  let child : Spawn := ⟨img,x.cwd,c.arguments,x.stdin,true,true⟩
  obtain ⟨exec,bin,last,_,build,path,_,wait⟩ := all child (by rw [children]; simp [child])
  obtain ⟨⟨out,h⟩,safe,_⟩ := exec c.arguments ⟨[],[],[],[],[],x.stdin⟩ permitted
  obtain ⟨status,resumed⟩ := (wait out h).1
  change Cursor m.kernel at last
  obtain ⟨q,rfl,_⟩ := bound (k := m.kernel) resumed
  refine ⟨y,log,img,bin,q,exit,children,product.2.2.1,build,path,⟨out,h⟩,?_⟩
  intro o ran
  obtain ⟨⟨n,finished⟩,shell⟩ := wait o ran
  exact ⟨safe o ran,n,finished.2,shell _ finished,fun _ other =>
    Parent.exactStatus other finished.2⟩

-- Both the replayed search and the verdict on independent source
-- semantics apply to the single report in this exit log.
theorem vetted (goals : Primary.Tasks m.tools) (fair : Schedule.Fair a.choices)
    (known : Settled m a x opt b) (request : Client.Request x c .vet) :
    ∃ y log n r artifact last out session startup,
      Client.Exit m.direct.processor a x (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ Vetting.Sound b.memory r n ∧
      m.kernel.rust (kit a.platform) Revision.sources buildArgs = some artifact ∧
      PrintedFrom m.kernel (.running (m.kernel.start (initial Revision.sources a x artifact.bytes)) none)
        (empty x) last log r session startup ∧ m.kernel.instruction last = .exit n out ∧
      r.analysis = Session.result session startup ∧
      Vetting.Replay.prediction (session.result startup) = some (r.verdict,r.trace) ∧
      r.gaps = (reasons session.observations).length ∧
      r.leaks = (findings session.observations).count .definite ∧
      r.possibleLeaks = (findings session.observations).count .possible ∧
      r.cleanupStops = (findings session.observations).count .cleanupStop := by
  have duty := eraseDuty (s := m.system) (goals.vet a x c opt b fair known request)
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,reports,sound,_,ok⟩ := Primary.vet duty request
  obtain ⟨artifact,last,out,compiled,seen,stop,_⟩ := sameAnalysis (m := m) exit
    (show r ∈ log.reports by simp [reports])
  obtain ⟨session,startup,printed⟩ := seen
  have origin := printed
  obtain ⟨_,_,_,_,_,agree,_⟩ := origin
  have printedHere : account (some session) (.printed startup (display r)) =
      some (none,some r) := by
    simp only [account,← agree]
    rfl
  obtain ⟨_,_,hs,hm,result⟩ := comparison printedHere ok
  cases hs
  cases hm
  exact ⟨y,log,n,r,artifact,last,out,session,startup,exit,duty.2 _ _ _ exit,reports,sound,
    compiled,printed,stop,agree,result⟩

end Production.Standard.Provision.Process
