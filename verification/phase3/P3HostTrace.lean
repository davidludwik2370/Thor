import P3Invoke

/- Erase the tool observer from a successful proof. An observer may
   detect a disagreement. It cannot establish either a valid output
   or a mandatory rejection by altering what the compiler did. -/
namespace Production.Standard.Provision
open PartC Native
set_option autoImplicit false

def Host.direct (h : Host) : Processor where
  State := h.State
  build p src args := (h.rust (kit p) src args).map Artifact.bytes
  start := h.start
  step := h.step
  execute := h.execute
  resume := h.resume

variable {h : Host} {a : Attempt} {x : Input} {ans : Answer Target}
    {log : Record} {n : Int}

theorem eraseSteps {q last : h.processor.State} {s}
    (path : Prefix h.processor q s last log) :
    Prefix h.direct q.core s last.core log := by
  induction path with
  | here => exact .here _ _
  | @query state _ op v k _ _ step _ ih =>
    change advance (h := h) state.expected (h.step state.core) = .memo op v k at step
    cases raw : h.step state.core <;> rw [raw] at step <;> simp [advance] at step
    · obtain ⟨rfl,rfl,rfl⟩ := step
      exact .query raw ih
    · split at step <;> contradiction
  | @step state _ e next _ _ step _ ih =>
    change advance (h := h) state.expected (h.step state.core) = .next e next at step
    cases raw : h.step state.core <;> rw [raw] at step <;> simp [advance] at step
    split at step <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Instruction.next.inj step
    exact .step raw ih

theorem eraseExit (exit : Client.Exit h.processor a x ans log n) :
    Client.Exit h.direct a x ans log n := by
  obtain ⟨bin,last,out,built,path,step,final⟩ := exit
  refine ⟨bin,last.core,out,built,eraseSteps (h := h) path,?_,final⟩
  change advance (h := h) last.expected (h.step last.core) = .exit n out at step
  change h.step last.core = _
  cases raw : h.step last.core <;> rw [raw] at step <;> simp [advance] at step
  · split at step <;> contradiction
  · obtain ⟨rfl,rfl⟩ := step
    rfl

theorem toRuns {cpu : Processor} {q last : cpu.State} {s out files}
    (path : Prefix cpu q s last log) (exit : cpu.step last = .exit n out) :
    Runs (executable cpu files) a (some (q,s)) (finalize log n out) := by
  induction path with
  | here =>
    apply Runs.halt
    simp only [executable,exit]
  | query move _ ih =>
    exact Runs.next (by simp only [executable,move]) (ih exit)
  | step move _ ih =>
    exact Runs.next (by simp only [executable,move]) (ih exit)

theorem genuine (exit : Client.Exit h.processor a x ans log n) :
    evaluate h.direct Revision.sources a x = ans ∧
      ∀ ans' log' n', Client.Exit h.direct a x ans' log' n' →
        log = log' ∧ n = n' ∧ ans = ans' := by
  have actual := eraseExit (h := h) exit
  refine ⟨?_,fun _ _ _ other => Client.unique actual other⟩
  obtain ⟨bin,last,out,built,path,ended,rfl⟩ := actual
  apply reached
  simp only [executable,built,Option.map_some]
  exact toRuns (cpu := h.direct) (a := a) (files := Revision.sources) path ended

def System.direct (s : System) : Tools :=
  {s.tools with processor := s.native.direct}

variable {s : System} {c : Argv.Command} {b : Behavior} {y : Target}
  {img : Native.Binary} {opt : Options}

theorem eraseImage (ok : Executable s.tools a b y img) :
    Executable s.direct a b y img := by
  intro args st ctx allowed
  obtain ⟨⟨first,bytes,ne,ran⟩,all,required⟩ := ok args st allowed
  refine ⟨⟨first,ran⟩,fun o obs => all o ⟨bytes,ne,obs⟩,?_⟩
  intro o need
  obtain ⟨native,exec,same⟩ := required o need
  exact ⟨native,exec.2.2,same⟩

theorem eraseWait {child : Spawn} (ok : Executable s.tools a b y child.image)
    (canStart : b.permits (Client.entry x c))
    (wait : Client.Waits s.tools.processor a x c log child) :
    Client.Waits s.direct.processor a x c log child := by
  obtain ⟨_,data,present,_⟩ := (ok _ _ canStart).1
  obtain ⟨bin,last,out,built,path,exit,follow⟩ := wait
  refine ⟨bin,last.core,out,built,eraseSteps (h := s.native) path,?_,
    fun o obs => follow o ⟨data,present,obs⟩⟩
  change advance (h := s.native) last.expected (s.native.step last.core) = .exit 0 out at exit
  change s.native.step last.core = _
  cases raw : s.native.step last.core <;> rw [raw] at exit <;> simp [advance] at exit
  · split at exit <;> contradiction
  · obtain ⟨rfl,rfl⟩ := exit
    rfl

theorem eraseReadOnly (exit : Client.Exit s.tools.processor a x ans log n)
    (clean : Primary.ReadOnly s.tools a x) : Primary.ReadOnly s.direct a x := by
  intro result actual status ran
  rw [← ((genuine (h := s.native) exit).2 _ _ _ ran).1]
  exact clean _ _ _ exit

theorem eraseDelivery {post raw : Target → Record → Int → Prop}
    (given : Delivered s.tools a x b post) (clean : Primary.ReadOnly s.tools a x)
    (transfer : ∀ target record code, post target record code → raw target record code) :
    Delivered s.direct a x b raw ∧ Primary.ReadOnly s.direct a x := by
  obtain ⟨target,dst,trace,status,_,behavior,checked,exit,good⟩ := given
  exact ⟨⟨target,dst,trace,status,(genuine (h := s.native) exit).1,behavior,checked,
    eraseExit (h := s.native) exit,transfer _ _ _ good⟩,eraseReadOnly (s := s) exit clean⟩

theorem eraseDuty {d} (law : Primary.Duty s.tools a x c opt d) :
    Primary.Duty s.direct a x c opt d := by
  cases d with
  | invalid why rest =>
    obtain ⟨ds,r,status,_,original,exit,clean,causes⟩ := law.1
    exact ⟨⟨ds,r,status,(genuine (h := s.native) exit).1,original,eraseExit (h := s.native) exit,
      clean,causes⟩,eraseReadOnly (s := s) exit law.2⟩
  | valid b =>
    obtain ⟨post,clean⟩ := law
    unfold Primary.Duty
    unfold Primary.outcome at post ⊢
    cases mode : c.action <;> rw [mode] at post <;> try contradiction
    case build =>
      apply eraseDelivery (s := s) post clean
      exact fun _ _ _ ok => ⟨ok.1,ok.2.1,fun bin mem => eraseImage (s := s) (ok.2.2 bin mem)⟩
    case run =>
      apply eraseDelivery (s := s) post clean
      intro _ _ _ ok
      refine ⟨ok.1,ok.2.1,?_⟩
      intro child mem
      obtain ⟨exec,wait⟩ := ok.2.2 child mem
      exact ⟨eraseImage (s := s) exec,eraseWait (s := s) exec ok.2.1 wait⟩
    case vet => exact eraseDelivery (s := s) post clean (fun _ _ _ ok => ok)

-- Remove the observation layer on the entire settled domain, preserving
-- the original command theorem and its quantifiers over attempts.
theorem unmonitored (proof : Primary.Tasks s.tools) : Primary.Settled s.direct := by
  intro a x cmd opt d fair known req mode
  exact eraseDuty (s := s) (Primary.fromTasks proof a x cmd opt d fair known req mode)

-- The same raw vet process both checked this Odin image and issued
-- this verdict. No pre-existing report or preselected destination.
theorem vetCheck (proof : Primary.Tasks s.tools) (fair : Schedule.Fair a.choices)
    (known : ∀ extra, Reviewed.standard s.tools.equipment extra a.platform x = some (opt,.valid b))
    (request : Client.Request x c .vet) :
    ∃ target dst reportLog status bytes call entry prior files,
      Client.Exit s.direct.processor a x (.done target) reportLog status ∧
      reportLog.sourceWrites = [] ∧ Client.Vetted b.memory c reportLog status ∧
      Preserved b dst target ∧
      binary a.platform (Origins.tool a.platform c) = some bytes ∧
      bytes ≠ [] ∧ Scope.bytes bytes ∧ call.1 = Origins.tool a.platform c ∧
      reportLog.launches = prior ++ [(call,target.files)] ∧ Launch.entry call = some entry ∧
      Start.Complete target.files entry files ∧
      ThorShipReads.run (Surface.contents target.files) (s.read bytes a.platform x.cwd call files) =
        some (some dst) := by
  have duty := proof.vet a x c opt b fair known request
  obtain ⟨target,dst,r,status,_,preserved,checked,exit,issued⟩ := Primary.vet duty request
  obtain ⟨bytes,call,entry,prior,files,accepted⟩ := checkedImage (s := s) exit request.1 checked
  exact ⟨target,dst,r,status,bytes,call,entry,prior,files,
    eraseExit (h := s.native) exit,duty.2 _ _ _ exit,issued,preserved,accepted⟩

end Production.Standard.Provision
