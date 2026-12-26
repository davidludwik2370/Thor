import P3Reviewed

namespace Production.Standard.Reviewed
open PartC
set_option autoImplicit false

theorem entries (input : Origins.Prepared) : (canonical input).entries = input.entries := by
  simp only [canonical]
  split <;> rfl

theorem plain (p : Platform) (i : Origins.Prepared) :
    Reference.plain p (canonical i).command = Reference.plain p i.command := by
  simp only [canonical]
  split
  · rename_i same
    simp only [Bool.and_eq_true,List.contains_iff_mem] at same
    obtain ⟨⟨mem,opts⟩,_⟩ := same
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [Reference.plain,opts]
    rcases mem with act|act|act|act|act <;> simp [act]
  · rfl

-- This computation knows the language, effective store and normalized
-- input. It has no access to the requested action, caches or delivery.
noncomputable def decideSource (more : Flow.Source) (p : Platform)
    (w : ThorShipReads.World) (input : Origins.Prepared) : Option Decision :=
  match Reference.readFile p input with
  | some f => some (.valid (Reference.scalar f))
  | none => Flow.resolve w [] (Blocks.extend (Calls.extend (Packages.extend (Workers.extend (Numbers.extend more)))) p input)

theorem atEntry {env p x i} (e : Scope.Entry env p x i) (more : Flow.Source) :
    standard env more p x =
      (decideSource more p (Physical.effective x) (canonical i)).map (i.settings p,·) := by
  have scalarInput : Reference.readFile p (canonical i) = Reference.readFile p i := by
    simp only [Reference.readFile,entries,plain]
  have blockInput : Blocks.recognize p (canonical i) = Blocks.recognize p i := by
    simp only [Blocks.recognize,entries,plain]
  rw [decideSource,scalarInput]
  cases h : Reference.readFile p i with
  | some f => exact scalar (f := f) ⟨e,h⟩ more
  | none =>
    rw [afterScalar e h]
    simp only [Blocks.extend,blockInput,sharedSource]

-- Same physical contents and prepared project, possibly different
-- commands. Preserve each command's own output settings.
structure Same (env : Scope.Equipment) (p : Platform) (x y : Input)
    (i j : Origins.Prepared) : Prop where
  first : Scope.Entry env p x i
  second : Scope.Entry env p y j
  inputs : canonical i = canonical j
  disk : Physical.effective x = Physical.effective y

theorem sameDecision {env p x y i j} (same : Same env p x y i j)
    (more : Flow.Source) :
    ∃ d : Option Decision,
      standard env more p x = d.map (i.settings p,·) ∧
      standard env more p y = d.map (j.settings p,·) :=
  ⟨_,atEntry same.first more,by rw [same.disk,same.inputs,atEntry same.second]⟩

theorem transfer {env p x y i j more opt d}
    (same : Same env p x y i j) (ok : standard env more p x = some (opt,d)) :
    standard env more p y = some (j.settings p,d) := by
  obtain ⟨answer,left,right⟩ := sameDecision same more
  rw [left] at ok
  cases answer <;> cases ok
  exact right

-- When a plain vet report says 'safe', the ordinary build and run
-- proofs have to cover exactly the source semantics behind that verdict.
-- There is no hypothesis about the results of build or run.
variable {t : Tools} {more : Flow.Source} {a : Attempt}
variable {x y z : Input} {i j k : Origins.Prepared} {c d e : Argv.Command}

theorem threeCommands
    (correct : Correct (standard t.equipment more) t) (fair : Schedule.Fair a.choices)
    {ab ar : Attempt} (bPlatform : ab.platform = a.platform) (rPlatform : ar.platform = a.platform)
    (bFair : Schedule.Fair ab.choices) (rFair : Schedule.Fair ar.choices)
    (sameBuild : Same t.equipment a.platform x y i j)
    (sameRun : Same t.equipment a.platform x z i k)
    (vetting : Client.Request x c .vet)
    (building : Client.Request y d .build) (running : Client.Request z e .run)
    {report log status target}
    (actual : Client.Exit t.processor a x (.done target) log status)
    (shown : log.reports = [report]) (safe : report.verdict = .safe)
    (finite : (Reference.readFile a.platform i).isSome ∨
      ¬Flow.Infinite (Physical.effective x) (Blocks.extend (sharedSource more) a.platform i)) :
    ∃ b, standard t.equipment more a.platform x = some (i.settings a.platform,.valid b) ∧
      status = 0 ∧ Vetting.Safe b.memory ∧
      Delivered t ab y b (Build t ab y b d (j.settings a.platform).tool) ∧
      Delivered t ar z b (Run t ar z b e (k.settings a.platform).tool) := by
  have admitted := (domain (more := more)).mpr ⟨i,sameBuild.first,finite⟩
  obtain ⟨⟨o,result⟩,h⟩ := Option.isSome_iff_exists.mp admitted
  cases result with
  | invalid first others =>
    obtain ⟨_,_,_,_,_,err,_⟩ :=
      correct.rejected _ _ _ _ _ _ _ fair h (by simp) vetting
    have clash := (Client.unique actual err).2.2
    contradiction
  | valid b =>
    obtain ⟨_,_,_,_,_,_,_,sent,_,_,_,_,_,only,sound,_⟩ :=
      correct.vet _ _ _ _ _ fair h vetting
    obtain ⟨rfl,rfl,_⟩ := Client.unique actual sent
    rw [shown] at only
    cases List.cons.inj only |>.1
    rw [Vetting.Sound,safe] at sound
    have self : Same t.equipment a.platform x x i i := ⟨sameBuild.first,sameBuild.first,rfl,rfl⟩
    exact ⟨b,transfer self h,sound.1,sound.2.2.2,
      correct.build ab _ _ _ _ bFair (by rw [bPlatform]; exact transfer sameBuild h) building,
      correct.run ar _ _ _ _ rFair (by rw [rPlatform]; exact transfer sameRun h) running⟩

-- No alternative input to the proof can supply a valid program with
-- arbitrary observations or an unrelated reachability graph.
def Grounded (b : Behavior) :=
  (∃ f, b = Reference.scalar f) ∨ (∃ r es, b = Flow.runtime r es)

theorem grounded {env more p x opt b}
    (ok : standard env more p x = some (opt,.valid b)) : Grounded b := by
  obtain ⟨input,entry,_⟩ :=
    (domain (more := more)).mp (by rw [ok]; rfl : (standard env more p x).isSome)
  rw [atEntry entry] at ok
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  unfold decideSource at hit
  split at hit
  · cases hit
    exact .inl ⟨_,rfl⟩
  · obtain ⟨r,es,h⟩ := Flow.accepted hit
    exact .inr ⟨r,_,h⟩

-- In the scalar case main returns immediately. In every other case
-- show a real runtime execution of the selected machine. In particular
-- arbitrary observations beyond an undefined access are unavailable.
def Real (b : Behavior) (args : List String) (stdin : ThorInput.Bytes) (o : Observation) :=
  (∃ f, b = Reference.scalar f ∧ o = .finite [] (.returned []) {Literal.initial with external := stdin}) ∨
  (∃ r es q, b = Flow.runtime r es ∧
      Flow.enter r.machine (Flow.initial args stdin) = some q ∧
      Observed (Flow.motion r.machine) q o)

theorem realExecution {b args stdin o} (ref : Grounded b)
    (physical : Scope.bytes stdin) (safe : Vetting.Safe b.memory) (may : b.may (Flow.initial args stdin) o) :
    Real b args stdin o := by
  rcases ref with ⟨f,rfl⟩ | ⟨r,es,rfl⟩
  · exact .inl ⟨f,rfl,(Option.some.inj may).symm⟩
  · obtain ⟨q,start,allowed⟩ := may
    exact .inr ⟨r,es,q,rfl,start,(Flow.soundStartup r.machine safe ⟨args,stdin,physical,start⟩).mp allowed⟩

theorem feasible {b trace} (ref : Grounded b) (failed : Vetting.Failure b.memory trace) :
    ∃ r es q effects last, b = Flow.runtime r es ∧
      Flow.Entry r.machine q ∧ Steps (Flow.motion r.machine) q effects last ∧
      Flow.Fault r.machine last := by
  rcases ref with ⟨_,rfl⟩ | ⟨r,es,rfl⟩
  · exact (Vetting.incompatible Reference.noAccess failed).elim
  · obtain ⟨q,events,last,path⟩ := Flow.actualFailure r.machine failed
    exact ⟨r,es,q,events,last,rfl,path⟩

-- A verdict for the common source says something about both products.
-- Publication and child execution are already linked to the same
-- source semantics in threeCommands.
theorem published {b opt target image} (defined : standard t.equipment more a.platform x =
    some (opt,.valid b)) (safe : Vetting.Safe b.memory) (built : Executable t a b target image)
    {args stdin out} (physical : Scope.bytes stdin) (allowed : b.permits (Flow.initial args stdin))
    (actual : t.processor.execute a.platform image (Flow.initial args stdin) out) :
    Real b args stdin (backMap target out) :=
  realExecution (grounded defined) physical safe
    ((built args {Literal.initial with external := stdin} allowed).2.1 out actual)

end Production.Standard.Reviewed
