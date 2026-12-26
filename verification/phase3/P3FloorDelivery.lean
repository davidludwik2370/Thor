import P3Floor

namespace Production.Standard.Installation.Floor
open PartC
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {s : Installation} {more : Flow.Source}

-- The published executable and the child started by run have the same
-- total meaning. The invocation's output bytes and source paths may differ.
def Silent (s : Installation) (p : Platform) (y : Target) (image : Native.Binary) :=
  ∀ argv stdin, Scope.bytes stdin →
    let state := {Literal.initial with external := stdin}
    let i := Context.start argv state
    (∃ o, s.processor.execute p image i o) ∧
    (∀ o, s.processor.execute p image i o → backMap y o = .finite [] (.returned []) state)

theorem silent {b : Behavior} {a y image}
    (want : Literal.Expected b) (binary : Executable s.tools a b y image) :
    Silent s a.platform y image := by
  intro argv stdin valid state context
  obtain ⟨ok,unique⟩ := want.startup argv stdin valid
  obtain ⟨available,only,_⟩ := binary argv state ok
  exact ⟨available,fun o ran => (unique _).mp (only o ran)⟩

-- Vet may decline to prove a program. It cannot report an unsafe
-- trace for a literal-only declaration, even on a different input.
def Verdict (r : Native.Report) :=
  r.trace = [] ∧ ((r.verdict = .safe ∧ r.gaps = 0) ∨
    (r.verdict = .undetermined ∧ r.gaps > 0))

theorem clean {r n b} (want : Literal.Expected b) (sound : Vetting.Sound b.memory r n) :
    n = 0 ∧ Verdict r := by
  cases h : r.verdict <;> rw [Vetting.Sound,h] at sound
  · exact ⟨sound.1,sound.2.1,.inl ⟨h,sound.2.2.1⟩⟩
  · exact (Vetting.incompatible want.safe sound.2).elim
  · exact ⟨sound.1,sound.2.1,.inr ⟨h,sound.2.2⟩⟩

-- An exercised subset at every nesting depth follows from the worksheet.
-- No extra proof of membership, result existence, execution on startup,
-- byte selection, or applicability of the ordinary commands is assumed.
theorem exercise (required : Obligations (Reviewed.standard s.tools.equipment more) s.tools) :
    ∃ p, ∀ body (a : Attempt), a.platform = p → Schedule.Fair a.choices →
      (∃ target log report, Client.Exit s.processor a (input (win p) body .vet) (.done target) log 0 ∧
        log.reports = [report] ∧ Verdict report) ∧
      (∃ target log image, Client.Exit s.processor a (input (win p) body .build) (.done target) log 0 ∧
        log.published = [image] ∧ Silent s p target image) ∧
      (∃ target log child, Client.Exit s.processor a (input (win p) body .run) (.done target) log 0 ∧
        log.children = [child] ∧ Silent s p target child.image ∧
        Client.Waits s.processor a (input (win p) body .run) (cmd .run) log child) := by
  obtain ⟨p,all⟩ := allDepths required
  have correct := discharge required
  refine ⟨p,?_⟩
  intro body a platform fair
  subst p
  obtain ⟨_,expected,ok⟩ := all body
  have parsed (act) (h : act ∈ [.vet,.build,.run]) :
      Client.Request (input (win a.platform) body act) (cmd act) act := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      exact ⟨(argsOk (by simp [modes])).1,rfl,rfl⟩
  obtain ⟨y,_,v,n,_,_,_,exit,_,_,_,_,r,showing,sound,_⟩ :=
    correct.vet _ _ _ _ _ fair (ok .vet (by simp [modes])) (parsed .vet (by simp))
  obtain ⟨rfl,verdict⟩ := clean expected sound
  obtain ⟨b,_,l,_,_,_,_,build,⟨rfl,_,_,_,image,_,published⟩,_,works⟩ :=
    correct.build _ _ _ _ _ fair (ok .build (by simp [modes])) (parsed .build (by simp))
  obtain ⟨z,_,u,_,_,_,_,run,⟨rfl,_,_,exe,_,child⟩,_,launch⟩ :=
    correct.run _ _ _ _ _ fair (ok .run (by simp [modes])) (parsed .run (by simp))
  obtain ⟨exec,waited⟩ := launch _ (by rw [child]; exact List.mem_singleton_self _)
  exact ⟨⟨y,v,r,exit,showing,verdict⟩,
    ⟨b,l,image,build,published,silent expected (works image (by simp [published]))⟩,
    ⟨z,u,_,run,child,silent expected exec,waited⟩⟩

end Production.Standard.Installation.Floor
