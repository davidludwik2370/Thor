import P3InstallDelivery

/- The dispatch check applies to the complete observed history.
   It precedes retries and does not use the compiler's final settings. -/
namespace Production.Standard.Provision
open PartC Native
set_option autoImplicit false

def Aligned (word : Option String) (log : Record) :=
  ∀ pair ∈ log.launches, some pair.1.1 = word

theorem appended {word event log} (before : Aligned word log) (ok : agrees word event) :
    Aligned word (observe log event) := by
  cases event with
  | none => exact before
  | some e =>
    cases e with
    | invoke call =>
      simp only [observe,record]
      split
      · exact before
      · intro pair mem
        rcases List.mem_append.mp mem with old | added
        · exact before pair old
        · rw [List.mem_singleton.mp added]
          exact (beq_iff_eq.mp ok).symm
    | _ => exact before

variable {h : Host}

theorem routing {q last : h.processor.State} {log final}
    (path : Prefix h.processor q log last final) (start : Aligned q.expected log) :
    last.expected = q.expected ∧ Aligned q.expected final := by
  induction path with
  | here => exact ⟨rfl,start⟩
  | @query state _ op v k _ _ step _ ih =>
    change advance (h := h) state.expected (h.step state.core) = .memo op v k at step
    generalize h.step state.core = i at step
    cases i <;> simp [advance] at step
    · obtain ⟨rfl,rfl,rfl⟩ := step
      exact ih start
    · split at step <;> contradiction
  | @step state _ e next _ _ step _ ih =>
    change advance (h := h) state.expected (h.step state.core) = .next e next at step
    generalize h.step state.core = i at step
    cases i <;> simp [advance] at step
    split at step <;> try contradiction
    rename_i correct
    obtain ⟨rfl,rfl⟩ := Instruction.next.inj step
    exact ih (appended start correct)

variable {s : System} {a : Attempt} {x : Input} {result : Answer Target}
  {log : Record} {n : Int} {c : Argv.Command}

theorem toolOfExit (exit : Client.Exit s.tools.processor a x result log n)
    (parsed : Argv.parse x.argv = some c) :
    Aligned (some (Origins.tool a.platform c)) log := by
  obtain ⟨artifact,_,_,_,_,_,trace,_⟩ := compiled (s := s) exit
  have preserved := (routing (h := s.native) trace (by intro p hp; simp [empty] at hp)).2
  change Aligned ((Argv.parse x.argv).map (Origins.tool a.platform)) log at preserved
  simpa only [parsed,Option.map_some] using preserved

theorem sameExecutable (exit : Client.Exit s.tools.processor a x result log n)
    (parsed : Argv.parse x.argv = some c)
    (admitted : s.tools.equipment a.platform (Scope.profile a.platform c)) :
    ∃ bs, binary a.platform (Origins.tool a.platform c) = some bs ∧
      bs ≠ [] ∧ Scope.bytes bs ∧
      ∀ pair ∈ log.launches, pair.1.1 = Origins.tool a.platform c ∧
        s.tools.odin a.platform x.cwd pair.1 pair.2 = s.read bs a.platform x.cwd pair.1 pair.2 := by
  obtain ⟨bs,hit,_⟩ := actual admitted
  obtain ⟨_,_,present,range⟩ := physical hit
  refine ⟨bs,hit,present,range,?_⟩
  intro pair mem
  have same := Option.some.inj (toolOfExit (s := s) exit parsed pair mem)
  refine ⟨same,?_⟩
  change binary a.platform (Origins.tool a.platform c) = some bs at hit
  change engine s.read _ _ _ _ = _
  simp only [engine,same,hit]

theorem history {out y} (done : finalize log n out = .done y) :
    y.launches = log.launches := by
  cases res : answer log n <;> simp only [finalize,res] at done <;> try contradiction
  rename_i t
  have eq : t = y := by
    split at done
    · split at done <;> cases done
      rfl
    · exact Answer.done.inj done
  subst t
  unfold answer at res
  split at res <;> try contradiction
  split at res
  · split at res <;> contradiction
  · split at res <;> cases res
    rfl

-- Resolve the byte image used for the check itself. The complete tree
-- obtained from the last command may be smaller than the observed tree.
theorem checkedImage {y dst} (exit : Client.Exit s.tools.processor a x (.done y) log n)
    (parsed : Argv.parse x.argv = some c) (checked : Checked s.tools a x y dst) :
    ∃ bs call r earlier files,
      binary a.platform (Origins.tool a.platform c) = some bs ∧
      bs ≠ [] ∧ Scope.bytes bs ∧ call.1 = Origins.tool a.platform c ∧
      log.launches = earlier ++ [(call,y.files)] ∧ Launch.entry call = some r ∧
      Start.Complete y.files r files ∧
      ThorShipReads.run (Surface.contents y.files) (s.read bs a.platform x.cwd call files) =
        some (some dst) := by
  obtain ⟨call,r,earlier,files,_,trace,entry,complete,read⟩ := checked
  obtain ⟨_,_,_,_,_,_,_,_,final⟩ := compiled (s := s) exit
  rw [history final] at trace
  have used := toolOfExit (s := s) exit parsed (call,y.files) (by simp [trace])
  have eq : call.1 = Origins.tool a.platform c := Option.some.inj used
  change ThorShipReads.run _ (engine s.read a.platform x.cwd call files) = _ at read
  unfold engine at read
  rw [eq] at read
  cases lookup : binary a.platform (Origins.tool a.platform c) with
  | none => rw [lookup] at read; contradiction
  | some bs =>
    rw [lookup] at read
    obtain ⟨_,_,present,range⟩ := physical lookup
    exact ⟨bs,call,r,earlier,files,rfl,present,range,eq,trace,entry,complete,read⟩

end Production.Standard.Provision
