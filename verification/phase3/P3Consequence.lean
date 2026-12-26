import P3Statement

/- Consequences users can test against the language independently of
   every part of the proposed proof decomposition. -/
namespace Production.Statement
open PartC
set_option autoImplicit false

variable {s : Origins.Specification} {cpu : Native.Processor}
variable {a : Attempt} {x : Input} {src : Program}

-- All contexts including library calls, regardless of whether the user
-- requested a run. The target run is constructed here, not hypothesized.
theorem completeApplication {dst y i}
    (same : Execution.Same src dst y) (permitted : src.accepts i) :
    (∃ o, dst.behavior i o) ∧
    (∀ o, dst.behavior i o → src.behavior i (backMap y o)) ∧
    (∀ o, src.requiredChoices i o → ∃ actual, dst.behavior i actual ∧ backMap y actual = o) :=
  ⟨acceptedRuns dst i (same.contexts i permitted),
    same.runs i permitted,same.obligations i permitted⟩

theorem deterministic {dst y i expected}
    (same : Execution.Same src dst y) (permitted : src.accepts i)
    (only : ∀ o, src.behavior i o → o = expected) :
    ∀ o, translated y (dst.behavior i) o ↔ o = expected := by
  obtain ⟨⟨actual,run⟩,safe,_⟩ := completeApplication same permitted
  intro o
  constructor
  · rintro ⟨obs,done,rfl⟩
    exact only _ (safe obs done)
  · rintro rfl
    exact ⟨actual,run,only _ (safe actual run)⟩

-- The final reader has no choice of source bundle. Even if there are
-- many valid implementations of a proof decomposition they all have
-- the same printed entry, options, package contents and Odin verdict.
theorem exactFile {disk file tree}
    (ok : Start.Complete disk (.file file) tree) :
    ∃ bytes, tree = [(file,bytes)] ∧ disk.lookup file = some bytes := by
  obtain ⟨_,keys,body⟩ := ok
  cases tree with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨name,bytes⟩ := first
    simp [Start.names] at keys
    obtain ⟨rfl,rfl⟩ := keys
    exact ⟨bytes,rfl,body _ _ List.mem_cons_self⟩

theorem originalOutput (ok : Full s cpu) (allowed : admitted s a x) (emit : generation x)
    (accepted : Origins.classify s.thor a.platform x = .accepts src)
    {r y file} (seen : Native.ObservedFiles cpu a x y r) (single : r.entry = .file file) :
    ∃ policy bytes dst, Origins.configuration s.thor a.platform x = some policy ∧
      r.disk file = some bytes ∧
      ThorShipReads.run (Surface.contents r.visible)
        (s.odin a.platform ⟨.file file,.image policy⟩ [(file,bytes)]) = some (some dst) := by
  obtain ⟨_,dst,_,_,read,_⟩ := ok.generation a x src allowed emit accepted
  obtain ⟨r',policy,tree,obs,config,_,complete,parsed⟩ := entrySource s cpu read
  obtain rfl := uniqueReceipt cpu seen obs
  rw [single] at complete parsed
  obtain ⟨bs,rfl,bytes⟩ := exactFile complete
  exact ⟨policy,bs,dst,config,bytes,parsed⟩

-- Specialize to the warning regression. The independent rejection
-- premise refers to the original source bytes and actual settings.
-- Neither the source nor the compiler result may be replaced by a
-- repaired version before invoking this theorem.
theorem warningBug {r y file policy}
    (allowed : admitted s a x) (input : Witness.plain "unused_block.thor" Witness.unused x)
    (valid : s.contract.raw.valid a.platform x)
    (observed : Native.ObservedFiles cpu a x y r) (single : r.entry = .file file)
    (config : Origins.configuration s.thor a.platform x = some policy)
    (sameBytes : r.disk file = some (ThorFrontResolve.spelling Witness.unused))
    (rejection : ThorShipReads.run (Surface.contents r.visible)
        (s.odin a.platform ⟨.file file,.image policy⟩ [(file,ThorFrontResolve.spelling Witness.unused)]) = some none) :
    ¬Full s cpu := by
  intro ok
  change (Origins.classify s.thor a.platform x).accepted at valid
  cases outcome : Origins.classify s.thor a.platform x with
  | outside | rejects => rw [outcome] at valid; exact valid
  | accepts prog =>
    obtain ⟨_,_,_,opts,found,accepted⟩ :=
      originalOutput ok allowed (Witness.raw input).1 outcome observed single
    rw [config] at opts
    rw [sameBytes] at found
    cases opts
    cases found
    rw [rejection] at accepted
    cases accepted

end Production.Statement
