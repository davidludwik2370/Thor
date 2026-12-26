import P3Transfer

namespace Production.Standard.Editing
open PartC Native Corrections
set_option autoImplicit false

variable {a : Attempt} {x : Input} {c : Argv.Command} {opts : Options}
variable {d : Decision} {b : Behavior} {book : Book} {t : Tools}
variable {log : Native.Record} {n : Int} {r : Answer Target}

-- The observation belongs to the single invocation whose terminal
-- event we used. A later unrelated process cannot supply a clean log.
theorem readOnly (ok : Correct book t) (fair : Schedule.Fair a.choices)
    (known : book a.platform x = some (opts,d)) (parsed : Argv.parse x.argv = some c)
    (no : permits x c = false) (hit : Client.Exit t.processor a x r log n) :
    log.sourceWrites = [] := by
  have law := ok.edits a x c opts d r log n fair known parsed hit
  apply Classical.byContradiction
  intro changed
  exact Bool.noConfusion (no.symm.trans (law.1 changed).1)

theorem refused (law : Policy book t a x c opts d r log n) {ds} (failure : r = .refused ds) :
    log.sourceWrites = [] := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_,_,_,_,_,_,accepted,_⟩ := law.1 changed
  rw [failure] at accepted
  contradiction

theorem unchanged {ws : Batch} {dir file} (old : (dir,file) ∉ ws.map address) :
    (revised x ws).source (.file dir file) = x.source (.file dir file) := by
  change applyDisk ws x.source (.file dir file) = _
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map,List.mem_cons,not_or] at old
    have ne := old.1
    have tail := ih old.2
    have miss : ((dir,file) == address w) = false := by simpa using ne
    simp [applyDisk,List.lookup,miss] at tail ⊢
    exact tail

theorem agree {ws : Batch} {w : SourceWrite} (selected : Bound a.platform x ws)
    (hit : w ∈ ws) :
    x.source (.file w.dir w.file) = some (.data w.prior) ∧
    Physical.effective (revised x ws) (.file w.dir w.file) = some (.data w.updated) := by
  obtain ⟨distinct,i,_,reads⟩ := selected
  have fresh := reads w hit
  refine ⟨fresh.1,?_⟩
  simp only [Physical.effective,revised,fresh.2.1]
  change applyDisk ws x.source (.file w.dir w.file) = _
  clear reads
  induction ws with
  | nil => contradiction
  | cons head rest ih =>
    simp only [List.map,List.nodup_cons] at distinct
    rcases List.mem_cons.mp hit with rfl | later
    · simp [applyDisk,address]
    · have ne : address w ≠ address head := by
        intro eq
        apply distinct.1
        rw [← eq]
        exact List.mem_map_of_mem later
      have same := ih later distinct.2
      have miss : ((w.dir,w.file) == address head) = false := by simpa [address] using ne
      simp [applyDisk,List.lookup,miss] at same ⊢
      exact same

-- Both safety and concrete violations are passed through the whole
-- batch. Reclassifying a bad program as safe by dropping an operation
-- is insufficient, even if no externally visible output changes.
theorem configuration (ok : Correct book t) (fair : Schedule.Fair a.choices)
    (known : book a.platform x = some (opts,d)) (parsed : Argv.parse x.argv = some c)
    (hit : Client.Exit t.processor a x r log n) (changed : log.sourceWrites ≠ [])
    {p args data other settings before}
    (config : Argv.parse args = some other) (entry : other.entry = c.entry)
    (valid : book p {x with argv := args, stdin := data} = some (settings,.valid before)) :
    ∃ plan after, Explains log.sourceWrites plan ∧
      book p (revised {x with argv := args, stdin := data} log.sourceWrites) =
        some (settings,.valid after) ∧ Equivalent plan before after := by
  have law := ok.edits a x c opts d r log n fair known parsed hit
  obtain ⟨_,_,_,_,plan,_,_,all,others⟩ := law.1 changed
  obtain ⟨after,k,v⟩ := others p args data other settings before config entry valid
  exact ⟨plan,after,all,k,v⟩

-- No assumption of a first successful exit or a second termination.
-- The main output obligation supplies the actual first run.
theorem twice (ok : Correct book t) (fair : Schedule.Fair a.choices)
    (known : book a.platform x = some (opts,.valid b)) (parsed : Argv.parse x.argv = some c)
    (applyMode : edited x c = true) (later : Attempt) (same : later.platform = a.platform)
    (fair' : Schedule.Fair later.choices) :
    ∃ y first out second, Client.Exit t.processor a x (.done y) first 0 ∧ first.reports = [] ∧
      Client.Exit t.processor later (revised x first.sourceWrites) (.done out) second 0 ∧
      second.sourceWrites = [] ∧ second.reports = [] := by
  obtain ⟨y,_,seen,_⟩ := ok.valid _ _ _ _ fair known
  obtain ⟨first,status,run⟩ := Client.observed seen
  have law := ok.edits a x c opts (.valid b) (.done y) first status fair known parsed run
  obtain ⟨_,_,_,_,⟨rfl,_,_,_,_,clear⟩,stable⟩ := law.2 applyMode b rfl
  obtain ⟨out,second,_,again,no,⟨rfl,_,_,_,_,quiet⟩⟩ := stable later same fair'
  exact ⟨y,first,out,second,run,clear,again,no,quiet⟩

end Production.Standard.Editing
