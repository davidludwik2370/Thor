import P3EditedCommands
import P3ClientTests

namespace Production.Corrections.Tests
open PartC Native Standard
open ThorInput (word)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def before := word (include_str "fixtures/corrections/before.thor")
def after := word (include_str "fixtures/corrections/after.thor")
def written : SourceWrite := ⟨"/p","main.thor",before,after⟩
def edits : List Change := [
  ⟨31,49,[]⟩,⟨77,81,word "fn"⟩,⟨189,189,word "@(unused) "⟩,⟨211,212,word ">"⟩,⟨221,222,[]⟩]
def plan : Script := [(address written,edits)]

theorem exactBytes : replay written edits = true := by decide +kernel
theorem shown : Explains [written] plan := by
  refine ⟨rfl,?_⟩
  intro w mem
  cases List.mem_singleton.mp mem
  exact ⟨edits,rfl,exactBytes⟩

example : replay {written with updated := after ++ [10]} edits = false := by decide +kernel
example : replay {written with prior := 32::before} edits = false := by decide +kernel
example : replay written edits.reverse = false := by decide +kernel
example : splice before 0 [⟨77,81,word "fn"⟩,⟨79,80,[]⟩] = none := by decide +kernel
example : splice before 0 [⟨20,19,[]⟩] = none := by decide +kernel
example : splice before 0 [⟨before.length,before.length+1,[]⟩] = none := by decide +kernel
example : moved plan ("/p/main.thor",227,238) = ("/p/main.thor",216,227) := by decide +kernel
example : moved plan ("/p/main.thor",189,194) = ("/p/main.thor",179,184) := by decide +kernel
example : moved plan ("/p/other.thor",189,194) = ("/p/other.thor",189,194) := by decide +kernel
example : moved plan ("/p/main.thor",188,189) = ("/p/main.thor",168,169) := by decide +kernel

def edit (text result : String) (lo hi : Nat) (insert : String) :=
  replay ⟨"/p","x.thor",word text,word result⟩ [⟨lo,hi,word insert⟩]

-- The same byte spellings in a comment or string cannot be edited.
example : edit "// proc" "// fn" 3 7 "fn" = false := by decide +kernel
example : edit "\"proc\"" "\"fn\"" 1 5 "fn" = false := by decide +kernel
example : edit "proc_extra" "fn_extra" 0 4 "fn" = false := by decide +kernel
example : edit "import _ \"x\" / A, B" "" 0 19 "" := by decide +kernel
example : edit "import _ \"x\" / /* keep */ A" "/* keep */" 0 27 "/* keep */" := by decide +kernel
example : edit "import \"x\"; foo" "" 0 15 "" = false := by decide +kernel
example : edit "import _ \"x\";" "" 0 13 "" = false := by decide +kernel
example : edit "import _ \"x\"" "" 0 12 "" = false := by decide +kernel
example : edit "import \"x\" // keep" "" 0 18 "" = false := by decide +kernel
example : edit "import \"x\" // keep" " // keep" 0 10 "" := by decide +kernel
example : edit "@static i := 0" "@(unused) @static i := 0" 0 0 "@(unused) " := by decide +kernel
example : edit "@static i := 0" "@(unused) i := 0" 0 8 "@(unused) " = false := by decide +kernel
example : edit "for a, i in x" "for a in x" 5 8 "" := by decide +kernel
example : edit "for a, i in x" "for _, i in x" 4 5 "_" := by decide +kernel
example : edit "for a, /*x*/ i in x" "for a in x" 5 14 "" = false := by decide +kernel
example : edit "for a, /*x*/ i in x" "for a /*x*/  in x" 5 14 " /*x*/ " := by decide +kernel
example : edit "x := 42" "x := 43" 5 7 "43" = false := by decide +kernel
example : edit "x := 42;" "x := 42" 7 8 "" := by decide +kernel
example : edit "x := 42\n" "x := 42" 7 8 "" = false := by decide +kernel
example : edit "f\";{x}\"" "f\"{x}\"" 2 3 "" = false := by decide +kernel
example : edit "f\"{x;}\"" "f\"{x}\"" 4 5 "" := by decide +kernel

def permission (args : List String) (stdin := "") :=
  (Argv.parse args).any fun cmd =>
    permits ⟨"/p",args,[],word stdin,fun _ => none⟩ cmd
example : permission ["vet","--apply"] := by decide +kernel
example : permission ["vet","--ask"] " \tYeS\r\n" := by decide +kernel
example : permission ["vet","--ask"] "yesterday" = false := by decide +kernel
example : permission ["vet","--ask"] "n\ny" = false := by decide +kernel
example : permission ["vet","--ask","--apply"] "yes" = false := by decide +kernel
example : permission ["run","--","--apply"] = false := by decide +kernel
example : permission ["vet","--cache-dir","--apply"] = false := by decide +kernel
example : permission ["vet","--cache-dir=--apply"] = false := by decide +kernel
example : permission ["build","--apply"] = false := by decide +kernel

example (r : Report) : ¬ Editing.Edited {vetting := true,reports := [r]} 0 := by
  simp [Editing.Edited]
example (w : SourceWrite) (s : Native.Record) :
    (record (record s (.sourceWrite w)) .abandon).sourceWrites = s.sourceWrites ++ [w] := rfl
example (x : Input) (p : Platform) : ¬ Bound p x [written,written] := by
  simp [Bound]
example {x : Input} {i} {w : SourceWrite} (stale : x.source (.file w.dir w.file) ≠ some (.data w.prior)) :
    ¬ Fresh x i w := fun current => stale current.1

section
open Client.Tests Editing Vetting

-- The original memory example carries relative file names. Inserting a
-- marker before the first statement shifts every site by ten bytes.
def insert : Script := [(("","main.thor"),[⟨0,0,word "@(unused) "⟩])]
def shifts (r : Native.Report) : Native.Report :=
  {r with trace := r.trace.map (moved insert)}

example : (shifts witness).trace =
    [("main.thor",117,126),("main.thor",128,142),("main.thor",56,61)] := by decide +kernel

example {old fresh : Behavior} (same : Equivalent insert old fresh)
    (src : old.memory = exampleSource true) : Sound fresh.memory (shifts witness) 3 := by
  apply (originalVerdict same _ _).mpr
  exact ⟨witness.trace,rfl,rfl,src.symm ▸ actualTrace⟩

-- A previous, well-formed witness becomes stale at the new offsets.
example {old fresh : Behavior} (same : Equivalent insert old fresh)
    (src : old.memory = exampleSource true) : ¬ Sound fresh.memory witness 3 := by
  intro wrong
  obtain ⟨tr,mapped,_,bad⟩ := (originalVerdict same _ _).mp wrong
  rw [src] at bad
  have last := congrArg List.getLast? mapped
  rw [List.getLast?_map,endsHere bad] at last
  exact (by decide +kernel : (some readSite).map (moved insert) ≠ witness.trace.getLast?) last

-- Matching I/O alone cannot authorize an edit that drops a reachable access.
example {old fresh : Behavior} (src : old.memory = exampleSource true)
    (dst : fresh.memory = exampleSource false) (s : Script) : ¬Equivalent s old fresh := by
  intro eq
  have safe := eq.2.2.2.2.1.mpr (dst.symm ▸ noRead)
  rw [src] at safe
  exact incompatible safe actualTrace

-- Deleting a token coalesces distinct locations. Never demand an
-- inverse function or silently choose the first old byte in that case.
example : moved plan ("/p/main.thor",32,34) = moved plan ("/p/main.thor",36,40) := by
  decide +kernel

-- No setting tested by the editing command can excuse breaking another
-- valid configuration, including one used only to produce a binary.
example {book : Book} {x : Input} {c cmd : Argv.Command} {p args data opt b}
    (parsed : Argv.parse args = some cmd) (entry : cmd.entry = c.entry)
    (valid : book p (sameProject x args data) = some (opt,.valid b))
    (lost : book p (revised (sameProject x args data) [written]) = none) :
    ¬Across book x c [written] plan := by
  intro all
  obtain ⟨_,kept,_⟩ := all p args data cmd opt b parsed entry valid
  unfold sameProject at lost
  rw [lost] at kept
  contradiction
end

end Production.Corrections.Tests
