import P3Meaning
import P3Options

/- A target reader gets the request and a filesystem, never the source
   verdict or a list of intended dependencies. Resolve physical names
   before asking. A complete read returning none is a native rejection.
   An interrupted or absent observation cannot establish rejection. -/
namespace Production.Surface
open PartC
open ThorShipReads (World capture run valid)
set_option autoImplicit false

-- List full physical keys. Distinct queries for Odin members and all
-- regular members allow a package listing to ignore a sibling manifest.
-- File with empty directory is a literal full-key lookup. All toolchain
-- and platform inputs are already arguments to the reader.
def member := Native.immediate

def contents (files : Tree) : World
  | .file dir name =>
    let key := Origins.key dir name
    some (match files.lookup key with
      | some b => .data b
      | none => .missing)
  | .listing dir => some (.members ((files.map Prod.fst).filter (member dir)).mergeSort)
  | .binding dir => some (.members ((files.map Prod.fst).filter (Native.childOf dir)).mergeSort)
  | _ => none

abbrev Reader := Platform → List String → ThorShipReads.Task (Option Program)

def parse (reader : Reader) (p : Platform) (files : Tree) (settings : List String) :=
  (run (contents files) (reader p settings)).join

-- A source-independent obligation about answers to the actual reads.
-- No test of the value returned by the parser occurs in this definition.
def Covered {α : Type} (job : ThorShipReads.Task α) (selected disk : Tree) :=
  ∃ value log, capture (contents selected) job = some (value,log) ∧
    valid (contents disk) log = true

theorem stable {α : Type} {job : ThorShipReads.Task α} {selected disk}
    (ok : Covered job selected disk) :
    ∃ result, run (contents selected) job = some result ∧ run (contents disk) job = some result := by
  obtain ⟨v,_,logged,unchanged⟩ := ok
  exact ⟨v,by rw [← ThorShipReads.agreement,logged]; rfl,
    by rw [← ThorShipReads.agreement,ThorShipReads.replay logged unchanged]; rfl⟩

theorem identical {reader : Reader} {p opts selected disk}
    (ok : Covered (reader p opts) selected disk) :
    parse reader p disk opts = parse reader p selected opts := by
  obtain ⟨_,left,right⟩ := stable ok
  rw [parse,parse,left,right]

theorem changed {α : Type} {job : ThorShipReads.Task α} {selected disk q k}
    (ask : job = .ask q k) (different : contents disk q ≠ contents selected q) :
    ¬Covered job selected disk := by
  rintro ⟨v,rs,got,matchDisk⟩
  simp only [ask,capture,Option.bind_eq_some_iff,Option.map_eq_some_iff] at got
  obtain ⟨answer,read,⟨_,_⟩,_,eq⟩ := got
  cases eq
  exact different ((ThorShipReads.observed.mp matchDisk q answer List.mem_cons_self).trans read.symm)

private def imports : ThorShipReads.Task Nat :=
  .ask (.file "" "out/main.odin") fun
    | .data _ => .ask (.binding "out/lib") fun
       | .members names => .done names.length
       | _ => .fail
    | _ => .fail

private def files : Tree := [("out/main.odin",[1]),("out/lib/module.odin",[2])]
private def extra : Tree := ("out/lib/also.odin",[3])::files
private theorem counted : run (contents files) imports = some 1 ∧ run (contents extra) imports = some 2 := by
  change some (((files.map Prod.fst).filter (Native.childOf "out/lib")).mergeSort.length) = some 1 ∧
    some (((extra.map Prod.fst).filter (Native.childOf "out/lib")).mergeSort.length) = some 2
  simp only [List.length_mergeSort]
  decide +kernel
example : ¬ Covered imports files extra := by
  intro ok
  obtain ⟨v,h,h'⟩ := stable ok
  have unequal : run (contents files) imports ≠ run (contents extra) imports := by rw [counted.1,counted.2]; decide
  exact unequal (h.trans h'.symm)
example : ¬Covered (.ask (.file "" "out/new") (fun _ => .done (0 : Nat))) files
    (("out/new",[])::files) :=
  changed rfl (by decide +kernel)
example : ¬Covered (α := Nat) .fail files files := by
  rintro ⟨_,_,bad,_⟩
  cases bad
example : Covered imports files (("out/lib/notes.txt",[])::files) := by
  refine ⟨1,[(.file "" "out/main.odin",.data [1]),(.binding "out/lib",.members ["out/lib/module.odin"])],?_,?_⟩
  all_goals decide +kernel

end Production.Surface
