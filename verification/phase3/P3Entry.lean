import P3Options
import P3Surface

/- Materialize the explicit file or the immediate package sources before
   interpretation. Imports and other dependencies remain adaptive. A
   malformed invocation or missing input is not a native source judgment. -/
namespace Production.Start
open PartC
open ThorShipReads (run)
open Surface (contents)
set_option autoImplicit false

inductive Root where
  | file (name : String)
  | directory (name : String)
  deriving DecidableEq

inductive Mode where
  | image (options : Options)
  | invoked (cwd : String) (command : ThorShipCall.Call)
  deriving DecidableEq

structure Request where
  root : Root
  mode : Mode
  deriving DecidableEq

def decode : List String → Option Request
  | "file"::name::opts => (Options.decode opts).map (⟨.file name,.image ·⟩)
  | "package"::name::opts => (Options.decode opts).map (⟨.directory name,.image ·⟩)
  | _ => none

def root : Native.Entry → Root
  | .file path => .file path
  | .packageDir dir _ => .directory dir

theorem fixed (entry : Native.Entry) (policy : Options) :
    decode (entry.prefix ++ policy.encode) = some ⟨root entry,.image policy⟩ := by
  cases entry <;> simp [decode,Native.Entry.prefix,root,Options.decodeExact]

def fetch : List String → ThorShipReads.Task Tree
  | [] => .done []
  | name::rest => .ask (.file "" name) fun
    | .data bytes => ThorShipReads.bind (fetch rest) fun tail => .done ((name,bytes)::tail)
    | _ => .fail

def select : Root → ThorShipReads.Task Tree
  | .file name => fetch [name]
  | .directory path => .ask (.binding path) fun
    | .members (head::tail) => fetch (head::tail)
    | _ => .fail

-- The reader is given precisely the files determined by the entry
-- argument, never a manifest of those the translator intended to ship.
abbrev Interpret := Platform → Request → Tree → ThorShipReads.Task (Option Program)

def reader (interpret : Interpret) : Surface.Reader := fun platform args =>
  match decode args with
  | none => .fail
  | some req => ThorShipReads.bind (select req.root) (interpret platform req)

def names (disk : Tree) : Root → List String
  | .file name => [name]
  | .directory dir =>
      ((disk.map Prod.fst).filter (Native.childOf dir)).mergeSort

def Complete (disk : Tree) (r : Root) (sources : Tree) :=
  sources ≠ [] ∧ sources.map Prod.fst = names disk r ∧
    ∀ k bs, (k,bs) ∈ sources → disk.lookup k = some bs

theorem fetched {disk keys sources}
    (seen : run (contents disk) (fetch keys) = some sources) :
    sources.map Prod.fst = keys ∧ ∀ k b, (k,b) ∈ sources → disk.lookup k = some b := by
  induction keys generalizing sources with
  | nil =>
    change some [] = some sources at seen
    cases seen
    exact ⟨rfl,by simp⟩
  | cons head tail ih =>
    cases h : disk.lookup head with
    | none => simp [fetch,run,contents,h] at seen
    | some b =>
      simp [fetch,run,contents,h,ThorShipReads.chain,Option.bind_eq_some_iff] at seen
      obtain ⟨_,read,rfl⟩ := seen
      obtain ⟨eq,ok⟩ := ih read
      refine ⟨congrArg (head :: ·) eq,?_⟩
      intro k bs mem
      rcases List.mem_cons.mp mem with here|there
      · cases here; exact h
      · exact ok k bs there

theorem selected {disk r sources}
    (seen : run (contents disk) (select r) = some sources) :
    Complete disk r sources := by
  have known : names disk r ≠ [] ∧ run (contents disk) (fetch (names disk r)) = some sources := by
    cases r with
    | file => exact ⟨by simp [names],seen⟩
    | directory dir =>
      simp only [select,run,contents,Option.bind_some] at seen
      simp only [names]
      cases h : ((disk.map Prod.fst).filter (Native.childOf dir)).mergeSort with
      | nil => rw [h] at seen; contradiction
      | cons => rw [h] at seen; exact ⟨by simp_all only [ne_eq,List.cons_ne_nil,not_false_eq_true],seen⟩
  have got := fetched known.2
  exact ⟨fun h => known.1 (got.1.symm.trans (by rw [h]; rfl)),got⟩

theorem entryRead {disk interpret platform entry policy result}
    (observed : run (contents disk)
      (reader interpret platform (Native.Entry.prefix entry ++ Options.encode policy)) = some result) :
    ∃ sources, Complete disk (root entry) sources ∧
      run (contents disk) (interpret platform ⟨root entry,.image policy⟩ sources) = some result := by
  rw [reader,fixed] at observed
  simp only [ThorShipReads.chain,Option.bind_eq_some_iff] at observed
  obtain ⟨src,found,ok⟩ := observed
  exact ⟨src,selected found,ok⟩

-- A reader returning immediately still cannot give a verdict for a
-- missing entry, an empty package or a malformed option vector.
theorem absent {disk interpret platform path policy}
    (missing : List.lookup path disk = none) :
    run (contents disk) (reader interpret platform
      ((Native.Entry.file path).prefix ++ Options.encode policy)) = none := by
  rw [reader,fixed]
  simp [ThorShipReads.chain,select,root,fetch,run,contents,missing]

theorem empty {disk interpret platform path policy}
    (noFiles : names disk (.directory path) = []) :
    run (contents disk) (reader interpret platform
      ((Native.Entry.packageDir path []).prefix ++ Options.encode policy)) = none := by
  rw [reader,fixed]
  simp only [names] at noFiles
  simp [ThorShipReads.chain,select,root,run,contents,noFiles]

example (p : Platform) (d : Tree) (read : Interpret) :
    run (contents d) (reader read p ["file","a.odin","src","odin","build","0","lost"]) = none := by
  have fail : decode ["file","a.odin","src","odin","build","0","lost"] = none := by
    have h : Options.decode ["src","odin","build","0","lost"] = none := by
      cases val : Options.decode ["src","odin","build","0","lost"] with
      | none => rfl
      | some opts => exact (Options.noOrphan "lost" opts val).elim
    simp [decode,h]
  rw [reader,fail]; rfl

private def mix : Tree :=
  [("d/b.odin",[2]),("d/u.txt",[0]),("d/e/sub.odin",[3]),("d/a.odin",[1])]

example : run (contents mix) (select (.file "d/b.odin")) = some [("d/b.odin",[2])] := by
  decide +kernel
example : run (contents mix.tail) (select (.directory "d")) =
    some [("d/a.odin",[1])] := by decide +kernel
example : run (contents mix) (select (.directory "absent")) = none := by decide +kernel

end Production.Start
