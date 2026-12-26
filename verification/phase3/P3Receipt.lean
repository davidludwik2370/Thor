import PhaseTwo

/- At the exit of generation, observe the entry printed to the caller
   and re-read the published files. The process log can neither choose
   these replies nor replace them with its last internal buffer. -/
namespace Production.Native
open PartC
open ThorInput (Bytes word)
set_option autoImplicit false

-- Paths here are physical keys. For a directory, children is the full
-- immediate listing of Odin sources, before conditional compilation.
-- Record child keys in full, in the filesystem's own spelling.
inductive Entry where
  | file (name : String)
  | packageDir (name : String) (children : List String)
  deriving DecidableEq

def Entry.name : Entry → String
  | .file n | .packageDir n _ => n

def Entry.names : Entry → List String
  | .file n => [n]
  | .packageDir _ ns => ns

-- Unambiguous private encoding of the entry in Target.settings.
-- The remaining settings are fixed by the independent request policy.
def Entry.prefix : Entry → List String
  | .file n => ["file",n]
  | .packageDir n _ => ["package",n]

structure Returned where
  lastLine : Bytes
  entry : Entry
  -- The OS snapshot includes siblings the compiler did not select.
  visible : Tree

def Returned.disk (r : Returned) (key : String) := r.visible.lookup key

-- Use identical directory boundaries for the ordinary listing and
-- the Odin-only listing. A root already contains its final separator.
def immediate (dir key : String) : Bool :=
  let base := ThorFrontResolve.spelling dir
  let path := ThorFrontResolve.spelling key
  [47,92].any fun separator =>
    let stem := if base.getLast? == some 47 || base.getLast? == some 92 then base
      else base ++ [separator]
    let leaf := path.drop stem.length
    stem.isPrefixOf path && !leaf.isEmpty && !leaf.contains 47 && !leaf.contains 92

def childOf (dir key : String) := immediate dir key && key.endsWith ".odin"

def Entry.wellFormed : Entry → Bool
  | .file n => n.endsWith ".odin"
  | .packageDir n ns => !ns.isEmpty && ns.all (childOf n) && decide ns.Nodup

def Returned.complete (r : Returned) : Bool :=
  let names := r.visible.map Prod.fst
  decide names.Nodup &&
    match r.entry with
    | .file _ => true
    | .packageDir dir keys => names.all fun k => !childOf dir k || keys.contains k

def Returned.exact (r : Returned) (tree : Tree) : Bool :=
  let keys := tree.map Prod.fst
  r.complete && !r.entry.name.isEmpty && r.lastLine == ThorFrontResolve.spelling (r.entry.name ++ "\n") &&
    r.entry.wellFormed && decide keys.Nodup &&
    r.entry.names.all (fun key => keys.contains key) &&
    tree.all (fun item => r.disk item.1 == some item.2)

def Returned.matches (r : Returned) (y : Target) : Bool :=
  r.exact y.files && r.entry.prefix.isPrefixOf y.settings

theorem bytes {r : Returned} {tree} (ok : r.exact tree = true) :
    r.lastLine = ThorFrontResolve.spelling (r.entry.name ++ "\n") ∧ r.entry.wellFormed ∧
    (tree.map Prod.fst).Nodup ∧
    (∀ k ∈ r.entry.names, ∃ b, (k,b) ∈ tree) ∧
    ∀ k b, (k,b) ∈ tree → r.disk k = some b := by
  simp only [Returned.exact,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨_,line⟩,good⟩,unique⟩,source⟩,all⟩ := ok
  refine ⟨line,good,unique,?_,fun k b hit => all (k,b) hit⟩
  intro k hit
  obtain ⟨⟨name,b⟩,member,eq⟩ := List.mem_map.mp (source k hit)
  exact ⟨b,eq ▸ member⟩

theorem missing {r : Returned} {tree k}
    (entry : k ∈ r.entry.names) (gone : r.disk k = none) : r.exact tree ≠ true := by
  intro ok
  obtain ⟨_,_,_,present,reads⟩ := bytes ok
  obtain ⟨b,hit⟩ := present k entry
  have := reads k b hit
  rw [gone] at this
  contradiction

theorem changed {r : Returned} {tree k b}
    (selected : (k,b) ∈ tree) (now : r.disk k ≠ some b) : r.exact tree ≠ true :=
  fun eq => now ((bytes eq).2.2.2.2 k b selected)

theorem noOmission {r : Returned} {tree dir ns k b}
    (ok : r.exact tree) (kind : r.entry = .packageDir dir ns)
    (present : (k,b) ∈ r.visible) (belongs : childOf dir k) :
    ∃ content, (k,content) ∈ tree ∧ r.disk k = some content := by
  have has := bytes ok
  simp only [Returned.exact,Bool.and_eq_true] at ok
  have complete := ok.1.1.1.1.1.1
  simp only [Returned.complete,kind,Bool.and_eq_true,List.all_eq_true] at complete
  have included := complete.2 k (List.mem_map_of_mem present)
  simp [belongs] at included
  have member : k ∈ r.entry.names := by rw [kind]; exact included
  obtain ⟨b',inTree⟩ := has.2.2.2.1 k member
  exact ⟨_,inTree,has.2.2.2.2 _ _ inTree⟩

private def testTree : Tree := [("out/main.odin",[65]),("out/helper.odin",[66])]
private def directory : Returned := ⟨word "out\n",.packageDir "out" (testTree.map Prod.fst),
  testTree⟩
example : directory.exact testTree = true := by decide +kernel
example : directory.exact (testTree.take 1) = false := by decide +kernel
example : directory.exact (testTree ++ testTree) = false := by decide +kernel
example : directory.exact [("out/main.odin",[66]),("out/helper.odin",[65])] = false := by
  decide +kernel
example : ({directory with lastLine := word "previous\n"}).exact testTree = false := by
  decide +kernel
example : childOf "out" "outside/a.odin" = false ∧ childOf "out" "out/sub/a.odin" = false ∧
    childOf "out" "out/main.odin.map.json" = false := by decide +kernel

example : ({directory with visible := ("out/extra.odin",[])::testTree}).exact testTree = false := by
  decide +kernel
example : ({directory with visible := ("out/other/a.odin",[])::testTree}).exact testTree = true := by
  decide +kernel
example : ({directory with visible := testTree ++ testTree}).exact testTree = false := by
  decide +kernel
example : ({directory with entry := .file "out/main.odin", lastLine := word "out/main.odin\n"}).exact (testTree.take 1) = true := by decide +kernel

example : childOf "/" "/main.odin" ∧ childOf "/π/" "/π/test.odin" ∧
    childOf "out\\" "out\\unit.odin" ∧ ¬ childOf "out/" "out//unit.odin" ∧
    ¬ immediate "/π/" "/π/" := by decide +kernel

private def unicodeFile := "π.odin"
private def unicodeTree : Tree := [(unicodeFile,[])]
private def unicodeEntry : Returned :=
  ⟨[207,128,46,111,100,105,110,10],.file unicodeFile,unicodeTree⟩
example : unicodeEntry.exact unicodeTree ∧
    ¬ ({unicodeEntry with lastLine := word "π.odin\n"}).exact unicodeTree := by decide +kernel

end Production.Native
