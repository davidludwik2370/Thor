import P3GeneralSourceViewAccess
import P3GeneralSourceLink
import P3PackageLink

/- Link a finite set of specializations, never a tree of dynamic calls.
   This step constructs code only. Admission of the whole request,
   including initializers and mandatory checks, precedes execution. -/
namespace Production.Standard.General.Source.Raw.Body
open PartC (Site Callee Platform)
open Sequence.Fold Control Equations Resolved.Core
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command}

abbrev Rows (s : Universe) (cmd : Argv.Command) := List (Routine s cmd)
def Routine.key (r : Routine s cmd) := r.proc.head.key

def bodies (rs : Rows s cmd) : Bodies Item (s.files.map Prod.fst) cmd :=
  [rs.map Routine.proc]

def choices (rs : Rows s cmd) (k : Callee) := rs.filter (fun r => decide (r.key = k))

theorem agrees (rs : Rows s cmd) (k) :
    matching (bodies rs) k = (choices rs k).map Routine.proc := by
  simp only [bodies,matching,List.flatten_cons,List.flatten_nil,List.append_nil,List.filter_map]
  rfl

-- A simple path through a finite table visits each entry at most
-- once. Expand by one edge per declaration. Then require closure
-- independently, including calls back to a previous entry.
def needed (rs : Rows s cmd) (root : Callee) : List Callee :=
  rs.foldl (fun ks _ =>
    (ks ++ rs.flatMap (fun r => if ks.contains r.key then r.calls else [])).eraseDups) [root]

def closes (rs : Rows s cmd) (root : Callee) :=
  (root :: rs.flatMap Routine.calls).all (fun k => (choices rs k).length == 1)

def assembleAt (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (root : Callee) :
    Option (Rows s cmd) := do
  let rs := (declarations s).filterMap (routine s a cmd)
  let keys := needed rs root
  let graph := rs.filter fun r => keys.contains r.key
  guard (graph.all fun r => r.tests.all (·.value))
  guard (Views.valid graph)
  guard (closes graph root)
  return graph

variable {a : Catalog.Answers} {root : Callee} {ds : Rows s cmd}

theorem constructed (ok : assembleAt s a cmd root = some ds) :
    closes ds root ∧ ∀ r ∈ ds, routine s a cmd r.proc.head.key.1 = some r := by
  simp only [assembleAt,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,closed,rfl⟩ := ok
  refine ⟨by simpa [guard] using closed,?_⟩
  intro r mem
  obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp (List.mem_filter.mp mem).1
  rw [(origin hit).2.1]
  exact hit

-- No user-supplied body, alternate interpretation of a signature or
-- duplicate target. A cycle needs exactly the same closure as a leaf.
theorem linkedAt (ok : assembleAt s a cmd root = some ds) {k : Callee}
    (use : k ∈ root :: ds.flatMap Routine.calls) :
    represents s a (bodies ds) k := by
  have ready := constructed ok
  have size := List.all_eq_true.mp ready.1 k use
  obtain ⟨r,eq⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp size)
  have mem : r ∈ choices ds k := by rw [eq]; simp
  have inside := List.mem_filter.mp mem
  have name : r.proc.head.key = k := of_decide_eq_true inside.2
  refine ⟨r.proc,by rw [agrees,eq]; rfl,?_⟩
  rw [← name]
  exact (origin (ready.2 _ inside.1)).1

theorem edge (ok : assembleAt s a cmd root = some ds) {r k} (caller : r ∈ ds)
    (written : k ∈ r.calls) : represents s a (bodies ds) k :=
  linkedAt ok (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,caller,written⟩))

-- This is the executable body after package initialization and before
-- finalization. It only has an executable entry, not an exported API.
def executableBody (ds : Rows s cmd) (root : Callee) : Project Item :=
  {Resolved.Core.main [] root with table := Linking.table (linked (bodies ds))}

-- Form one edge per active project import using the selected package
-- identity. SDK imports are leaves. Distinct paths to the same package
-- and local import names must not change the dependency relation.
def dependencies (p : Catalog.Project) (a : Catalog.Answers) :=
  p.units.flatMap fun src => src.files.flatMap fun f =>
    (Catalog.present a f.imports).filterMap fun use =>
      (p.units.find? (·.identity == use.owner)).map fun dst => (src.path,dst.path)

def ordered (p : Catalog.Project) (a : Catalog.Answers) :=
  let dirs := p.units.map (·.path)
  Packages.ordered (dependencies p a) dirs.length dirs

def selectedGraph (s : Universe) (i : Origins.Prepared) :
    Option (Callee × Rows s (Requests.project i.command)) := do
  let a := Question.answers (← Question.solve s)
  guard (ordered s.project a)
  let root ← entry i s a
  return (root,← assembleAt s a (Requests.project i.command) root)

theorem noImportCycle {i : Origins.Prepared} {rows}
    (ok : selectedGraph s i = some (root,rows)) :
    ∃ ds, Question.solve s = some ds ∧ ordered s.project (Question.answers ds) = true := by
  simp only [selectedGraph,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,solved,_,h,_⟩ := ok
  exact ⟨ds,solved,by simpa [guard] using h⟩

theorem main {i : Origins.Prepared} {rows}
    (ok : selectedGraph s i = some (root,rows)) :
    mainCall (bodies rows) root = some (enterMain root) ∧
    ∃ d, matching (bodies rows) root = [d] ∧
      ∀ n, ((executableBody rows root).table root).map (fun f => f root.1 [] n) =
        Equations.meaning (Requests.project i.command) (d.rules root.1 [] n) d.form := by
  simp only [selectedGraph,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨ds,solved,_,_,k,start,x,graph,rfl,rfl⟩ := ok
  have first : chooseMain i s = some k := by simp [chooseMain,solved,start]
  obtain ⟨h,d,one,_,act⟩ := begins solved first (linkedAt graph List.mem_cons_self)
  exact ⟨h,d,one,fun n => (act n).1⟩

noncomputable def prepared (w : ThorShipReads.World) (p : Platform) (request : Origins.Prepared) :
    Option (Project Item) := do
  let img ← config p request
  guard (["amd64","arm64","aarch64"].contains img.arch)
  let src ← collect w p request
  let (k,rs) ← selectedGraph src request
  return executableBody rs k

noncomputable def fromSource (w : ThorShipReads.World) (p : Platform) (i : Origins.Prepared) :=
  if Requests.executable i.command then prepared w p (Requests.key i) else none

theorem shared {i j} (w : ThorShipReads.World) (p : Platform)
    (h : Requests.Same i j) : fromSource w p i = fromSource w p j := by
  simp only [fromSource,Requests.key,h.1,h.2.1,ite_true,h.2.2]

end Production.Standard.General.Source.Raw.Body
