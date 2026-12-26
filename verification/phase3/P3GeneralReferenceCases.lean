import P3GeneralReference
import P3GeneralPackageCases
import P3GeneralTypedCases

namespace Production.Standard.General.Reference.Tests
open PartC Control Control.Cases Source Source.Cases Source.Package.Tests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def rootOp : Fragment W := ⟨separate [] [num],fun _ => .call (key 2) (site 8) []⟩
def entryTree : Node W := .apply ⟨site 8,.thor,.inheritOdin .operation,[],[]⟩ rootOp []
def start : Rules W := ⟨false,fun _ => some rootOp,fun _ => none⟩

theorem prepared : Prepared start (fun _ => True) (fun _ => some entryTree) := by
  refine ⟨fun _ => iff_of_true trivial rfl, ?_⟩
  intro _ tree eq
  cases eq
  refine ⟨[num], .node ⟨rfl,rootOp,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ (by simp),?_⟩
  exact .formed .nil (show separate [] [num] [] [num] from ⟨rfl,rfl⟩)

def app : Program W :=
  ⟨8,by decide,List.map Pilot.encode,⟨[],[],[],[]⟩,fun _ _ => True,
    fun _ => True,fun _ => some entryTree,start,prepared,install decl,good,installed⟩

def treeTable (bodyTerm : Code) : Table W := fun k => if k = key 2 then
    some (fun _ vs _ => if vs = [] then bodyTerm
      else .action (.stop (.failed "unmatched argument count"))) else none

theorem actualCall :
    Flow.finish 100 (config app.selected (Authority.enter Literal.initial [])
        (evaluate entryTree) [] 0) =
      some ⟨trace [4],.returned [Pilot.encode 4],Literal.initial⟩ := by
  have table : app.source.table = treeTable (evaluate body) := by
    funext k
    change Package.canonical (install decl) k = _
    unfold Package.canonical install treeTable
    split
    · apply congrArg some
      funext _ vs _
      cases vs <;> rfl
    · rfl
  rw [app.same]
  have replace : app.source = {app.source with table := treeTable (evaluate body)} := by
    conv => rhs; rw [← table]
  have bodyEq : evaluate body = decision.operation [mark 4,mark 5] := by
    simp only [body,evaluate,List.map_cons,List.map_nil]
    rfl
  rw [replace, bodyEq]
  simp only [entryTree,evaluate,List.map_nil]
  decide +kernel

def failed : Flow.Plan := .reject ⟨"check","missing package",site 8,[]⟩ []
def route (q : ThorShipReads.Query) : Flow.Plan :=
  .ask q (fun v => if v.isSome then app.plan else failed)
theorem both (q) : FromRules (.fragments W) (route q) := by
  apply FromRules.ask
  intro v
  split
  · exact .program (.package app)
  · exact .reject _ _

theorem present {q v} {w : ThorShipReads.World} (got : w q = some v) (effects) :
    Flow.resolve w effects (route q) = some (.valid (app.semantics effects)) := by
  rw [route,Flow.resolve,got]
  exact (app.outcome w effects).1

theorem absent {q} {w : ThorShipReads.World} (got : w q = none) (effects)
    (p : Terminal (.fragments W)) (all) : ¬Reaches w p all (route q) effects := by
  intro path
  have ok := follows path
  simp [route,Flow.resolve,got,failed] at ok

end Production.Standard.General.Reference.Tests

namespace Production.Standard.General.Reference.ClosedTests
open PartC Resolved.Core Resolved.Core.Tests
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

def api : Public := ⟨[],[],[],[]⟩
def requested (_ : Context) (_ : Observation) := True
def readFiles (ds : Files) := prepare ds entryKey api requested
def observed (ds : Files) : Option Flow.Answer := do
  let m ← readFiles ds
  let q ← starts m.project
  Flow.finish 480 q

def callbackFiles (yes : Bool) : Files := [[runExpr (demo yes)],[total]]
def wrongTarget : Expr := .callback (site 16) true (.literal (.callback (some (site 404,[])))) [lit 2]

theorem sourcePrograms :
    observed (callbackFiles true) = some (expected [1,2,3,6]) ∧
    observed (callbackFiles false) = some (expected [7]) ∧
    observed (namedFiles arg) = some (expected [9,2]) ∧
    observed (namedFiles arg) ≠ some (expected [9,9]) ∧
    (readFiles (namedFiles (flag false))).isSome = false ∧
    (readFiles [[front]]).isSome = false ∧
    (readFiles [[front,total],[total]]).isSome = false ∧
    (readFiles [[runExpr (.conditional (flag true) (display (lit 1)) (display wrongTarget))],
      [total]]).isSome = false := by
  decide +kernel

theorem bothOutcomes (q : ThorShipReads.Query) :
    ∃ (m n : Main), readFiles (callbackFiles true) = some m ∧
      readFiles (namedFiles arg) = some n ∧
      FromRules .core (.ask q fun reply => if reply.isSome then
        m.project.plan api requested else n.project.plan api requested) := by
  have yes := (preparedExactly _ _ api requested).mpr composed.1
  have no := (preparedExactly _ _ api requested).mpr namedSlots.1
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp no
  refine ⟨m,n,hm,hn,.ask ?_⟩
  intro v
  split
  · exact (preparedProgram hm).2.2.2.2
  · exact (preparedProgram hn).2.2.2.2

end Production.Standard.General.Reference.ClosedTests
