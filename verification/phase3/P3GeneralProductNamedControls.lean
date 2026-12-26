import P3GeneralProductInteractions
import P3GeneralProductReplaced
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

set_option synthInstance.maxSize 512

def extraOwner := fieldChange bareResults "saved = make([]int, 2)"
  "saved = make([]int, 4)\n    saved = make([]int, 2)"
def oldCopy := fieldChange replaceResults "delete(c.inner.data)" ""
def staleCopy := fieldChange replaceResults "delete(c.inner.data)"
  "delete(c.inner.data)\n    fmt.println(c.inner.data[0])"
def duplicate := fieldChange swapResults "r.second, r.first" "r.second, r.second"
def freed := fieldChange bareResults "    return\n" "    defer delete(saved)\n    return\n"
def lost := fieldChange branchResults "        part = xs[:1]" "        part = make([]int, 2)"
def zeroHeader := fieldChange bareResults "    saved = make([]int, 2)" ""
def wrongField := fieldChange nestedResults "result.part = xs[1:]" "result.part = result.inner.data[:]"
def reassigned := fieldChange nestedResults "result.marker = 17"
  "result.marker = 17\n    result.inner.data = make([]int, 3)"
def forbidden := fieldChange bareResults "defer fmt.println(len(saved))" "defer saved = make([]int, 2)"
def noCell := fieldChange bareResults "saved = make([]int, 2)" "saved := make([]int, 2)"
def wrongType := fieldChange nestedResults "result.marker = 17" "result.marker = false"
def missing := fieldChange nestedResults "result.inner.data =" "result.missing.data ="
def orphan := fieldChange passResults "part, saved =" "part ="
def staleAlias := fieldChange replaceResults "b.inner.data = make([]int, 3)"
  "delete(b.inner.data)\n    b.inner.data = make([]int, 3)"

def dropTwice := fieldChange resetResults "delete(saved)" "delete(saved)\n    delete(saved)"
def losePartial := fieldChange partialResults "    delete(r.first)\n" ""
def doubleField := fieldChange partialResults "delete(r.first)" "delete(r.first)\n    delete(r.first)"
def overwriteOnExit := fieldChange bareResults "    return\n" "    return part, make([]int, 2)\n"

def malformedSlots := [forbidden,noCell,wrongType,missing,orphan]
def formedSlots := [extraOwner,oldCopy,lost,zeroHeader,wrongField,
  reassigned,losePartial,overwriteOnExit]

theorem slotTypes : malformedSlots.all (fun fs => (program host (input fs .build)).isNone) := by
  decide +kernel

-- Check each fixture separately so that kernel reduction need not
-- retain every execution at once. The result still relates each
-- source to its expected outcome at the same position.
theorem consCase {α β : Type} {f : α → Option β} {a : α} {b : β} {xs : List α} {ys : List β}
    (first : f a = some b) (later : xs.mapM f = some ys) :
    (a::xs).mapM f = some (b::ys) := by
  simp only [List.mapM_cons,first,later]
  rfl

-- A malformed program cannot stand in for a lost owner or a failed
-- return promise. Require successful formation of every test here.
theorem slotFailures :
    formedSlots.mapM diagnosis = some [
      "outstanding","outstanding","wrong result parent","result has no backed value",
      "wrong result parent","outstanding","outstanding","outstanding"] := by
  unfold formedSlots
  iterate 8
    apply consCase
    · decide +kernel
  rfl

theorem diagnosed {fs r} (done : inspectSource host (input fs .build) 250 = some r) :
    diagnosis fs = some "empty" := by
  obtain ⟨p,built,result⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨⟨zs,a⟩,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨final,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases final with
  | cons => contradiction
  | nil =>
    have good : a.result = .returned [] := by simpa [guard,failure] using ok
    simp [diagnosis,built,found,good,paid]

theorem noSlotEvidence :
    formedSlots.all (fun fs => (inspectSource host (input fs .build) 250).isNone) := by
  apply List.all_eq_true.mpr
  intro fs mem
  cases hit : inspectSource host (input fs .build) 250 with
  | none => rfl
  | some r =>
    obtain ⟨i,atFs⟩ := List.mem_iff_getElem?.mp mem
    have same := (Origins.position slotFailures).2 i
    rw [atFs,Option.bind_some,diagnosed hit] at same
    have inside := List.mem_of_getElem? same.symm
    simp at inside

-- Neither case relies on a bad access in the caller. Reading a slice
-- length needs only its header. Both contracts must fail at the call.
def quiet := fieldChange (fieldChange (fieldChange freed
  "    s[1] = 47\n" "") "s[1]" "len(s)") "    delete(s)\n" ""
def quietSwap := fieldChange duplicate "    delete(x.second)\n" ""

theorem badHandoff :
    [quiet,quietSwap].all (fun fs =>
      checkedInputs fs == some [true,false] && (observation fs).isNone) := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
