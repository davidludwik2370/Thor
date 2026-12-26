import P3MapProofs
import P3MapTrace
import P3CalibrationCases

namespace Production.Standard.Packages.Parallel
open PartC Flow
open Calls.Mapping (policy machine Mode)
open RequestTests (host)
open Reviewed.Tests (prepared ask)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def ready (text : String) (jobs : Nat) : Option Program := do
  let src ← Calibration.visit text
  guard (src.code.flatMap (fun f => f.2.errors)).isEmpty
  let w ← Stage.replay jobs (Stage.schedule src.code)
  guard (w.events.isEmpty && (w.code.lookup "main").isSome)
  guard (Calls.Mapping.enabled w.code)
  return {src with code := w.code}

def start (fs : Calls.Package) : Config (machine fs) :=
  (Blocks.Tests.initialHeap [],.parent (Calls.Tests.start fs))

def sample (text : String) (choose : Mode → Nat) (jobs steps : Nat) : Option Answer := do
  let g ← ready text jobs
  play (m := machine g.code) choose steps (start g.code)

def bad (text : String) (jobs steps : Nat) : Option (List Site) := do
  let g ← ready text jobs
  violation steps (start g.code) []

def order := include_str "fixtures/mapping/order.thor"
def named := include_str "fixtures/mapping/named.thor"
def nested := include_str "fixtures/mapping/nested.thor"
def negative := include_str "fixtures/mapping/negative.thor"
def stale := include_str "fixtures/mapping/stale.thor"

variable {text : String} {jobs steps : Nat} {g : Program}

def meaning (g : Program) := runtime (g.prepared g.code) []

theorem selected (hit : ready text jobs = some g) :
    Calibration.loaded text ∧ (g.code.lookup "main").isSome ∧
    Calls.Mapping.enabled g.code ∧
    ∀ {env : Scope.Equipment} (more : Source) {act : ThorShipPlan.Action},
    act ∈ [.build,.run,.vet] → env host (Scope.profile host (prepared text act).command) →
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.valid (meaning g)) := by
  simp [ready,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨p,seen,clean,w,computed,⟨silent,main⟩,mapped,rfl⟩ := hit
  have clear : p.code.flatMap (fun f => f.2.errors) = [] := by simpa using clean
  have read : Calibration.loaded text := by
    unfold Calibration.visit at seen
    dsimp only at seen
    split at seen <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  refine ⟨read,by simpa using main,mapped,?_⟩
  intro env more act included supported
  rw [Calibration.first more included supported seen,Program.staged clear computed,silent]
  rfl

theorem begins {fs} (hasMain : (fs.lookup "main").isSome) :
    Flow.enter (machine fs) (initial [] []) = some (start fs) := by
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp hasMain
  simp only [Flow.enter,initial,machine,Calls.enter,h,start,Calls.Tests.start,Option.getD,Option.map]
  rfl

theorem possible {choose : Mode → Nat} {result : Answer}
    (hit : ready text jobs = some g) (ok : sample text choose jobs steps = some result) :
    (meaning g).may (initial [] []) (.finite result.output result.result result.shared) := by
  obtain ⟨_,main,on,_⟩ := selected hit
  simp only [sample,hit] at ok
  unfold meaning runtime Program.prepared Calls.Mapping.runtime
  simp only [on,ite_true]
  exact ⟨_,begins main,Or.inl (played (m := machine g.code) choose ok)⟩

theorem fault {trace} (hit : ready text jobs = some g) (e : bad text jobs steps = some trace) :
    Vetting.Failure (meaning g).memory trace := by
  obtain ⟨_,main,on,_⟩ := selected hit
  simp only [bad,hit] at e
  unfold meaning runtime Program.prepared Calls.Mapping.runtime
  simp only [on,ite_true]
  exact failed (m := machine g.code) (.start ⟨[],[],Flow.emptyInput,begins main⟩) e

def prints (lines : List String) : Answer :=
  ⟨lines.map (fun s => .io "stdout" (ThorFrontResolve.spelling s ++ [10])),.returned [],Literal.initial⟩

def firstRemote := prints ["3","4","1","2","[2, 4, 6, 8]"]
def firstCaller := prints ["1","2","3","4","[2, 4, 6, 8]"]

theorem remotePath : sample order (policy false 0) 240 500 = some firstRemote := by decide +kernel
theorem callerPath : sample order (policy true 0) 240 500 = some firstCaller := by decide +kernel

-- A missing descriptor array, a missing task table, or failure to
-- create lane 1 all give local execution in this two-range batch.
theorem fallbacks : [1,2,4,16].all (fun mask =>
    sample order (policy false (5*mask)) 240 500 == some firstCaller) := by decide +kernel

theorem dynamic : sample named (policy false 0) 240 600 =
    some (prints ["91","[4, -4, 2, 8, 4]","[3, -5, 1, 7, 3]"]) := by decide +kernel

-- Independent inner allocations at the very same source site.
theorem nesting : sample nested (policy true 0) 240 900 =
    some (prints ["[10, -8]","[]"]) := by decide +kernel

theorem priority : (sample negative (policy false 0 true) 240 300).map Answer.result =
    some (.trapped ("/p/main.thor",151,183) "pmap: workers must be nonnegative") := by decide +kernel
theorem refused : (sample order (policy false 0 true) 240 300).map Answer.result =
    some (.trapped ("/p/main.thor",226,252) "pmap: could not allocate the output slice") := by decide +kernel

def trace : List Site := [("/p/main.thor",107,216),("/p/main.thor",125,139),
  ("/p/main.thor",120,121),("/p/main.thor",144,147),("/p/main.thor",157,166),
  ("/p/main.thor",177,195),("/p/main.thor",177,195),("/p/main.thor",177,195)]

theorem staleRead : bad stale 240 500 = some trace := by decide +kernel

-- The deterministic route cannot certify even the successful schedules.
example : Calibration.trial order 240 500 = none := by decide +kernel

end Production.Standard.Packages.Parallel
