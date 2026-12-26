import P3HostBridge
import P3HostPauses
import P3HostTests

namespace Production.Standard.Flow.Bridge.Tests
open PartC Host.Alignment
open Host.Tests (action choose done emit x y place recurse heap running)
open ThorShipReads (run)
set_option autoImplicit false

def on (event : Option Effect) (value : Value) (s : Shared) : Host.Process :=
  ⟨Bool,false,fun _ stage => if stage then .halt (.returned [value]) s else .advance event true⟩

theorem onResult (event value s) :
    (on event value s).result = some ⟨event.toList,.returned [value],s⟩ :=
  Host.Process.finished.mpr ⟨2,by cases event <;> rfl⟩

theorem wrong {ev v s e' v' s'} (aligned : Equivalent (on ev v s) (on e' v' s')) :
    ev.toList = e'.toList ∧ v = v' ∧ s = s' := by
  have eq := exactResult aligned
  rw [onResult,onResult] at eq
  simpa using eq

example : ¬Equivalent (on (some (emit x)) y heap.shared) (on none y heap.shared) :=
  fun h => by cases (wrong h).1
example : ¬Equivalent (on (some (emit x)) x heap.shared) (on (some (emit x)) y heap.shared) :=
  fun h => by cases (wrong h).2.1
example : ¬Equivalent (on none x heap.shared) (on none x {heap.shared with external := [0]}) :=
  fun h => by cases (wrong h).2.2
example : ¬Equivalent recurse.process (action x).process := by
  intro h
  have a : (action x).process.result = none :=
    (Host.Process.diverges _).mpr ((bothDiverge h).mp running)
  have b : (action x).process.result = some (done x) := Host.Process.finished.mpr ⟨2,rfl⟩
  rw [a] at b
  contradiction

def trace (j : Host.Job) (n : Nat) := padded j.process n

theorem extra (j n) : Equivalent (trace j n) j.process :=
  ⟨fun b a => padding j.process n a b,reverse (aligned j.process n),starts j.process n n 0⟩

def inner : Site := ("helper.thor",14,18)
def fail := choose (Eval.trap inner "invalid index")
def bad : Cause := ⟨"comptime","host-failure",place,[inner]⟩

-- The subsequent branch is deliberately unsupported. It must never be
-- reached after the trap. Both models must give the same two locations.
theorem trapped (w n) (later : List Value → Shared → Plan) :
    Related w (.demand .value place (trace fail n) later)
      (.compute .value place fail (fun _ _ => .unsupported)) := by
  apply Related.job (extra _ _)
  intro z vs stopped answer
  have r : fail.process.result = some ⟨[],.trapped inner "invalid index",heap.shared⟩ :=
    Host.Process.finished.mpr ⟨1,rfl⟩
  rw [exactResult (extra _ _),r] at stopped
  cases stopped
  contradiction

example (w n later) :
    resolve w [] (.demand .value place (trace fail n) later) = some (.invalid bad []) := by
  have eq := matched (trapped w n later) []
  rw [Host.noRetry (z := ⟨[],.trapped inner "invalid index",heap.shared⟩)
    (Host.finished.mpr ⟨1,rfl⟩) rfl,run] at eq
  cases h : resolve w [] (.demand .value place (trace fail n) later) with
  | none => rw [h] at eq; contradiction
  | some d =>
    rw [h] at eq
    cases d with
    | valid => contradiction
    | invalid c cs =>
      change c = bad ∧ cs = [] at eq
      rw [eq.1,eq.2]

-- An actual query cannot be discharged with an unavailable answer.
example (q : ThorShipReads.Query) (f h) :
    ¬Related (fun _ => none) (.ask q f) (.ask q h) := by
  intro path
  cases path with | ask same => contradiction

-- Successful requests must feed the values and storage contents
-- of the preceding request to the continuation, even across delays.
def second : Cause := ⟨"check","later",inner,[]⟩
def next (vs : List Value) (s : Shared) : Plan :=
  if vs = [x] ∧ s.external = x.bits then .reject second [] else .reject bad []
def proceed (vs : List Value) (s : Shared) : Host.Plan :=
  if vs = [x] ∧ s.external = x.bits then .refuse second [] else .unsupported

theorem passed (w n) :
    Related w (.demand .value place (trace (action x) n) next)
      (.compute .value place (action x) proceed) := by
  apply Related.job (extra _ _)
  intro z vs reached values
  have r : (action x).process.result = some (done x) := Host.Process.finished.mpr ⟨2,rfl⟩
  rw [exactResult (extra _ _),r] at reached
  cases reached
  cases values
  exact .denied _ _

example (w n f) :
    Related w (.demand .value place (trace recurse n) f)
      (.compute .value place recurse (fun _ _ => .unsupported)) := by
  apply Related.job (extra _ _)
  intro z vs reached _
  rw [exactResult (extra _ _),(Host.Process.diverges _).mpr running] at reached
  contradiction

end Production.Standard.Flow.Bridge.Tests
