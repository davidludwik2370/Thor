import P3Host

namespace Production.Host.Tests
open PartC
open ThorShipReads (run)
set_option autoImplicit false

def place : Site := ("entry.thor",14,18)
def heap : Heap := ⟨⟨[],[],[],[],[],[]⟩,1⟩
def choose (body : Eval.Code) : Job := ⟨⟨heap,body⟩,fun _ => none,fun _ => 0⟩
def x : Value := ⟨"u8",[1],[]⟩
def y : Value := ⟨"u8",[2],[]⟩
def rt : Runtime := ⟨⟨[],[],[],[]⟩,fun _ => none,fun _ => some ⟨heap,.finish (.normal [])⟩,
  fun _ _ => False⟩
def emit (v : Value) : Effect := .io "stdout" v.bits
def action (v : Value) := choose (.step fun h =>
  .resume [v] {h with shared := {h.shared with external := v.bits}} (some (emit v)))
def done (v : Value) := End.mk [emit v] (.returned [v]) {heap.shared with external := v.bits}

example : eval (action x) 1 0 (action x).initial = none ∧
    eval (action x) 2 0 (action x).initial = some (done x) := by decide +kernel
example (v) : result (action v) = some (done v) := finished.mpr ⟨2,rfl⟩

-- The second step requires the first value and the final shared state.
def checked (expected : Value) (tail : Plan) (vs : List Value) (s : Shared) :=
  if vs = [expected] ∧ s.external = expected.bits then tail else .unsupported
def next := Plan.compute .value place (action y) (checked y (.ready rt))
def both := Plan.compute .value place (action x) (checked x next)

theorem bothWork (w) : Accepted w both [emit x,emit y] rt := by
  have last : Accepted w next [emit y] rt :=
    .step (time := 2) (z := done y) (vs := [y]) (es := []) place rfl rfl
      (by change Accepted w (.ready rt) [] rt; exact .ready _)
  exact .step (time := 2) (z := done x) (vs := [x]) (es := [emit y]) place rfl rfl last

theorem exactOrder (w) : run w (analyze both) =
    some (.accepts (rt.program [emit x,emit y])) := returns.mpr (replay (bothWork w) [])

example (w code) (accepted : run w (analyze both) = some (.accepts code)) :
    ¬code.hostEffects [emit y,emit x] ∧ ¬code.hostEffects [emit x] ∧
    ¬code.hostEffects [emit x,emit x,emit y] := by
  rw [exactOrder] at accepted
  cases accepted
  change ¬ [emit y,emit x] = [emit x,emit y] ∧ ¬ [emit x] = [emit x,emit y] ∧
    ¬ [emit x,emit x,emit y] = [emit x,emit y]
  decide +kernel

example (w rest) : run w (analyze (.compute .value place (choose (Eval.trap place "panic")) rest)) =
    some (.rejects ⟨"comptime","host-failure",place,[]⟩ []) := by
  rw [returns,noRetry (z := ⟨[],.trapped place "panic",heap.shared⟩)
    (finished.mpr ⟨1,rfl⟩) rfl]
  rfl

-- The primary span is the demand. A distinct helper site survives,
-- even if it has the same byte offsets in another file.
theorem nestedTrap (w rest mode) (inside : Site) (different : inside ≠ place) :
    run w (analyze (.compute mode place (choose (Eval.trap inside "panic")) rest)) =
      some (.rejects ⟨"comptime","host-failure",place,[inside]⟩ []) := by
  rw [returns,noRetry (z := ⟨[],.trapped inside "panic",heap.shared⟩)
    (finished.mpr ⟨1,rfl⟩) rfl]
  simp [run,error,jobCause,beq_eq_false_iff_ne.mpr different]

example (w rest) :
    run w (analyze (.compute .statement place
      (choose (Eval.trap ("lib.odin",14,18) "bounds")) rest)) =
      some (.rejects ⟨"comptime","host-failure",place,[("lib.odin",14,18)]⟩ []) := by
  rw [returns,noRetry (z := ⟨[],.trapped ("lib.odin",14,18) "bounds",heap.shared⟩)
    (finished.mpr ⟨1,rfl⟩) rfl]
  rfl

example (w rest) :
    run w (analyze (.compute .value place (choose (Eval.pureValues [x,y])) rest)) =
      some (.rejects ⟨"comptime","host-result-count",place,[]⟩ []) := by
  rw [returns,noRetry (z := ⟨[],.returned [x,y],heap.shared⟩) (finished.mpr ⟨1,rfl⟩) rfl]
  rfl

example : answer .value (.returned []) = none ∧
    answer .statement (.returned []) = some [] ∧
    answer .statement (.failed "illegal") = none := by decide +kernel

def call := Eval.Code.dispatch (place,[]) place []
def recurse : Job := ⟨⟨heap,call⟩,fun _ => some fun _ _ => call,fun _ => 0⟩
theorem running : Continues recurse := by
  refine ⟨fun n => ⟨heap,call,List.replicate n (.caller place)⟩,rfl,fun n => ⟨none,?_⟩⟩
  simp only [List.replicate_succ]
  rfl

example : result recurse = none := (diverges recurse).mpr running
example (w prior next) :
    run w (schedule prior (.compute .value place recurse next)) = some none :=
  infinite.mpr (.here _ _ _ running)

example (w : ThorShipReads.World) : ¬Diverges w .unsupported := by intro h; cases h
example (q next) : ¬Diverges (fun _ => none) (.ask q next) := by
  intro h
  cases h with
  | ask read _ => contradiction

end Production.Host.Tests
