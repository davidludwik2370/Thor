import P3FlowChecks

namespace Production.Standard.Blocks.Tests
open PartC Flow
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

def file := "/p/main.thor"
def source := include_str "fixtures/scopes.thor"
def stale := include_str "fixtures/retired.thor"
def locked := include_str "fixtures/locked.thor"

-- The following equality checks also rule out the default on every
-- fixture. In particular parse failure cannot produce a safety proof.
def exampleScript (text : String) :=
  (read file (spelling text)).getD ⟨("",0,0),[],[]⟩

def safeScript := exampleScript source
def unsafeScript := exampleScript stale
def invalidScript := exampleScript locked

theorem parsed (text : String) (ok : (read file (spelling text)).isSome) :
    read file (spelling text) = some (exampleScript text) := by
  unfold exampleScript
  cases h : read file (spelling text) <;> simp_all

theorem safeRead : read file (spelling source) = some safeScript :=
  parsed _ (by decide +kernel)
theorem staleRead : read file (spelling stale) = some unsafeScript :=
  parsed _ (by decide +kernel)
theorem immutableRead : read file (spelling locked) = some invalidScript :=
  parsed _ (by decide +kernel)

theorem valid : safeScript.errors = [] ∧ unsafeScript.errors = [] := by decide +kernel

def mistake : Cause := ⟨"check","binding-immutable",(file,88,89),[(file,52,53)]⟩
theorem invalid : invalidScript.errors = [mistake] := by decide +kernel

def initialHeap (stdin : ThorInput.Bytes) : Heap := ⟨{Literal.initial with external := stdin},1⟩
def startup (script : Script) (stdin : ThorInput.Bytes) : Config (machine script) :=
  (initialHeap stdin,begin script)

def expected (stdin : ThorInput.Bytes) : Answer :=
  ⟨[.io "stdout" [49,48,10]],.returned [],(initialHeap stdin).shared⟩

-- 64 is the size of this finite witness. There is no cutoff in the
-- definition of a run and no startup input is fixed in the proof.
theorem executes (stdin) :
    finish 64 (startup safeScript stdin) = some (expected stdin) := by
  have closed : finish 64 (startup safeScript []) = some (expected []) := by decide +kernel
  change finish 64 (outside stdin (startup safeScript [])) = _
  rw [changeInput,closed]
  rfl

theorem allInputs : Vetting.Safe (memory (machine safeScript)) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨startup safeScript [],[],[],Flow.emptyInput,rfl⟩
  · rintro q ⟨args,stdin,_,h⟩
    have eq : startup safeScript stdin = q := Option.some.inj h
    rw [← eq]
    exact ⟨_,_,executes stdin⟩

theorem output (args stdin) :
    (runtime (run safeScript) []).must (initial args stdin)
      (.finite [.io "stdout" [49,48,10]] (.returned []) (initialHeap stdin).shared) :=
  ⟨trivial,startup safeScript stdin,rfl,observed (executes stdin)⟩

def trace : List Site :=
  [(file,39,134),(file,57,71),(file,52,53),(file,76,77),(file,90,99),(file,109,113)]

theorem unsafeRead : Vetting.Failure (memory (machine unsafeScript)) trace := by
  have bad : violation 12 (startup unsafeScript []) [] = some trace := by decide +kernel
  exact failed (.start ⟨[],[],Flow.emptyInput,rfl⟩) bad

example : ¬Vetting.Safe (memory (machine unsafeScript)) :=
  fun proof => Vetting.incompatible proof unsafeRead

-- Omitted closing scope, duplicate declaration, unresolved name, a
-- binding leaked out of an if arm and noncanonical bytes all delegate.
def skips (body : String) :=
  (read file (spelling (header ++ body ++ "\nfmt.println(x)\n}\n"))).isNone

example : skips "if true {\nx := 1" := by decide +kernel
example : skips "x := 1\nx := 2" := by decide +kernel
example : skips "x := y" := by decide +kernel
example : skips "if true {\nx := 1\n}" := by decide +kernel
example : skips "x := 9223372036854775808" := by decide +kernel
example : skips "x := 1\na := make([]int, 1)\nb := a[:]\ndelete(b)" := by decide +kernel
example : (read file ((spelling source).set 52 376)).isNone := by decide +kernel
example : (finish 3 (startup safeScript [])).isNone := by decide +kernel
example : (violation 3 (startup unsafeScript []) []).isNone := by decide +kernel

-- A model with an additional output, a trap, a changed visible heap
-- or either kind of divergent behavior fails the same result check.
theorem uniqueOutput {args stdin actual}
    (ran : (runtime (run safeScript) []).may (initial args stdin) actual) :
    actual = .finite [.io "stdout" [49,48,10]] (.returned []) (initialHeap stdin).shared := by
  obtain ⟨q,h,allowed⟩ := ran
  have eq : startup safeScript stdin = q := Option.some.inj h
  subst q
  exact Flow.exclusive (fun _ _ => rfl) (executes stdin) allowed

-- The fault rule does not erase an output that precedes a bad access.
example : ¬begins [.io "stdout" [1]] (.silent []) := by simp [begins]
example : ¬begins [.io "stdout" [1]] (.infinite fun _ => .io "stdout" [2]) := by
  intro wrong
  cases wrong

-- A deliberately opaque action followed by an ordinary return.
-- Its behavior still exists. It earns neither a positive memory proof
-- nor the finite witness of a definite invalid access.
def foreignStep : Flow.Machine where
  Control := Bool
  pointerBytes := 8
  positive := by decide
  start _ := some false
  next q _ := if q then .stop (.returned []) else .opaque (file,52,53) none true

def externalState (b : Bool) : Config foreignStep := (initialHeap [],b)

example : ¬Vetting.Safe (memory foreignStep) :=
  Vetting.stops (s := memory foreignStep) (q := externalState false)
    (site := some (file,52,53)) (r := externalState true) (.start ⟨[],[],Flow.emptyInput,rfl⟩)
    ⟨_,⟨0,rfl⟩,rfl,rfl,rfl⟩
example : Observed (motion foreignStep) (externalState false)
    (.finite [] (.returned []) Literal.initial) := by
  let e : Move foreignStep := ⟨some (file,52,53),some .unsupported,none,externalState true⟩
  have allowed : Allowed (externalState false) e := by
    intro a eq known
    cases Option.some.inj eq
    exact known.elim
  exact ⟨externalState true,.cons (out := none)
    ⟨e,⟨0,rfl⟩,allowed,rfl,rfl⟩ (.nil _),rfl,0,rfl⟩

example : (violation 5 (externalState false) []).isNone := by decide +kernel

example (trace : List Site) : ¬Vetting.Failure (memory foreignStep) trace := by
  rintro ⟨q,_,_,a,_,_,_,⟨e,⟨n,hit⟩,_,eq,_⟩,known,_,_⟩
  change Heap × Bool at q
  change (perform foreignStep q.1
    (if q.2 = true then .stop (.returned []) else .opaque (file,52,53) none true)) = .inr e at hit
  split at hit
  · contradiction
  · cases hit
    cases eq
    contradiction

-- A memory fault or mandatory static error can never be
-- replaced by an out-of-fuel result in the independent plan.
example (w : ThorShipReads.World) (es : List Effect) :
    Flow.resolve w es (plan invalidScript) = some (.invalid mistake []) := by
  simp [plan,invalid,Flow.resolve]

example (w : ThorShipReads.World) (es : List Effect) :
    ¬Flow.Infinite w (plan unsafeScript) := by
  rw [← onlyDivergence (es := es)]
  simp [plan,valid.2,Flow.resolve]

end Production.Standard.Blocks.Tests
