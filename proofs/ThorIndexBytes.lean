import ThorIndex

/- Closed source derivations exercise the existing general reader. These are concrete
   examples, not a new admission route for --whole. The call arguments,
   heap, traces and continuations are universally quantified. -/
namespace ThorIndexBytes
open ThorInput ThorIndexPlan ThorIndex ThorEvaluation ThorSemantics

inductive Example where
  | last | left | right
  deriving DecidableEq

def signature : Example → String
  | .last => "last :: proc(xs: []int) -> int {"
  | _ => "pick :: proc(xs, ys: []int, i: int) -> int {"

def actual : Example → String
  | .right => "ys"
  | _ => "xs"

def raw (e : Example) : Bytes :=
  word ("package main\n" ++ signature e ++ " return " ++ actual e ++
        (if e == .last then "[-1]" else "[i]") ++ " }\nmain :: proc() {}\n")

def returned (bs : Bytes) : Option Term := do
  let p ← (← derive false bs).head?
  let .result t := (← p.events.getLast?).op | none
  return t

def term : Example → Term
  | .last => .subscript 0 (.neg (.literal [49]))
  | .left => .subscript 0 (.localRef 2)
  | .right => .subscript 1 (.localRef 2)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
theorem resolved (e : Example) : returned (raw e) = some (term e) := by
  cases e <;> decide +kernel

theorem same_type : returned (raw .left) ≠ returned (raw .right) := by
  rw [resolved, resolved]; decide

-- Argument text is deliberately kept separate from type-only syntax.
-- The relative project path and private salt vary between workspaces.
def args (e : Example) (pre path : String) : Arguments :=
  let constant := e == .last
  ⟨pre ++ (if constant then "access_53_" else "access_65_"), pre ++ "sequence", "len",
    "{\"" ++ path ++ (if constant then "\",2,44,\"last\"}" else "\",2,56,\"pick\"}"),
    true, "(" ++ pre ++ "capture_0)", if constant then "-1" else "(" ++ pre ++ "capture_1)"⟩

def surround (e : Example) (pre body : String) :=
  let ht := pre ++ (if e == .last then "access_53_59" else "access_65_70")
  let formal := if e == .last then "" else pre ++ "capture_1: $" ++ pre ++ "Capture_1, "
  let supplied := if e == .last then "" else "i, "
  "package main\n" ++ signature e ++ "\n" ++ ht ++ " :: proc \"odin\"(" ++
    pre ++ "capture_0: $" ++ pre ++ "Capture_0, " ++ formal ++ "$" ++ pre ++
    "Result: typeid) -> " ++ pre ++ "Result {\n" ++ body ++ "\n}\n return " ++
    ht ++ "(" ++ actual e ++ ", " ++ supplied ++ "type_of(" ++ pre ++ "sequence.element(" ++
    actual e ++ "))) }\nmain :: proc() {}\n\nimport " ++ pre ++ "sequence \"__thor_runtime:sequence\"\n"

def output (e : Example) (salt path : String) : Bytes :=
  let pre := "__thor_" ++ salt ++ "_"
  word (surround e pre (append (args e pre path) (ThorIndexPlan.schedule.flatMap emit) ""))

theorem printed (e : Example) (salt path : String) :
    output e salt path = word (surround e ("__thor_" ++ salt ++ "_")
      (odin (args e ("__thor_" ++ salt ++ "_") path))) := by
  simp only [output, ThorIndexPlan.text]

-- Kernel-reduce both byte derivations on a representative project root.
-- In integration tests this judgment is repeated against the actual paths,
-- salts and emitted files of ordinary compiler invocations.
def imageAt (e : Example) (salt path : String) :=
  (derive false (raw e)).bind (image (raw e) (word path) (word salt))

theorem constructed (e : Example) :
    imageAt e "abcdef012345" "app.thor" = some (output e "abcdef012345" "app.thor") := by
  cases e <;> decide +kernel

-- The execution of the emitted helper uses a saved formal, a second
-- capture only for dynamic indices, and no transition for type_of.
def executeHelper (e : Example) : Work Int :=
  let slot := if actual e == "xs" then 0 else 1
  let index : Work Int := if e == .last then lift (done (-1)) else lift (fetch 2)
  let b := lift (ThorHeap.view slot)
  target (.helper ⟨b⟩ b (.scalar index) ThorIndexPlan.schedule)

theorem agreement (e : Example) (f : Calls) :
    executeHelper e = lift (evaluate .checked f (term e)) := by
  have eq := embedding f (term e)
  rw [← eq, ← compose]
  cases e <;> rfl

-- This is for the restricted typed emitter. The independent file reader
-- provides a byte equality, not an Odin implementation correctness axiom.
theorem pilot (e : Example) (f : Calls) (k : Int → Work α) :
    returned (raw e) = some (term e) ∧
    imageAt e "abcdef012345" "app.thor" = some (output e "abcdef012345" "app.thor") ∧
    after (executeHelper e) k = after (lift (evaluate .checked f (term e))) k :=
  ⟨resolved e, constructed e, by rw [agreement e f]⟩

end ThorIndexBytes

-- The generator itself is importable before the two artifacts exist.
namespace ThorIndexPlan
def production := include_str "../rust/src/index_plan.rs"
def handwritten := include_str "../rust/src/index_read.rs"

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem shipped :
    production = rust ∧ handwritten = printKernel kernel := by decide +kernel

-- Witnesses of the restricted spelling relation are concrete syntax trees.
-- This theorem does not make an assertion about the Rust compiler or the
-- unmodeled callers of the kernel.
theorem implementation (r : Interface σ ε) (s : σ) :
    ∃ k ps, handwritten = printKernel k ∧ production = printBody ps ∧ run r k ps s = spec r s :=
  ⟨kernel, schedule.flatMap emit, shipped.2, shipped.1, refinement r s⟩

end ThorIndexPlan
