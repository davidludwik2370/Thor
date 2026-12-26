import ThorIndexPlan
import ThorEvaluation

/- Typed contexts for a signed element read. A slice is a by-value view,
   not a pointer to the variable holding it. The heap, calls and abrupt
   exits are the existing machines. Infinite operands expose every finite
   observation prefix and bypass the rest of the plan. -/
namespace ThorIndex
open ThorSemantics ThorEvaluation ThorIndexPlan
open ThorTranslation (widen nativeLocation)
open ThorInput (Bytes Term)

inductive Outcome (α : Type) where
  | value (x : α) (post : World)
  | abrupt (reason : Stop) (post : World)
  | diverges (prefixes : Nat → World)

abbrev Work (α : Type) := World → Outcome α

def after (a : Work α) (k : α → Work β) : Work β := fun s =>
  match a s with
  | .value x t => k x t
  | .abrupt e t => .abrupt e t
  | .diverges h => .diverges h

def lift (a : Action α) : Work α := fun s =>
  match a s with
  | (.ok x,t) => .value x t
  | (.error e,t) => .abrupt e t

theorem sequence (a : Action α) (k : α → Action β) :
    after (lift a) (fun x => lift (k x)) = lift (ThorSemantics.bind a k) := by
  funext s
  unfold after lift ThorSemantics.bind
  rcases a s with ⟨r,t⟩
  cases r <;> rfl

-- In the supported host configuration, helpers check inclusive bounds in
-- i128. Only after success is a machine-sized native access permitted.
theorem width (n : Nat) (x : Int) (hn : n < 2^63) (hl : -(2^63) ≤ x) (hh : x < 2^63) :
    (-(2^127) ≤ widen n x ∧ widen n x < 2^127) ∧
    (ThorTranslation.outside n (widen n x) = false →
      (widen n x).toNat % 2^63 = (widen n x).toNat ∧
      ((widen n x).toNat : Int) = widen n x) := by
  refine ⟨ThorTranslation.widened_fits n x (by omega) (by omega) (by omega), ?_⟩
  intro ok
  simp [ThorTranslation.outside] at ok
  exact ThorTranslation.narrow_checked n 63 x hn (by omega)

def sourceRead (v : View) (i : Int) : Action Int :=
  ThorSemantics.bind (locate v i false) (loadCell v)

def targetRead (v : View) (i : Int) : Action Int :=
  ThorSemantics.bind (nativeLocation v (widen v.size i) false) (loadCell v)

theorem element (v : View) (i : Int) : targetRead v i = sourceRead v i := by
  rw [targetRead, ThorTranslation.location]; rfl

-- A valid argument includes empty slices and nonzero offsets. The caller
-- supplies a live view through the read. The value is fetched *after* the
-- index effects, so writes to the underlying array remain observable.
def Valid (v : View) (s : World) :=
  s.heap.alive v.header.root = true ∧ v.size < 2^63 ∧
  v.base + v.size ≤ (contents s v.header).length

theorem last (v : View) (s : World) (ok : Valid v s) :
    targetRead v (-1) s =
      if v.size = 0 then (.error .trap,s)
      else (.ok ((contents s v.header)[v.base + (v.size-1)]?.getD 0),s) := by
  obtain ⟨live,_,fit⟩ := ok
  rw [element]
  simp only [sourceRead, ThorSemantics.bind, locate, offset, live, loadCell]
  by_cases e : v.size = 0
  · simp [e]
  · have h : 0 ≤ (v.size:Int) + -1 ∧ (v.size:Int) + -1 < v.size := by omega
    have j : ((v.size:Int) + -1).toNat = v.size - 1 := by omega
    have k : v.base + (v.size - 1) < (contents s v.header).length := by omega
    simp [e, h, j, k]

-- The witness can contain the entire effectful source expression. It
-- belongs to the type grammar and has no evaluation transition.
structure Witness where
  syntaxOfBase : Work View

inductive Source where
  | leaf (value : Work Int)
  | index (base : Work View) (i : Source)

inductive Target where
  | scalar (value : Work Int)
  | helper (witness : Witness) (base : Work View) (i : Target) (steps : List Step)

def translate : Source → Target
  | .leaf a => .scalar a
  | .index a i => .helper ⟨a⟩ a (translate i) ThorIndexPlan.schedule

def source : Source → Work Int
  | .leaf a => a
  | .index a i => after a fun v => after (source i) fun n => lift (sourceRead v n)

-- Private registers are per invocation. Reordering steps or omitting a
-- required step changes the operational semantics even on well-typed leaves.
def machine (a : Work View) (i : Work Int) :
    List Step → Option View → Option Int → Work Int
  | .saveBase::rest, _, n => after a fun v => machine a i rest (some v) n
  | .saveIndex::rest, v, _ => after i fun n => machine a i rest v (some n)
  | [.load], some v, some n => lift (targetRead v n)
  | _, _, _ => fun s => .abrupt .rejected s

def target : Target → Work Int
  | .scalar a => a
  | .helper _ a i steps => machine a (target i) steps none none

theorem witness_erased (a : Work View) (i : Target) (w z : Witness) (p : List Step) :
    target (.helper w a i p) = target (.helper z a i p) := by rfl

theorem compose (x : Source) : target (translate x) = source x := by
  induction x with
  | leaf => rfl
  | index a i ih => simp only [translate, target, ThorIndexPlan.schedule, machine, ih, element, source]

theorem context (x : Source) (k : Int → Work α) :
    after (target (translate x)) k = after (source x) k := by rw [compose]

-- Tie the independent source reader's result terms to the plan. Split at
-- every read, including reads nested inside the subscript. Scalar/call
-- subtrees continue to use the earlier expression proof.
def embed (f : Calls) : Term → Source
  | .subscript x i => .index (lift (ThorHeap.view x)) (embed f i)
  | t => .leaf (lift (evaluate .checked f t))

theorem embedding (f : Calls) (t : Term) :
    source (embed f t) = lift (evaluate .checked f t) := by
  induction t with
  | subscript x i ih =>
    simp only [embed, source, ih, sequence, evaluate, guardBounds, sourceRead]
  | _ => rfl

theorem compiled (f : Calls) (t : Term) :
    target (translate (embed f t)) = lift (execute .checked f (lower t)) := by
  rw [compose, embedding, expression]

theorem from_source {raw ps p e t}
    (read : ThorInput.derive false raw = some ps) (proc : p ∈ ps)
    (site : e ∈ p.events) (term : t ∈ ThorInput.operands e.op) (f : Calls) :
    ThorInput.Integer e.locals e.calls t ∧
    target (translate (embed f t)) = lift (evaluate .checked f t) :=
  ⟨ThorInput.operands_typed read proc site t term, by rw [compose,embedding]⟩

-- The observation domain includes the partial trace of a failed child.
theorem abort_index (s t : World) (v : View) (a : Work View) (i : Work Int)
    (e : Stop) (h : a s = .value v t) (u : World) (k : i t = .abrupt e u) :
    target (translate (.index a (.leaf i))) s = .abrupt e u := by
  simp [compose, source, after, h, k]

theorem divergent (s : World) (a : Work View) (i : Source)
    (trace : Nat → World) (h : a s = .diverges trace) :
    target (translate (.index a i)) s = .diverges trace := by
  simp [compose, source, after, h]

end ThorIndex
