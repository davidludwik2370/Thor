import ThorRenderPlan

/- Small-step interpretation of the generated probes. Declining is different
   from returning an empty replacement, a diagnostic or a failed derivation.
   A declining probe can still change the state seen by later probes. -/
namespace ThorRenderSteps
open ThorRenderPlan
variable {S A E : Type}

abbrev Result (S A E : Type) := S × Except E A
abbrev Next (S A E : Type) := S → Result S A E
abbrev Handler (S A E : Type) := String → S → S × Option (Except E A)

def visit (f : Handler S A E) (name : String) (next : Next S A E) : Next S A E :=
  fun s => match f name s with
    | (t, none) => next t
    | (t, some answer) => (t, answer)

def sequence (f : Handler S A E) (names : List String) (tail : Next S A E) :=
  names.foldr (visit f) tail

def instruction (k op : String) (thor blocked : Bool) (f : Handler S A E) :
    Probe → Next S A E → Next S A E
  | .run name, next => visit f name next
  | .guard g body, next =>
    if g.test k op thor blocked then instruction k op thor blocked f body next else next

def machine (rows : List Row) (k op : String) (thor blocked : Bool)
    (f : Handler S A E) (tail : Next S A E) :=
  (rows.map compile).foldr (instruction k op thor blocked f) tail

theorem probe (k op thor blocked) (f : Handler S A E) (p : Probe) (tail : Next S A E) :
    instruction k op thor blocked f p tail =
      match p.select k op thor blocked with
      | none => tail
      | some name => visit f name tail := by
  induction p with
  | run => rfl
  | guard g body ih =>
    cases h : g.test k op thor blocked <;> simp [instruction,Probe.select,h,ih]

theorem compiled (rows : List Row) (k op thor blocked) (f : Handler S A E) (tail : Next S A E) :
    machine rows k op thor blocked f tail =
      sequence f (candidates rows k op thor blocked) tail := by
  rw [← ordered]
  unfold sequence machine
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.foldr_cons,probe,ih,List.filterMap_cons]
    cases (compile r).select k op thor blocked <;> rfl

-- Every skipped rule must actually decline, in sequence, from the prior state.
inductive Declined (f : Handler S A E) : List String → S → S → Prop where
  | nil (s) : Declined f [] s s
  | step {n s t ns u} : f n s = (t,none) → Declined f ns t u → Declined f (n::ns) s u

theorem prefixState {f : Handler S A E} {ns s t} (miss : Declined f ns s t) (rest tail) :
    sequence f (ns ++ rest) tail s = sequence f rest tail t := by
  induction miss with
  | nil => rfl
  | step h _ ih => simpa [sequence,visit,h] using ih

theorem stop {f : Handler S A E} {ns s t u n answer}
    (miss : Declined f ns s t) (hit : f n t = (u,some answer)) (rest tail) :
    sequence f (ns ++ n :: rest) tail s = (u,answer) := by
  rw [prefixState miss]
  simp [sequence,visit,hit]

theorem fallback {f : Handler S A E} {ns s t} (miss : Declined f ns s t) (tail) :
    sequence f ns tail s = tail t := by simpa [sequence] using prefixState miss [] tail

-- Keep the classifier behind the early continuation. The final continuation
-- includes child-context computation and ordinary source splicing.
def dispatch (native : Bool) (k op : String) (thor : Bool) (protect : S → Bool)
    (f : Handler S A E) (tail : Next S A E) : Next S A E :=
  let phase := fun rows blocked =>
    if native then machine rows k op thor blocked f
    else sequence f (candidates rows k op thor blocked)
  phase early false (fun t => phase typed (protect t) tail t)

theorem selected (k op thor protect) (f : Handler S A E) (tail) :
    dispatch true k op thor protect f tail = dispatch false k op thor protect f tail := by
  simp only [dispatch, compiled, ↓reduceIte, Bool.false_eq_true]

-- Handlers and the ordinary fallback may render any number of other sites,
-- including re-entering the same site with a changed busy set. Exhaustion is
-- an explicit result, never a request to try the next transformation.
abbrev Render (I S A E : Type) := I → Next S A E

def nested {I : Type} (native : Bool) (tags : I → String × String × Bool)
    (protect : I → S → Bool) (body : Render I S A E → I → Handler S A E)
    (finish : Render I S A E → Render I S A E) (limit : Render I S A E) :
    Nat → Render I S A E
  | 0 => limit
  | n+1 => fun i =>
    let child := nested native tags protect body finish limit n
    let v := tags i
    dispatch native v.1 v.2.1 v.2.2 (protect i) (body child i) (finish child i)

theorem composition {I : Type} (tags : I → String × String × Bool) (protect body finish)
    (limit : Render I S A E) (n) :
    nested true tags protect body finish limit n =
    nested false tags protect body finish limit n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nested,ih,selected]

end ThorRenderSteps
