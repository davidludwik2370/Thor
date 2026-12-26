import P3GeneralChoice

/- The producer may be a call, lookup, assertion or any other optional
   expression. A resolved Boolean status succeeds on true and a resolved
   nilable error succeeds on nil. Its evaluation belongs to the producer.
   Mapping a missing result to a zero would erase an ownership distinction. -/
namespace Production.Standard.General.Optional
open PartC Control
set_option autoImplicit false
variable {α β : Type} {p : Project α}

inductive Status (α : Type) where
  | boolean (read : α → Bool)
  | error (nilValue : α → Bool)

def success (s : Status α) (v : α) :=
  match s with
  | .boolean read => read v
  | .error nilValue => nilValue v

-- The mask has one position per successful result. It has already
-- been sliced at the producer's offset within a parallel assignment.
def matchesMask [DecidableEq β] (types : List β) (discard : List Bool)
    (defaults : List (Option β)) : Bool :=
  types.length == discard.length &&
    decide (defaults = (types.zip discard).map fun (t,b) => if b then none else some t)

theorem width [DecidableEq β] {types : List β} {discard defaults}
    (ok : matchesMask types discard defaults) :
    discard.length = types.length ∧ defaults.length = types.length := by
  simp only [matchesMask,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  simp [ok.1,ok.2]

def run (s : Status α) (producer : Term α) (yes : List α → Term α)
    (no : List α → α → Term α) : Term α :=
  .bind producer fun pack => match pack.getLast? with
    | none => Choice.bad
    | some flag => if success s flag then yes pack.dropLast else no pack.dropLast flag

theorem accepts {s : Status α} {producer h n xs vs flag k j yes ys r t l}
    (first : Runs p producer h n xs (.normal (vs ++ [flag])) k j)
    (ok : success s flag) (next : Runs p (yes vs) k j ys r t l) (no) :
    Runs p (run s producer yes no) h n (xs ++ ys) r t l := by
  apply bind first
  simpa [ok] using next

theorem rejects {s : Status α} {producer h n xs vs flag k j ys r t l} {no : List α → α → Term α}
    (first : Runs p producer h n xs (.normal (vs ++ [flag])) k j)
    (fail : success s flag = false) (next : Runs p (no vs flag) k j ys r t l) (yes) :
    Runs p (run s producer yes no) h n (xs ++ ys) r t l := by
  apply bind first
  simpa [fail] using next

-- A discarded default supplies no value. A discarded success still
-- produces an actual value, passed to the ordinary discard rule, which
-- may have to release an owned temporary. Clearing the failed payload
-- also uses ordinary per-result disposition, before the first default.
def defaults (blank : α) (xs : List (Option (Term α))) :=
  Control.ordered (xs.map fun e => e.getD (values [blank]))

def fallback (s : Status α) (producer : Term α) (blank : α)
    (xs : List (Option (Term α))) (clear : List α → Term α) :=
  run s producer values fun vs _ => sequence (clear vs) (defaults blank xs)

def panicMessage (spelling procName status : String) :=
  "unexpected failure\n  expression: " ++ spelling ++
    "\n  procedure: " ++ procName ++ "\n  error: " ++ status

def panicOnError (s : Status α) (producer : Term α) (site : Site)
    (spelling procName : String) (render : α → String) :=
  run s producer values fun _ e => trap site (panicMessage spelling procName (render e))

-- For propagation the surrounding signature determines the prefix
-- slots. Read them at the failure point. Store the outgoing status in
-- its named slot, when present, before user defers execute.
def propagate (s : Status α) (producer : Term α) (site : Site)
    (slots : List (Term α)) (clear : List α → Term α) (publish : α → Term α) :=
  run s producer values fun dead e =>
    sequence (clear dead) (saveResults site (fun _ => publish e) (slots ++ [values [e]]))

theorem lazy {s : Status α} {producer h n xs vs flag k j}
    (first : Runs p producer h n xs (.normal (vs ++ [flag])) k j)
    (ok : success s flag) (blank xs' clear) :
    Runs p (fallback s producer blank xs' clear) h n xs (.normal vs) k j := by
  unfold fallback
  rw [← List.append_nil xs]
  exact accepts first ok (finish _ _ _) _

theorem failPanic {s : Status α} {producer h n xs vs flag k j}
    (first : Runs p producer h n xs (.normal (vs ++ [flag])) k j)
    (fail : success s flag = false) (site spelling procName render) :
    ∀ fs, Steps (Flow.motion p.machine)
      (config p h (panicOnError s producer site spelling procName render) fs n) xs
      (config p k (trap site (panicMessage spelling procName (render flag))) fs j) := by
  intro fs
  let next : List α → Term α := fun pack => match pack.getLast? with
    | none => Choice.bad
    | some e => if success s e then values pack.dropLast else
        trap site (panicMessage spelling procName (render e))
  have pop : Steps (Flow.motion p.machine)
      (config p k (.finish (.normal (vs ++ [flag]))) (.thenDo next::fs) j) []
      (config p k (next (vs ++ [flag])) fs j) :=
    .cons (out := none) (silent _ rfl) (.nil _)
  have tail := stepsTrans (first _) pop
  rw [List.append_nil] at tail
  have eq : next (vs ++ [flag]) = trap site (panicMessage spelling procName (render flag)) := by
    simp [next,fail]
  rw [eq] at tail
  exact .cons (out := none) (silent _ rfl) tail

end Production.Standard.General.Optional
