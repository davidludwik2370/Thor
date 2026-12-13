import Std

/- Evaluation order model. The observable result is an ordered sequence of
   effects and the value captured at return. Conditions are arbitrary inputs.
   An effect label can also represent a deferred cleanup. -/
namespace ThorLower

abbrev Inputs := Nat → Bool
abbrev Trace := List Nat × Option Nat

inductive Cond where
  | atom (site : Nat)
  | both (a b : Cond)
  | either (a b : Cond)

inductive Plan where
  | mark (site : Nat)
  | ret (value : Nat)
  | seq (a b : Plan)
  | choose (c : Cond) (a b : Plan)
  | onExit (site : Nat) (body : Plan)

def test (env : Inputs) : Cond → List Nat × Bool
  | .atom n => ([n],env n)
  | .both a b =>
      let x := test env a
      if x.2 then (x.1 ++ (test env b).1, (test env b).2) else x
  | .either a b =>
      let x := test env a
      if x.2 then x else (x.1 ++ (test env b).1, (test env b).2)

def prepend (prefixes : List Nat) (t : Trace) : Trace := (prefixes ++ t.1, t.2)

def spec (env : Inputs) : Plan → Trace
  | .mark n => ([n],none)
  | .ret v => ([],some v)
  | .seq a b =>
      let x := spec env a
      match x.2 with
      | none => prepend x.1 (spec env b)
      | some _ => x
  | .choose c a b =>
      let g := test env c
      prepend g.1 (if g.2 then spec env a else spec env b)
  | .onExit n b =>
      let x := spec env b
      (x.1 ++ [n], x.2)

-- Target has no short-circuit operators, lexical scopes or early exits.
inductive Target where
  | stop (value : Option Nat)
  | emit (site : Nat) (next : Target)
  | branch (site : Nat) (yes no : Target)

def run (env : Inputs) : Target → Trace
  | .stop v => ([],v)
  | .emit n b => prepend [n] (run env b)
  | .branch n a b => prepend [n] (if env n then run env a else run env b)

def guard : Cond → Target → Target → Target
  | .atom n, a, b => .branch n a b
  | .both x y, a, b => guard x (guard y a b) b
  | .either x y, a, b => guard x a (guard y a b)

def lower : Plan → Target → (Nat → Target) → Target
  | .mark n, k, _ => .emit n k
  | .ret v, _, exit => exit v
  | .seq a b, k, exit => lower a (lower b k exit) exit
  | .choose c a b, k, exit => guard c (lower a k exit) (lower b k exit)
  | .onExit n b, k, exit => lower b (.emit n k) (fun v => .emit n (exit v))

theorem short_circuit (env : Inputs) (c : Cond) (a b : Target) :
    run env (guard c a b) = prepend (test env c).1
      (if (test env c).2 then run env a else run env b) := by
  induction c generalizing a b with
  | atom => rfl
  | both x y ix iy | either x y ix iy =>
    cases g : (test env x).2 <;> simp [guard, ix, iy, test, g, prepend, List.append_assoc]

def after (env : Inputs) (x : Trace) (k : Target) (exit : Nat → Target) :=
  prepend x.1 (match x.2 with | none => run env k | some v => run env (exit v))

theorem continuations (env : Inputs) (p : Plan) (k : Target) (exit : Nat → Target) :
    run env (lower p k exit) = after env (spec env p) k exit := by
  induction p generalizing k exit with
  | mark | ret => rfl
  | seq a b ia ib =>
    cases h : (spec env a).2 <;> simp [lower, ia, after, spec, h, ib, prepend, List.append_assoc]
  | choose c a b ia ib =>
    cases h : (test env c).2 <;> simp [lower, short_circuit, spec, h, ia, ib, after, prepend,
      List.append_assoc]
  | onExit n b ih =>
    cases h : (spec env b).2 <;> simp [lower, ih, after, spec, h, run, prepend, List.append_assoc]

def compile (p : Plan) := lower p (.stop none) (fun v => .stop (some v))

theorem preserves (env : Inputs) (p : Plan) : run env (compile p) = spec env p := by
  cases h : (spec env p).2 <;> simp [compile, continuations, after, h, run, prepend] <;>
    exact Prod.ext rfl h.symm

-- Matching Thor fixture in test_translation_validation.py. Sites 1–3 are
-- short-circuit operands, 4 is a comparison switch and 5 is or_else.
def examplePlan (g : Cond) : Plan :=
  .onExit 9 (.seq
    (.choose g (.onExit 8 (.choose (.atom 4) (.seq (.mark 6) (.ret 6)) (.mark 10))) (.mark 11))
    (.onExit 12 (.choose (.atom 5) (.ret 5) (.seq (.mark 7) (.ret 7)))))

end ThorLower
