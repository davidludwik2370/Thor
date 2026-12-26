import RustStaticLink

/- Finite, effect-free calls in the independent static fragment.
   A procedure can return a value or end the process. A process exit
   never returns a value to an enclosing call, even in statement position.
   No judgment here about a recursive cycle, stack limits or a foreign call. -/
namespace Independent.RustCalls
open RustStatic (Binding Typed Program Value End Ty)
set_option autoImplicit false

inductive Data where
  | unit
  | truth (b : Bool)
  | number (n : Nat)
  deriving DecidableEq, Repr

def Data.ty : Data → Ty
  | .unit => .unit
  | .truth _ => .boolean
  | .number _ => .int32

inductive Answer where
  | returned (v : Data)
  | exited (status : Nat)
  deriving DecidableEq, Repr

def literal : Value → Option Data
  | .unit => some .unit
  | .truth b => some (.truth b)
  | .number n => if n < 2147483648 then some (.number n) else none
  | .call _ => none

def finish (t : Ty) (action : End) : Answer → Option Answer
  | .exited status => some (.exited status)
  | .returned v => match action with
    | .value => if v.ty = t then some (.returned v) else none
    | .discard => if t = .unit then some (.returned .unit) else none
    | .exit => match v with
      | .number n => some (.exited n)
      | _ => none

def find (p : Program) (name : Binding) : Option Typed := do
  let [f] := p.filter (·.site == name) | none
  return f

inductive Returns (p : Program) : Binding → Answer → Prop where
  | result {site f v result}
      (picked : find p site = some f) (atom : literal f.term = some v)
      (done : finish f.result f.finish (.returned v) = some result) : Returns p site result
  | call {site f name v result}
      (picked : find p site = some f) (callee : f.term = .call name)
      (nested : Returns p name v)
      (done : finish f.result f.finish v = some result) : Returns p site result

-- The depth is a certificate hint. No depth is a premise of the
-- language rule and exhausting it is never a negative judgment.
def replay (p : Program) : Nat → Binding → Option Answer
  | 0, _ => none
  | n+1, site => do
    let f ← find p site
    let v ← match f.term with
      | .call callee => replay p n callee
      | term => Answer.returned <$> literal term
    finish f.result f.finish v

variable {p : Program} {site : Binding} {result : Answer}

theorem sound {n : Nat} (ok : replay p n site = some result) : Returns p site result := by
  induction n generalizing site result with
  | zero => cases ok
  | succ n ih =>
    simp only [replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨f,picked,rest⟩ := ok
    cases term : f.term with
    | call name =>
      rw [term] at rest
      obtain ⟨v,eval,done⟩ := Option.bind_eq_some_iff.mp rest
      exact .call picked term (ih eval) done
    | _ =>
      rw [term] at rest
      obtain ⟨v,eval,done⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp eval
      exact .result picked (by rw [term]; exact h) done

theorem complete (derivation : Returns p site result) :
    ∃ n, ∀ extra, replay p (n+extra) site = some result := by
  induction derivation with
  | @result s f v out picked atom done =>
    refine ⟨1,fun extra => ?_⟩
    rw [Nat.add_comm,replay,picked]
    cases term : f.term <;> rw [term] at atom <;>
      simp [term,literal] at atom ⊢ <;> subst_vars <;> simp_all
  | @call s f name v out picked callee _ done ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,fun extra => ?_⟩
    rw [Nat.add_right_comm,replay,picked]
    simp [callee,h,done]

theorem unique {other : Answer} (a : Returns p site result) (b : Returns p site other) :
    result = other := by
  obtain ⟨n,one⟩ := complete a
  obtain ⟨m,two⟩ := complete b
  exact Option.some.inj ((one m).symm.trans (by rw [Nat.add_comm]; exact two n))

def main : Binding := ⟨[],"main"⟩

-- In this fragment ordinary main returns unit. Only interpret explicit
-- exit codes in the common portable byte range. No truncation assumption.
def status : Answer → Option Nat
  | .returned .unit => some 0
  | .exited n => if n < 256 then some n else none
  | _ => none

def Exits (p : Program) (code : Nat) := ∃ v, Returns p main v ∧ status v = some code

-- In a resolved exit wrapper, the only possible finite status is
-- the exact integer returned by the callee or its own earlier exit.
-- Resolution of the entry binding is a separate static obligation.
theorem forwarding {callee : Binding} {n : Nat}
    (body : find p main = some ⟨main,.unit,.call callee,.exit⟩) :
    Exits p n ↔ n < 256 ∧
      (Returns p callee (.returned (.number n)) ∨ Returns p callee (.exited n)) := by
  constructor
  · rintro ⟨v,run,out⟩
    cases run with
    | result picked atom =>
      rw [body] at picked
      cases picked
      cases atom
    | @call _ f name answer _ picked target nested done =>
      rw [body] at picked
      cases picked
      cases target
      cases answer with
      | exited k =>
        cases done
        simp [status] at out
        obtain ⟨lt,rfl⟩ := out
        exact ⟨lt,.inr nested⟩
      | returned data =>
        cases data with
        | number k =>
          cases done
          simp [status] at out
          obtain ⟨lt,rfl⟩ := out
          exact ⟨lt,.inl nested⟩
        | _ => cases done
  · rintro ⟨lt,ret|stop⟩
    · exact ⟨.exited n,.call body rfl ret rfl,by simp [status,lt]⟩
    · exact ⟨.exited n,.call body rfl stop rfl,by simp [status,lt]⟩

theorem oneExit {n m : Nat} (a : Exits p n) (b : Exits p m) : n = m := by
  obtain ⟨x,run,exit⟩ := a
  obtain ⟨y,other,stop⟩ := b
  rw [unique run other] at exit
  exact Option.some.inj (exit.symm.trans stop)

theorem checked {n : Nat} : Exits p n ↔
    ∃ depth, (replay p depth main).bind status = some n := by
  constructor
  · rintro ⟨v,run,stop⟩
    obtain ⟨d,ok⟩ := complete run
    exact ⟨d+0,by rw [ok]; exact stop⟩
  · rintro ⟨d,ok⟩
    obtain ⟨v,run,stop⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨v,sound run,stop⟩

end Independent.RustCalls
