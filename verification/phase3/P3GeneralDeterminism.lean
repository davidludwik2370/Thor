import P3GeneralStatements
import P3FlowChecks

/- A finite witness must exclude alternatives on the path it actually
   uses. Requiring deterministic instructions even in unreachable states
   would rule out every language with a choice constructor. -/
namespace Production.Standard.General.Control
open PartC Flow Vetting
set_option autoImplicit false
variable {α : Type}

def single (s : State α) :=
  match s.current with
  | .choose _ => false
  | _ => true

variable {p : Project α}

theorem uniqueStep {s : State α} (ok : single s) (c : Nat) :
    p.machine.next s c = p.machine.next s 0 := by
  rcases s with ⟨a,rest,i⟩
  cases a with
  | action inst | located _ inst =>
    cases inst with
    | stop why => cases why <;> rfl
    | _ => rfl
  | choose => contradiction
  | _ => rfl

-- Exhaustion or a genuine choice leaves the proof open. The semantics
-- of a choice, a loop and a recursive call do not use this counter.
def linear (p : Project α) : Nat → Config p.machine → Bool
  | 0,_ => false
  | n+1,q =>
    single q.2 && (match first q with
      | .inl _ => true
      | .inr e => linear p n e.after)

theorem external (bs : ThorInput.Bytes) (p : Project α) (n) (q : Config p.machine) :
    linear p n (outside bs q) = linear p n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [linear,linear,changeStep]
    cases first q with
    | inl => rfl
    | inr e => exact congrArg (single q.2 && ·) (ih e.after)

theorem deterministicPath {starts : Config p.machine → Prop}
    (nonempty : ∃ q, starts q)
    (checks : ∀ q, starts q → ∃ n ans, linear p n q ∧ Flow.finish n q = some ans) :
    Safe (fromStarts p.machine starts) := by
  apply byInvariant (inv := fun q => ∃ n ans, linear p n q ∧ Flow.finish n q = some ans)
  refine ⟨nonempty,checks,?_⟩
  rintro q ⟨n,ans,serial,hit⟩ site access after ⟨e,⟨c,tried⟩,rfl,rfl,rfl⟩
  change Config p.machine at q
  cases n with
  | zero => contradiction
  | succ n =>
    rw [linear,Bool.and_eq_true] at serial
    rw [uniqueStep (p := p) serial.1 c] at tried
    change first q = .inr e at tried
    rw [Flow.finish,tried] at hit
    rw [tried] at serial
    simp only at hit
    split at hit
    · rename_i ok
      obtain ⟨a,rest,_⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨passesIff.mp ok,n,a,serial.2,rest⟩
    · contradiction

-- A proof can reuse the same control for all initial byte streams if
-- entry itself is independent of them. That is a premise, not a default.
theorem closed {q : Config p.machine} {n ans}
    (start : ∀ args bs, enter p.machine (initial args bs) = some (outside bs q))
    (det : linear p n q) (ran : Flow.finish n q = some ans) :
    Safe (memory p.machine) := by
  apply deterministicPath (starts := Entry p.machine)
  · exact ⟨_,[],[],emptyInput,start [] []⟩
  · rintro _ ⟨args,bs,_,entry⟩
    rw [start] at entry
    cases entry
    exact ⟨n,adjust bs ans,(external bs p n q).trans det,by rw [changeInput,ran]; rfl⟩

end Production.Standard.General.Control
