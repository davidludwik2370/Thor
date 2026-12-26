import P3ChoiceCode
import P3HostBridge

/- Compile the independent runtime relation to structured evaluation.
   A private frame contains the (reversed) finite sequence of past
   choices. Replaying that sequence from entry recovers the whole
   current configuration without assuming an encoding of closures.
   The private frame is never used as application storage. -/
namespace Production.Standard.Flow.Realize
open PartC
set_option autoImplicit false

variable (m : Machine)

abbrev State := Option (Config m)

def freeStep (m : Machine) : Tick Unit → Tick (State m)
  | .advance ev _ => .advance ev none
  | .halt why final => .halt why final

noncomputable def tick (n : Nat) : State m → Tick (State m) := by
  classical
  exact fun
    | none => freeStep m (Choices.decode n)
    | some q =>
      match perform m q.1 (m.next q.2 n) with
      | .inl stop => .halt stop q.1.shared
      | .inr e => if Allowed q e then .advance e.out (some e.after) else .advance none none

-- An undefined operation admits every suffix, but cannot alter
-- earlier outputs or turn a defined operation into a silent exit.
theorem afterFault (step : Tick Unit) :
    tick m (Choices.order step) none = freeStep m step := by
  simp [tick,Choices.complete]

theorem lost (q : Config m) : (∃ n, tick m n (some q) = .advance none none) ↔ Fault m q := by
  constructor
  · rintro ⟨n,atTick⟩
    simp only [tick] at atTick
    split at atTick
    · contradiction
    · rename_i e hit
      split at atTick
      · have clash : some e.after = none := (Tick.advance.inj atTick).2
        contradiction
      · exact ⟨e,⟨n,hit⟩,by assumption⟩
  · rintro ⟨e,⟨n,ran⟩,bad⟩
    exact ⟨n,by simp [tick,ran,bad]⟩

theorem advances (q r : Config m) (ev : Option Effect) :
    (∃ n, tick m n (some q) = .advance ev (some r)) ↔ motion m q (.advance ev r) := by
  constructor
  · rintro ⟨n,hit⟩
    simp only [tick] at hit
    split at hit
    · contradiction
    · rename_i e ran
      split at hit
      · rename_i ok
        cases hit
        exact ⟨e,⟨n,ran⟩,ok,rfl,rfl⟩
      · cases hit
  · rintro ⟨e,⟨n,ran⟩,ok,rfl,rfl⟩
    exact ⟨n,by simp [tick,ran,ok]⟩

theorem stops (q : Config m) (why : Stop) (shared : Shared) :
    (∃ n, tick m n (some q) = .halt why shared) ↔ motion m q (.halt why shared) := by
  constructor
  · rintro ⟨n,hit⟩
    simp only [tick] at hit
    split at hit
    · rename_i s ran
      cases hit
      exact ⟨rfl,n,ran⟩
    · split at hit <;> contradiction
  · rintro ⟨rfl,n,ran⟩
    exact ⟨n,by simp [tick,ran]⟩

variable (q : Config m)

noncomputable def replay : List Nat → State m
  | [] => some q
  | n::more =>
    match tick m n (replay more) with
    | .advance _ after => after
    | .halt .. => none -- unreachable, a halt never schedules another step

def hidden (ns : List Nat) : Heap := ⟨⟨[],[],[],[],[],ns⟩,0⟩

noncomputable def action (n : Nat) (h : Heap) : Eval.Primitive :=
  let past := h.shared.external
  match tick m n (replay m q past) with
  | .halt why shared => .stop why ⟨shared,0⟩
  | .advance ev _ => .resume [] (hidden (n::past)) ev

noncomputable def draw :=
  Eval.Code.choose (.step (action m q 0)) fun n => .step (action m q (n+1))

-- The label is private to this one loop. Its body contains no jump.
def label : Site := ("",0,0)
noncomputable def loop := Eval.Code.loop label (draw m q) Eval.nop
noncomputable def entry := EntryPoint.mk (hidden []) (loop m q)

noncomputable def runtime (r : Runtime) : Host.Runtime where
  abi := r.abi
  procedures := fun _ => none
  enter i := (enter r.machine i).map (entry r.machine)
  requiredChoices i o := r.required i o ∧ ∃ start, enter r.machine i = some start ∧
    Observed (motion r.machine) start o

theorem permits (r : Runtime) (es : List Effect) (i : Context) :
    (Flow.runtime r es).permits i ↔ ((runtime r).program es).accepts i := by
  change (enter r.machine i).isSome ↔ ∃ e, (enter r.machine i).map (entry r.machine) = some e
  cases enter r.machine i <;> simp

-- The outstanding simulation is a proposition. It cannot choose
-- the evaluator, allowed fault boundary, observable state, or ABI.
def Exact (r : Runtime) :=
  ∀ i start, enter r.machine i = some start → ∀ o,
    Allows r.machine start o ↔
    Observed (Eval.motion (runtime r).procedures)
      ⟨hidden [],loop r.machine start,[]⟩ o

theorem matchesRuntime {r : Runtime} (checked : Exact r) (es : List Effect) :
    describes (Flow.runtime r es) ((runtime r).program es) := by
  refine ⟨rfl,permits r es,?_,fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  intro i _ o
  constructor
  · rintro ⟨start,hit,seen⟩
    exact ⟨entry _ start,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,(checked i start hit o).mp seen⟩
  · rintro ⟨e,used,seen⟩
    change (enter r.machine i).map (entry r.machine) = some e at used
    obtain ⟨start,hit,rfl⟩ := Option.map_eq_some_iff.mp used
    exact ⟨start,hit,(checked i start hit o).mpr seen⟩

end Production.Standard.Flow.Realize
