import P3Control

/- Composition across arbitrary operand counts, callbacks, saved exits
   and dynamically reached cleanups. Every premise runs in the store left
   by its actual predecessor, with the real continuation still present. -/
namespace Production.Eval
open PartC
set_option autoImplicit false

inductive Arguments (table : Table) : List Code → Heap → List Effect → Values → Heap → Prop
  | empty (h) : Arguments table [] h [] [] h
  | next {a tail h left xs k right ys t}
      (one : RunsTo table a h left (.normal xs) k)
      (remaining : Arguments table tail k right ys t) :
      Arguments table (a::tail) h (left ++ right) (xs ++ ys) t

theorem operands {table cs h trace vs t} (ok : Arguments table cs h trace vs t) :
    RunsTo table (ordered cs) h trace (.normal vs) t := by
  induction ok with
  | empty => exact valueRun _ _ _
  | @next a tail h left xs k right ys t one _ ih =>
    rw [ordered]
    apply bindRun one
    have last := valueRun table t (xs ++ ys)
    simpa only [List.append_nil] using
      (bindRun (b := fun zs => pureValues (xs ++ zs)) ih last)

-- A nonlocal exit short-circuits all remaining operands.
theorem escape {table a h xs r k} (first : RunsTo table a h xs r k)
    (abrupt : ∀ vs, r ≠ .normal vs) (b : Values → Code) :
    RunsTo table (.bind a b) h xs r k := by
  intro rest
  have pop : Steps (motion table) ⟨k,.finish r,.thenDo b::rest⟩ []
      ⟨k,.finish r,rest⟩ := by
    cases r with
    | normal => exact (abrupt _ rfl).elim
    | _ => exact .cons (out := none) ⟨0,rfl⟩ (.nil _)
  have step := stepsTrans (first _) pop
  rw [List.append_nil] at step
  exact .cons (out := none) ⟨0,rfl⟩ step

theorem early {table a h xs r k} (first : RunsTo table a h xs r k)
    (abrupt : ∀ vs, r ≠ .normal vs) (tail : List Code) :
    RunsTo table (ordered (a::tail)) h xs r k :=
  escape first abrupt _

def call (f : Callee) (site : Site) (arguments : List Code) : Code :=
  .bind (ordered arguments) fun vs => .dispatch f site vs

theorem applied {table : Table} {f site cs h prefixEffects args k body suffixEffects p result t}
    (callee : table f = some body)
    (actual : Arguments table cs h prefixEffects args k)
    (evaluation : RunsTo table (body site args) k suffixEffects (.ret p result) t) :
    RunsTo table (call f site cs) h (prefixEffects ++ suffixEffects) (.normal result) t := by
  apply bindRun (operands actual)
  intro rest
  have enter := realCall callee 0 k site args rest
  have pop : Steps (motion table) ⟨t,.finish (.ret p result),.caller site::rest⟩ []
      ⟨t,.finish (.normal result),rest⟩ := .cons (out := none) ⟨0,rfl⟩ (.nil _)
  have s := stepsTrans (evaluation _) pop
  rw [List.append_nil] at s
  exact .cons (out := none) ⟨0,enter⟩ s

inductive Unwind (table : Table) (out : Exit) :
    List (Option Site → Code) → Heap → List Effect → Heap → Prop
  | last (h) : Unwind table out [] h [] h
  | inner {d ds h xs k ys t vs} (nested : Unwind table out ds h xs k)
      (outer : RunsTo table (d out.place) k ys (.normal vs) t) :
      Unwind table out (d::ds) h (xs ++ ys) t

theorem registered {table body h xs out k ds ys t}
    (main : RunsTo table body h xs out k) (ok : Unwind table out ds k ys t) :
    RunsTo table (protectedBy ds body) h (xs ++ ys) out t := by
  induction ok generalizing h body xs with
  | last => simpa [protectedBy]
  | inner _ outer ih =>
    rw [protectedBy,← List.append_assoc]
    exact cleanRun (ih main) outer

def enabled (checks : Bool) (argument : Code) : Code :=
  if checks then argument else nop

theorem disabled (table h argument) :
    RunsTo table (enabled false argument) h [] (.normal []) h :=
  valueRun _ _ _

def emit (e : Event) : Code := .step fun h => .resume [] h (some e.effect)

def schedule : Schedule → Code
  | .act e => emit e
  | .elide => nop
  | .seq a b => seq (schedule a) (schedule b)
  | .guard g on yes no =>
    decideArm (fun _ => on) (schedule g) (schedule yes) (schedule no)

theorem scheduled (table : Table) (h : Heap) (s : Schedule) :
    RunsTo table (schedule s) h ((events s).map Event.effect) (.normal []) h := by
  induction s with
  | elide => exact valueRun _ _ _
  | act e => exact fun _ => .cons (out := some e.effect) ⟨0,rfl⟩ (.nil _)
  | seq a b left right =>
    rw [events,List.map_append,schedule]
    exact bindRun left right
  | guard g on yes no test success failure =>
    rw [events,List.map_append,schedule]
    apply bindRun test
    cases on
    · exact failure
    · exact success

end Production.Eval
