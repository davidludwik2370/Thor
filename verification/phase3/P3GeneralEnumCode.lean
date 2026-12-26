import P3GeneralScalars

/- Inherited enum operations at Odin 8169255. The input consists of
   resolved, legal member names and the exact constants of the explicit
   initializers after check_assignment. Each name, type and initializer
   must first pass check_enum_type. No runtime coercion in the counter. -/
namespace Production.Standard.General.Resolved.Core.EnumLayout
set_option autoImplicit false

-- The magnitude check in check_enum_type applies only when the member
-- is implicit and the base is explicit. A missing base denotes t_int.
-- The target supplies the width of t_int. An absent initializer is
-- syntax, never a failed attempt to evaluate an explicit initializer.
def implicitFits (base : Option WordType) (n : Int) : Bool :=
  match base with
  | none => true
  | some w => decide (n.natAbs < 2^w.width)

def counters (base : Option WordType) (specs : Specs) : Option Fields :=
  let fs := assign 0 specs
  if (specs.zip fs).all fun (input,field) =>
      input.2.isSome || implicitFits base field.2 then some fs
  else none

-- Use only at actual materialization in the declared representation.
-- A direct conversion of a constant uses its exact code instead.
def materialize (base : WordType) (constant : Int) := Scalars.wrap base constant

theorem unchanged {base specs fields} (ok : counters base specs = some fields) :
    fields = assign 0 specs := by
  dsimp [counters] at ok
  split at ok
  · exact (Option.some.inj ok).symm
  · contradiction

theorem boundary :
    let w : WordType := ⟨true,16⟩
    let fs : Fields := [("high",32767),("next",32768),("again",32769)]
    counters (some w) [("high",some 32767),("next",none),("again",none)] = some fs ∧
    materialize w 32768 = -32768 ∧ materialize w 32769 = -32767 ∧
    first 32768 fs = some "next" ∧ first (materialize w 32768) fs = none ∧
    counters (some ⟨false,8⟩) [("high",some 255),("over",none)] = none ∧
    counters (some ⟨false,8⟩) [("high",some 255),("reset",some 0),("one",none)] =
      some [("high",255),("reset",0),("one",1)] ∧
    implicitFits (some ⟨true,8⟩) 256 = false ∧ implicitFits none 256 = true := by
  decide +kernel

end Production.Standard.General.Resolved.Core.EnumLayout
