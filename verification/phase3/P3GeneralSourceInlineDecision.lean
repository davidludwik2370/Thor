import P3GeneralSourceReview

namespace Production.Standard.General.Source.Raw
open Sequence.Fold Resolved.Core
set_option autoImplicit false

-- Omission is decided after placement. No property of the supplied
-- argument is needed here, including whether it is nil or a callback
-- whose result happens to equal that of the helper.
theorem Types.suppliedInline (pos helper spec) :
    Types.chooseDefault false pos helper spec = some (none,[]) := rfl

theorem Types.nativeDefault {spec : Specialization} (pos helper)
    (ordinary : spec.types.isEmpty && spec.values.isEmpty) :
    Types.chooseDefault true pos helper spec =
      some (some (.callback (some (pos,[]))),[]) := by
  simp [Types.chooseDefault,ordinary]

theorem Types.liftedDefault {spec : Specialization} (pos helper key)
    (lift : ¬(spec.types.isEmpty && spec.values.isEmpty))
    (found : spec.substitution = some key) :
    ∃ m d, Types.chooseDefault true pos helper spec =
        some (some (.callback (some (pos,key))),[m]) ∧
      m.request = some d ∧ d.selection = some spec ∧
      m.provider = d.head ∧ d.head = {helper with key := (pos,key)} := by
  simp [Types.chooseDefault,lift,found]

theorem Types.unknownDefault {spec : Specialization} (pos helper)
    (lift : ¬(spec.types.isEmpty && spec.values.isEmpty))
    (unavailable : spec.substitution = none) :
    Types.chooseDefault true pos helper spec = none := by
  simp [Types.chooseDefault,lift,unavailable]

theorem Types.rejectedDefault {u sig t} (bad : Types.inlineFault u sig = some t)
    (reader key clauses) : Types.scheme reader u key sig clauses = none := by
  simp [Types.scheme,bad,guard,bind,Option.bind_eq_none_iff]

end Production.Standard.General.Source.Raw
