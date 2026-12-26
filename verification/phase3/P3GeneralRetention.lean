import P3GeneralHostScalar

namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

-- The barrier changes staging eligibility. At runtime it forwards the
-- entire result pack with exactly the original heap, serial and trace.
theorem retainedRuntime {p : Project Item} {e : Expr} {scope h n trace vs k j}
    (site : Site) (child : Runs p (eval operations scope e) h n trace (.normal vs) k j) :
    Runs p (eval operations scope (.primitive site .runtimeBarrier [e]))
      h n trace (.normal vs) k j := by
  have args : Arguments p [eval operations scope e] h n trace [vs] k j := by
    simpa only [List.append_nil] using Arguments.next child (.empty k j)
  have orderedOne : Runs p (Control.ordered [eval operations scope e]) h n trace (.normal vs) k j := by
    simpa using args.done
  rw [eval,descend,List.map_cons,List.map_nil]
  simpa only [List.append_nil] using
    Control.bind (b := operations.prim site .runtimeBarrier) orderedOne
      (show Runs p (operations.prim site .runtimeBarrier vs) k j [] (.normal vs) k j from
        finish _ _ _)

theorem retainedExit {p : Project Item} {e : Expr} {scope h n trace r k j}
    (site : Site) (child : Runs p (eval operations scope e) h n trace r k j)
    (escape : ∀ vs, r ≠ .normal vs) :
    Runs p (eval operations scope (.primitive site .runtimeBarrier [e]))
      h n trace r k j := by
  rw [eval,descend,List.map_cons,List.map_nil]
  exact Control.escape (Control.escape child escape _) escape _

theorem cannotFold (ds : Files) (e : Expr) (site : Site) (f force n) :
    Early.evaluate ds (.primitive site .runtimeBarrier [e]) f force n = none := by
  simp [Early.evaluate,Early.plain,guard]

theorem zeroResult {ty v} (site : Site) (valid : Fixed.zero ty = some v) :
    primitive site (.initialize ty) [] = values [v] := by
  change (match Fixed.zero ty with
    | some x => values [x]
    | none => malformed "zero initializer") = _
  rw [valid]

end Production.Standard.General.Resolved.Core
