import P3GeneralFieldCases
import P3GeneralEnumCases
import P3GeneralMixedFields
import P3GeneralUsingCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

-- No successful reading of these edits. The native suite independently
-- checks which error occurs and which bytes the diagnostic underlines.
theorem enumDeclarations :
    [fieldChange ek_identity
       "ordinary, special, last"
       "ordinary, special, ordinary",
     fieldChange ek_typed
       "high = 12"
       "high = 32768",
     fieldChange ek_typed
       "i16 {low = -3, first, high = 12, next}"
       "u8 {low = 0, first, high = 255, next}",
     fieldChange ek_typed
       "enum i16"
       "enum f32",
     fieldChange ek_typed
       "low = -3"
       "low = first"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem enumContext :
    [fieldChange ek_identity
       "k : Kind = .special"
       "k := .special",
     fieldChange ek_identity
       "k : Kind = .special"
       "k : Kind = .missing",
     fieldChange ek_identity
       "Kind.ordinary"
       "Kind.absent",
     fieldChange ek_identity
       "k : Kind = .special"
       "k : Kind = 1",
     fieldChange ek_reassign
       "x = .last"
       "x = 1",
     fieldChange ek_argument
       "flip(.ordinary)"
       "flip(1)",
     fieldChange ek_argument
       "return .special"
       "return 1",
     fieldChange ek_default
       "Kind = .special"
       "Kind = .missing",
     fieldChange ek_aliasrecord
       ".ordinary,.special"
       ".ordinary,Kind.special",
     fieldChange ek_aliasrecord
       "p.left,p.right"
       "p.left==p.right,p.right"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem enumExhaustiveness :
    [fieldChange ek_res
       "case .ordinary,.special"
       "case .ordinary",
     fieldChange ek_res
       "case .last: 7"
       "case .special: 7",
     fieldChange ek_res
       "case .ordinary,.special: 4"
       "case .ordinary,.special: bad_name",
     fieldChange ek_defaulted
       "case .ordinary,.special"
       "case .ordinary",
     fieldChange ek_dupswitch
       "case .c:"
       "case .b,.c:",
     fieldChange ek_presult
       "case: 9"
       "case .last: 9",
     fieldChange ek_part
       "#partial switch"
       "switch"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem enumPermissions :
    [fieldChange ek_immutable
       "fmt.println"
       "r.kind = .last; fmt.println",
     fieldChange ek_byvalue
       "return side"
       "side = 1; return side",
     fieldChange ek_self
       "using p:^Pair"
       "using p:Pair",
     fieldChange ek_self
       "using p:^Pair"
       "using p:^Pair, x:int = 0",
     fieldChange ek_pointer
       "p:=Pair"
       "p:>Pair",
     fieldChange ek_pointer
       "fmt.println(p)"
       "p^.x=1; fmt.println(p)",
     fieldChange ek_compound
       "r.angle-=2"
       "r.angle-=r.side",
     fieldChange ek_compound
       "r.kind+=Kind.special"
       "r.kind+=.missing"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- An explicit conversion may produce an unnamed code. An exhaustive
-- result switch without a default traps at the switch in that case.
theorem enumMiss :
    (confirm api requested host (input (fieldChange ek_res "Kind.last" "Kind(8)") .build) 4800).map
      (·.result) = some (.trapped ("/p/main.thor",113,119) "unmatched enum value") := by
  decide +kernel

-- Do not turn the signed implicit successor discrepancy into a success
-- or a required rejection. Constant and stored readings currently differ.
theorem enumSignedBoundary :
    (openMain (fieldChange (fieldChange ek_typed "high = 12" "high = 32767")
      "= .first" "= .next")).isNone := by decide +kernel

-- A missing interpretation or a replay limit must never count as
-- evidence against a changed result. Match the positive replay bound.
def enumDiffers (fs : Files) (unexpected : List String) : Bool :=
  (confirm api requested host (input fs .build) 4800).any fun a =>
    decide (a ≠ printed unexpected)

-- Wrong alias order, a duplicated subject, sequential stores, lost
-- writes through an alias and a missed deferred update.
theorem enumWrongResults :
    enumDiffers ek_duplicate ["two 1"] ∧
    enumDiffers ek_counted ["5 2"] ∧
    enumDiffers ek_self ["Pair{x = 3, y = 3}"] ∧
    enumDiffers ek_aliased ["Pair{x = 2, y = 3}"] ∧
    enumDiffers ek_delayed ["Pair{x = 5, y = 1}"] := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
