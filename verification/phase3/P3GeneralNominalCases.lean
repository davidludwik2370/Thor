import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def nm_diff : Files := [("main.thor",include_str "fixtures/nominal-diff/main.thor")]
def nm_same : Files := [("main.thor",include_str "fixtures/nominal-same/main.thor")]
def nm_alias : Files := [("main.thor",include_str "fixtures/nominal-alias/main.thor")]
def nm_aliascast : Files := [("main.thor",include_str "fixtures/nominal-aliascast/main.thor")]

theorem nominalIdentities :
    Obligations nm_diff (printed ["true false false"]) ∧
    Obligations nm_same (printed ["true"]) ∧
    Obligations nm_alias (printed ["6 15"]) ∧
    Obligations nm_aliascast (printed ["4 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_angle : Files := [("main.thor",include_str "fixtures/nominal-angle/main.thor")]
def nm_width : Files := [("main.thor",include_str "fixtures/nominal-width/main.thor")]
def nm_integer : Files := [("main.thor",include_str "fixtures/nominal-integer/main.thor")]
def nm_lhs : Files := [("main.thor",include_str "fixtures/nominal-lhs/main.thor")]

theorem nominalMath :
    Obligations nm_angle (printed ["true 1.5"]) ∧
    Obligations nm_width (printed ["10 true -8"]) ∧
    Obligations nm_integer (printed ["3"]) ∧
    Obligations nm_lhs (printed ["11 true -8 16 2 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_assoc : Files := [("main.thor",include_str "fixtures/nominal-assoc/main.thor")]
def nm_aliasgen : Files := [("main.thor",include_str "fixtures/nominal-aliasgen/main.thor")]
def nm_generic : Files := [("main.thor",include_str "fixtures/nominal-generic/main.thor")]
def nm_genericf : Files := [("main.thor",include_str "fixtures/nominal-genericf/main.thor")]

theorem nominalSelection :
    Obligations nm_assoc (printed ["4 2"]) ∧
    Obligations nm_aliasgen (printed ["2 4"]) ∧
    Obligations nm_generic (printed ["1 2 2"]) ∧
    Obligations nm_genericf (printed ["2.25"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_nested : Files := [("main.thor",include_str "fixtures/nominal-nested/main.thor")]
def nm_arr : Files := [("main.thor",include_str "fixtures/nominal-arr/main.thor")]
def nm_default : Files := [("main.thor",include_str "fixtures/nominal-default/main.thor")]
def nm_blank : Files := [("main.thor",include_str "fixtures/nominal-blank/main.thor")]

theorem nominalValues :
    Obligations nm_nested (printed ["6"]) ∧
    Obligations nm_arr (printed ["8 true"]) ∧
    Obligations nm_default (printed ["2.5 1"]) ∧
    Obligations nm_blank (printed ["0 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_explicit : Files := [("main.thor",include_str "fixtures/nominal-explicit/main.thor")]
def nm_castint : Files := [("main.thor",include_str "fixtures/nominal-castint/main.thor")]
def nm_bool : Files := [("main.thor",include_str "fixtures/nominal-bool/main.thor")]
def nm_enumflags : Files := [("main.thor",include_str "fixtures/nominal-enumflags/main.thor")]
def nm_dec : Files := [("main.thor",include_str "fixtures/nominal-dec/main.thor")]

theorem nominalConversions :
    Obligations nm_explicit (printed ["2.75 true"]) ∧
    Obligations nm_castint (printed ["2 2 2"]) ∧
    Obligations nm_bool (printed ["true false"]) ∧
    Obligations nm_enumflags (printed ["true false true"]) ∧
    Obligations nm_dec (printed ["2.5 0.4 -5 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_timed : Files := [("main.thor",include_str "fixtures/nominal-timed/main.thor")]
def nm_ticker : Files := [("main.thor",include_str "fixtures/nominal-ticker/main.thor")]
def nm_direct : Files := [("main.thor",include_str "fixtures/nominal-direct/main.thor")]
def nm_units : Files := [("main.thor",include_str "fixtures/nominal-units/main.thor")]

theorem nominalTime :
    Obligations nm_timed (printed ["true"]) ∧
    Obligations nm_ticker (printed ["-0.5 60000000000"]) ∧
    Obligations nm_direct (printed ["1 2"]) ∧
    Obligations nm_units (printed ["1s 9223372036854775807 -1e-09"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_negative : Files := [("main.thor",include_str "fixtures/nominal-negative/main.thor")]
def nm_rounded : Files := [("main.thor",include_str "fixtures/nominal-rounded/main.thor")]
def nm_late : Files := [("main.thor",include_str "fixtures/nominal-late/main.thor")]
def nm_twice : Files := [("main.thor",include_str "fixtures/nominal-twice/main.thor")]

theorem nominalRounding :
    Obligations nm_negative (printed ["true -1 -1"]) ∧
    Obligations nm_rounded (printed ["true true"]) ∧
    Obligations nm_late (printed ["false false"]) ∧
    Obligations nm_twice (printed ["1 1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_cast : Files := [("main.thor",include_str "fixtures/nominal-cast/main.thor")]
def nm_unitsalias : Files := [("main.thor",include_str "fixtures/nominal-unitsalias/main.thor")]
def nm_shadowing : Files := [("main.thor",include_str "fixtures/nominal-shadowing/main.thor")]
def nm_durationg : Files := [("main.thor",include_str "fixtures/nominal-durationg/main.thor")]

theorem nominalAliases :
    Obligations nm_cast (printed ["true false true"]) ∧
    Obligations nm_unitsalias (printed ["1m0s 60000000000 60"]) ∧
    Obligations nm_shadowing (printed ["false true"]) ∧
    Obligations nm_durationg (printed ["1m0s 1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_minmax : Files := [("main.thor",include_str "fixtures/nominal-minmax/main.thor")]
def nm_minute : Files := [("main.thor",include_str "fixtures/nominal-minute/main.thor")]
def nm_fraction : Files := [("main.thor",include_str "fixtures/nominal-fraction/main.thor")]
def nm_clockzero : Files := [("main.thor",include_str "fixtures/nominal-clockzero/main.thor")]
def nm_base : Files := [("main.thor",include_str "fixtures/nominal-base/main.thor")]

theorem nominalFormat :
    Obligations nm_minmax (printed ["-2562047h47m16.854775808s 2562047h47m16.854775807s"]) ∧
    Obligations nm_minute (printed ["1ns 1µs 1ms 1s 1m0s 1h0m0s"]) ∧
    Obligations nm_fraction (printed ["1.25µs -1.25ms 1h0m5.000000012s 0s"]) ∧
    Obligations nm_clockzero (printed ["0s"]) ∧
    Obligations nm_base (printed ["-2 -1 -21"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_reassign : Files := [("main.thor",include_str "fixtures/nominal-reassign/main.thor")]
def nm_swap : Files := [("main.thor",include_str "fixtures/nominal-swap/main.thor")]
def nm_mutate : Files := [("main.thor",include_str "fixtures/nominal-mutate/main.thor")]
def nm_float : Files := [("main.thor",include_str "fixtures/nominal-float/main.thor")]

theorem nominalPlaces :
    Obligations nm_reassign (printed ["4"]) ∧
    Obligations nm_swap (printed ["5 3"]) ∧
    Obligations nm_mutate (printed ["1 true"]) ∧
    Obligations nm_float (printed ["9 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_bypass : Files := [("main.thor",include_str "fixtures/nominal-bypass/main.thor")]
def nm_staged : Files := [("main.thor",include_str "fixtures/nominal-staged/main.thor")]
def nm_stagef : Files := [("main.thor",include_str "fixtures/nominal-stagef/main.thor")]
def nm_stagen : Files := [("main.thor",include_str "fixtures/nominal-stagen/main.thor")]

theorem nominalHost :
    Obligations nm_bypass (printed ["4 true"]) ∧
    Obligations nm_staged (printed ["4"]) ∧
    Obligations nm_stagef (printed ["3.5 true"]) ∧
    Obligations nm_stagen (printed ["13 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_stageglobal : Files := [("main.thor",include_str "fixtures/nominal-stageglobal/main.thor")]
def nm_stagetime : Files := [("main.thor",include_str "fixtures/nominal-stagetime/main.thor")]
def nm_temporal : Files := [("main.thor",include_str "fixtures/nominal-temporal/main.thor")]
def nm_slice : Files := [("main.thor",include_str "fixtures/nominal-slice/main.thor")]

theorem nominalGlobal :
    Obligations nm_stageglobal (printed ["8 true"]) ∧
    Obligations nm_stagetime (printed ["2s true"]) ∧
    Obligations nm_temporal (printed ["59m59s"]) ∧
    Obligations nm_slice (printed ["999.000001ms 999000001"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_named : Files := [("main.thor",include_str "fixtures/nominal-named/main.thor")]
def nm_combo : Files := [("main.thor",include_str "fixtures/nominal-combo/main.thor")]
def nm_latechange : Files := [("main.thor",include_str "fixtures/nominal-latechange/main.thor")]
def nm_phase : Files := [("main.thor",include_str "fixtures/nominal-phase/main.thor")]

theorem nominalResults :
    Obligations nm_named (printed ["7"]) ∧
    Obligations nm_combo (printed ["3 4"]) ∧
    Obligations nm_latechange (printed ["5"]) ∧
    Obligations nm_phase (printed ["3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_wide : Files := [("main.thor",include_str "fixtures/nominal-wide/main.thor")]
def nm_small : Files := [("main.thor",include_str "fixtures/nominal-small/main.thor")]
def nm_rounded16 : Files := [("main.thor",include_str "fixtures/nominal-rounded16/main.thor")]
def nm_negzero : Files := [("main.thor",include_str "fixtures/nominal-negzero/main.thor")]

theorem nominalWidths :
    Obligations nm_wide (printed ["55340232221128654851"]) ∧
    Obligations nm_small (printed ["1"]) ∧
    Obligations nm_rounded16 (printed ["2.25"]) ∧
    Obligations nm_negzero (printed ["-0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nm_flag : Files := [("main.thor",include_str "fixtures/nominal-flag/main.thor")]
def nm_directf : Files := [("main.thor",include_str "fixtures/nominal-directf/main.thor")]
def nm_directw : Files := [("main.thor",include_str "fixtures/nominal-directw/main.thor")]
def nm_separate : Files := [("main.thor",include_str "fixtures/nominal-separate/main.thor")]

theorem nominalStores :
    Obligations nm_flag (printed ["true"]) ∧
    Obligations nm_directf (printed ["4"]) ∧
    Obligations nm_directw (printed ["-10"]) ∧
    Obligations nm_separate (printed ["5 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
