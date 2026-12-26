import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def ek_identity : Files := [("main.thor",include_str "fixtures/enum-identity/main.thor")]
def ek_duplicate : Files := [("main.thor",include_str "fixtures/enum-duplicate/main.thor")]
def ek_refvalue : Files := [("main.thor",include_str "fixtures/enum-refvalue/main.thor")]
def ek_namecount : Files := [("main.thor",include_str "fixtures/enum-namecount/main.thor")]
def ek_constval : Files := [("main.thor",include_str "fixtures/enum-constval/main.thor")]

theorem enumOrder :
    Obligations ek_identity (printed ["special ordinary 2 true"]) ∧
    Obligations ek_duplicate (printed ["one 1"]) ∧
    Obligations ek_refvalue (printed ["four 2"]) ∧
    Obligations ek_namecount (printed ["2 0"]) ∧
    Obligations ek_constval (printed ["4 7 11"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_argument : Files := [("main.thor",include_str "fixtures/enum-argument/main.thor")]
def ek_binding : Files := [("main.thor",include_str "fixtures/enum-binding/main.thor")]
def ek_reassign : Files := [("main.thor",include_str "fixtures/enum-reassign/main.thor")]
def ek_pure : Files := [("main.thor",include_str "fixtures/enum-pure/main.thor")]
def ek_default : Files := [("main.thor",include_str "fixtures/enum-default/main.thor")]
def ek_stage : Files := [("main.thor",include_str "fixtures/enum-stage/main.thor")]

theorem enumTypes :
    Obligations ek_argument (printed ["special ordinary"]) ∧
    Obligations ek_binding (printed ["zero active 9"]) ∧
    Obligations ek_reassign (printed ["last"]) ∧
    Obligations ek_pure (printed ["special"]) ∧
    Obligations ek_default (printed ["special last"]) ∧
    Obligations ek_stage (printed ["special"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_typed : Files := [("main.thor",include_str "fixtures/enum-typed/main.thor")]
def ek_zero : Files := [("main.thor",include_str "fixtures/enum-zero/main.thor")]
def ek_zerov : Files := [("main.thor",include_str "fixtures/enum-zerov/main.thor")]
def ek_aliasreset : Files := [("main.thor",include_str "fixtures/enum-aliasreset/main.thor")]
def ek_reset : Files := [("main.thor",include_str "fixtures/enum-reset/main.thor")]
def ek_numeric : Files := [("main.thor",include_str "fixtures/enum-numeric/main.thor")]

theorem enumStorage :
    Obligations ek_typed (printed ["-2 13 -3 first"]) ∧
    Obligations ek_zero (printed ["ordinary 0"]) ∧
    Obligations ek_zerov (printed ["%!(BAD ENUM VALUE=0) 0 %!(BAD ENUM VALUE=8)"]) ∧
    Obligations ek_aliasreset (printed ["4 a"]) ∧
    Obligations ek_reset (printed ["h low"]) ∧
    Obligations ek_numeric (printed ["active true 10"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_badcast : Files := [("main.thor",include_str "fixtures/enum-badcast/main.thor")]
def ek_casted : Files := [("main.thor",include_str "fixtures/enum-casted/main.thor")]
def ek_conv : Files := [("main.thor",include_str "fixtures/enum-conv/main.thor")]
def ek_enum32 : Files := [("main.thor",include_str "fixtures/enum-enum32/main.thor")]
def ek_float : Files := [("main.thor",include_str "fixtures/enum-float/main.thor")]
def ek_neg : Files := [("main.thor",include_str "fixtures/enum-neg/main.thor")]
def ek_step : Files := [("main.thor",include_str "fixtures/enum-step/main.thor")]

theorem enumConversions :
    Obligations ek_badcast (printed ["%!(BAD ENUM VALUE=3) 3"]) ∧
    Obligations ek_casted (printed ["special true"]) ∧
    Obligations ek_conv (printed ["1"]) ∧
    Obligations ek_enum32 (printed ["two"]) ∧
    Obligations ek_float (printed ["special"]) ∧
    Obligations ek_neg (printed ["%!(BAD ENUM VALUE=-1)"]) ∧
    Obligations ek_step (printed ["%!(BAD ENUM VALUE=19) 19"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_qualified : Files := [("main.thor",include_str "fixtures/enum-qualified/main.thor")]
def ek_comparison : Files := [("main.thor",include_str "fixtures/enum-comparison/main.thor")]
def ek_addpair : Files := [("main.thor",include_str "fixtures/enum-addpair/main.thor")]
def ek_argleft : Files := [("main.thor",include_str "fixtures/enum-argleft/main.thor")]
def ek_bool : Files := [("main.thor",include_str "fixtures/enum-bool/main.thor")]
def ek_cond : Files := [("main.thor",include_str "fixtures/enum-cond/main.thor")]
def ek_doubled : Files := [("main.thor",include_str "fixtures/enum-doubled/main.thor")]
def ek_generic : Files := [("main.thor",include_str "fixtures/enum-generic/main.thor")]

theorem enumPeers :
    Obligations ek_qualified (printed ["true false last ordinary"]) ∧
    Obligations ek_comparison (printed ["true true true"]) ∧
    Obligations ek_addpair (printed ["special"]) ∧
    Obligations ek_argleft (printed ["true true"]) ∧
    Obligations ek_bool (printed ["special"]) ∧
    Obligations ek_cond (printed ["special"]) ∧
    Obligations ek_doubled (printed ["special false"]) ∧
    Obligations ek_generic (printed ["special true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_cover : Files := [("main.thor",include_str "fixtures/enum-cover/main.thor")]
def ek_dupswitch : Files := [("main.thor",include_str "fixtures/enum-dupswitch/main.thor")]
def ek_res : Files := [("main.thor",include_str "fixtures/enum-res/main.thor")]
def ek_srange : Files := [("main.thor",include_str "fixtures/enum-srange/main.thor")]
def ek_counted : Files := [("main.thor",include_str "fixtures/enum-counted/main.thor")]
def ek_dynamic : Files := [("main.thor",include_str "fixtures/enum-dynamic/main.thor")]
def ek_signed : Files := [("main.thor",include_str "fixtures/enum-signed/main.thor")]

theorem enumAlternatives :
    Obligations ek_cover (printed ["2"]) ∧
    Obligations ek_dupswitch (printed ["1"]) ∧
    Obligations ek_res (printed ["7"]) ∧
    Obligations ek_srange (printed ["2"]) ∧
    Obligations ek_counted (printed ["5 1"]) ∧
    Obligations ek_dynamic (printed ["1"]) ∧
    Obligations ek_signed (printed ["2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ek_default2 : Files := [("main.thor",include_str "fixtures/enum-default2/main.thor")]
def ek_defaulted : Files := [("main.thor",include_str "fixtures/enum-defaulted/main.thor")]
def ek_part : Files := [("main.thor",include_str "fixtures/enum-part/main.thor")]
def ek_presult : Files := [("main.thor",include_str "fixtures/enum-presult/main.thor")]
def ek_ranged : Files := [("main.thor",include_str "fixtures/enum-ranged/main.thor")]
def ek_single : Files := [("main.thor",include_str "fixtures/enum-single/main.thor")]
def ek_unused : Files := [("main.thor",include_str "fixtures/enum-unused/main.thor")]

theorem enumDefault :
    Obligations ek_default2 (printed ["9"]) ∧
    Obligations ek_defaulted (printed ["11"]) ∧
    Obligations ek_part (printed ["9"]) ∧
    Obligations ek_presult (printed ["9"]) ∧
    Obligations ek_ranged (printed ["7"]) ∧
    Obligations ek_single (printed ["1"]) ∧
    Obligations ek_unused (printed ["after"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
