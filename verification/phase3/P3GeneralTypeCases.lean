import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def wt_basic : Files := [("main.thor",include_str "fixtures/witness-basic/main.thor")]
def wt_trailing : Files := [("main.thor",include_str "fixtures/witness-trailing/main.thor")]
def wt_simple : Files := [("main.thor",include_str "fixtures/witness-simple/main.thor")]
def wt_unused : Files := [("main.thor",include_str "fixtures/witness-unused/main.thor")]

theorem typePositions :
    Obligations wt_basic (printed ["4 true"]) ∧
    Obligations wt_trailing (printed ["3 3"]) ∧
    Obligations wt_simple (printed ["7"]) ∧
    Obligations wt_unused (printed ["9 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_mixed : Files := [("main.thor",include_str "fixtures/witness-mixed/main.thor")]
def wt_pair : Files := [("main.thor",include_str "fixtures/witness-pair/main.thor")]
def wt_inferred : Files := [("main.thor",include_str "fixtures/witness-inferred/main.thor")]
def wt_puregroup : Files := [("main.thor",include_str "fixtures/witness-puregroup/main.thor")]

theorem typeAndValues :
    Obligations wt_mixed (printed ["true 4"]) ∧
    Obligations wt_pair (printed ["3 false"]) ∧
    Obligations wt_inferred (printed ["12 false"]) ∧
    Obligations wt_puregroup (printed ["2 false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_bind : Files := [("main.thor",include_str "fixtures/witness-bind/main.thor")]
def wt_forward : Files := [("main.thor",include_str "fixtures/witness-forward/main.thor")]
def wt_recur : Files := [("main.thor",include_str "fixtures/witness-recur/main.thor")]
def wt_shadowing : Files := [("main.thor",include_str "fixtures/witness-shadowing/main.thor")]

theorem typeInference :
    Obligations wt_bind (printed ["9 false"]) ∧
    Obligations wt_forward (printed ["false 12"]) ∧
    Obligations wt_recur (printed ["7 true"]) ∧
    Obligations wt_shadowing (printed ["true 9"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_select : Files := [("main.thor",include_str "fixtures/witness-select/main.thor")]
def wt_condition : Files := [("main.thor",include_str "fixtures/witness-condition/main.thor")]
def wt_join : Files := [("main.thor",include_str "fixtures/witness-join/main.thor")]
def wt_shape : Files := [("main.thor",include_str "fixtures/witness-shape/main.thor")]

theorem typeSelection :
    Obligations wt_select (printed ["9 true"]) ∧
    Obligations wt_condition (printed ["9 false"]) ∧
    Obligations wt_join (printed ["true true 9 4"]) ∧
    Obligations wt_shape (printed ["1 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_narrow : Files := [("main.thor",include_str "fixtures/witness-narrow/main.thor")]
def wt_fraction : Files := [("main.thor",include_str "fixtures/witness-fraction/main.thor")]
def wt_scalar : Files := [("main.thor",include_str "fixtures/witness-scalar/main.thor")]
def wt_alias : Files := [("main.thor",include_str "fixtures/witness-alias/main.thor")]

theorem typeIdentities :
    Obligations wt_narrow (printed ["true false false"]) ∧
    Obligations wt_fraction (printed ["1.5 0.125 -3 255"]) ∧
    Obligations wt_scalar (printed ["12 1.5 hello"]) ∧
    Obligations wt_alias (printed ["8 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_defaulted : Files := [("main.thor",include_str "fixtures/witness-defaulted/main.thor")]
def wt_labels : Files := [("main.thor",include_str "fixtures/witness-labels/main.thor")]
def wt_mixeddef : Files := [("main.thor",include_str "fixtures/witness-mixeddef/main.thor")]
def wt_zero : Files := [("main.thor",include_str "fixtures/witness-zero/main.thor")]

theorem typeDefaults :
    Obligations wt_defaulted (printed ["5 9"]) ∧
    Obligations wt_labels (printed ["2","3","32 47"]) ∧
    Obligations wt_mixeddef (printed ["7 7"]) ∧
    Obligations wt_zero (printed ["0 false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_staticmix : Files := [("main.thor",include_str "fixtures/witness-staticmix/main.thor")]
def wt_flag : Files := [("main.thor",include_str "fixtures/witness-flag/main.thor")]
def wt_typedval : Files := [("main.thor",include_str "fixtures/witness-typedval/main.thor")]
def wt_typedlocal : Files := [("main.thor",include_str "fixtures/witness-typedlocal/main.thor")]

theorem typeSpecializations :
    Obligations wt_staticmix (printed ["10 7"]) ∧
    Obligations wt_flag (printed ["3 5 7"]) ∧
    Obligations wt_typedval (printed ["2 5"]) ∧
    Obligations wt_typedlocal (printed ["3 false -4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_callback : Files := [("main.thor",include_str "fixtures/witness-callback/main.thor")]
def wt_binding : Files := [("main.thor",include_str "fixtures/witness-binding/main.thor")]
def wt_namedOrder : Files := [("main.thor",include_str "fixtures/witness-namedOrder/main.thor")]
def wt_reorder : Files := [("main.thor",include_str "fixtures/witness-reorder/main.thor")]

theorem typeCalls :
    Obligations wt_callback (printed ["9"]) ∧
    Obligations wt_binding (printed ["right 12"]) ∧
    Obligations wt_namedOrder (printed ["5","2","7"]) ∧
    Obligations wt_reorder (printed ["5","2","5 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_run : Files := [("main.thor",include_str "fixtures/witness-run/main.thor")]
def wt_tagged : Files := [("main.thor",include_str "fixtures/witness-tagged/main.thor")]
def wt_tcast : Files := [("main.thor",include_str "fixtures/witness-tcast/main.thor")]
def wt_fixed : Files := [("main.thor",include_str "fixtures/witness-fixed/main.thor")]

theorem typeHost :
    Obligations wt_run (printed ["3 true"]) ∧
    Obligations wt_tagged (printed ["true 7 10"]) ∧
    Obligations wt_tcast (printed ["3 3"]) ∧
    Obligations wt_fixed (printed ["Pair{key = 4, flag = true}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def wt_strings : Files := [("main.thor",include_str "fixtures/witness-strings/main.thor")]
def wt_slices : Files := [("main.thor",include_str "fixtures/witness-slices/main.thor")]
def wt_read : Files := [("main.thor",include_str "fixtures/witness-read/main.thor")]
def wt_owner : Files := [("main.thor",include_str "fixtures/witness-owner/main.thor")]

theorem typeHeaders :
    Obligations wt_strings (printed ["echo"]) ∧
    Obligations wt_slices (printed ["3"]) ∧
    Obligations wt_read (printed ["4 2"]) ∧
    Obligations wt_owner (printed ["value 4 value false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
