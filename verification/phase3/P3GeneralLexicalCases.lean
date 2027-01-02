import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def nest_local : Files := [("main.thor",include_str "fixtures/nested-local/main.thor")]
def nest_forward : Files := [("main.thor",include_str "fixtures/nested-forward/main.thor")]
def nest_same : Files := [("main.thor",include_str "fixtures/nested-same/main.thor")]
def nest_inner : Files := [("main.thor",include_str "fixtures/nested-inner/main.thor")]

theorem localDeclarations :
    Obligations nest_local (printed ["5"]) ∧
    Obligations nest_forward (printed ["5"]) ∧
    Obligations nest_same (printed ["7"]) ∧
    Obligations nest_inner (printed ["6"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_nested : Files := [("main.thor",include_str "fixtures/nested-nested/main.thor")]
def nest_sibling : Files := [("main.thor",include_str "fixtures/nested-sibling/main.thor")]
def nest_recur : Files := [("main.thor",include_str "fixtures/nested-recur/main.thor")]
def nest_mutual : Files := [("main.thor",include_str "fixtures/nested-mutual/main.thor")]

theorem localCalls :
    Obligations nest_nested (printed ["2"]) ∧
    Obligations nest_sibling (printed ["7"]) ∧
    Obligations nest_recur (printed ["24"]) ∧
    Obligations nest_mutual (printed ["true true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_const : Files := [("main.thor",include_str "fixtures/nested-const/main.thor")]
def nest_later : Files := [("main.thor",include_str "fixtures/nested-later/main.thor")]
def nest_compound : Files := [("main.thor",include_str "fixtures/nested-compound/main.thor")]
def nest_shaden : Files := [("main.thor",include_str "fixtures/nested-shaden/main.thor")]

theorem localConstants :
    Obligations nest_const (printed ["10"]) ∧
    Obligations nest_later (printed ["10"]) ∧
    Obligations nest_compound (printed ["12"]) ∧
    Obligations nest_shaden (printed ["5 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_stage : Files := [("main.thor",include_str "fixtures/nested-stage/main.thor")]
def nest_generic : Files := [("main.thor",include_str "fixtures/nested-generic/main.thor")]
def nest_choose : Files := [("main.thor",include_str "fixtures/nested-choose/main.thor")]
def nest_mixedcap : Files := [("main.thor",include_str "fixtures/nested-mixedcap/main.thor")]

theorem localContexts :
    Obligations nest_stage (printed ["5 8"]) ∧
    Obligations nest_generic (printed ["4 true"]) ∧
    Obligations nest_choose (printed ["1 2"]) ∧
    Obligations nest_mixedcap (printed ["7 7 11"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_childgeneric : Files := [("main.thor",include_str "fixtures/nested-childgeneric/main.thor")]
def nest_childstage : Files := [("main.thor",include_str "fixtures/nested-childstage/main.thor")]
def nest_childexplicit : Files := [("main.thor",include_str "fixtures/nested-childexplicit/main.thor")]
def nest_twolevels : Files := [("main.thor",include_str "fixtures/nested-twolevels/main.thor")]

theorem localTypeKeys :
    Obligations nest_childgeneric (printed ["10 16"]) ∧
    Obligations nest_childstage (printed ["10 16"]) ∧
    Obligations nest_childexplicit (printed ["1 true"]) ∧
    Obligations nest_twolevels (printed ["10 16"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_callback : Files := [("main.thor",include_str "fixtures/nested-callback/main.thor")]
def nest_mutcallback : Files := [("main.thor",include_str "fixtures/nested-mutcallback/main.thor")]
def nest_callbackalias : Files := [("main.thor",include_str "fixtures/nested-callbackalias/main.thor")]
def nest_callsboth : Files := [("main.thor",include_str "fixtures/nested-callsboth/main.thor")]

theorem localFunctions :
    Obligations nest_callback (printed ["4 7"]) ∧
    Obligations nest_mutcallback (printed ["-5 -32"]) ∧
    Obligations nest_callbackalias (printed ["12"]) ∧
    Obligations nest_callsboth (printed ["3 9"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_localhost : Files := [("main.thor",include_str "fixtures/nested-localhost/main.thor")]
def nest_mainhost : Files := [("main.thor",include_str "fixtures/nested-mainhost/main.thor")]
def nest_packagehost : Files := [("main.thor",include_str "fixtures/nested-packagehost/main.thor")]
def nest_bridge : Files := [("main.thor",include_str "fixtures/nested-bridge/main.thor")]

theorem localStages :
    Obligations nest_localhost (printed ["9"]) ∧
    Obligations nest_mainhost (printed ["8"]) ∧
    Obligations nest_packagehost (printed ["4 7"]) ∧
    Obligations nest_bridge (printed ["5 8"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_cap : Files := [("main.thor",include_str "fixtures/nested-cap/main.thor")]
def nest_capreal : Files := [("main.thor",include_str "fixtures/nested-capreal/main.thor")]
def nest_enumcap : Files := [("main.thor",include_str "fixtures/nested-enumcap/main.thor")]
def nest_dynamic : Files := [("main.thor",include_str "fixtures/nested-dynamic/main.thor")]

theorem localCasts :
    Obligations nest_cap (printed ["9"]) ∧
    Obligations nest_capreal (printed ["5 10"]) ∧
    Obligations nest_enumcap (printed ["1 2"]) ∧
    Obligations nest_dynamic (printed ["5 16777216"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_signed : Files := [("main.thor",include_str "fixtures/nested-signed/main.thor")]
def nest_precision : Files := [("main.thor",include_str "fixtures/nested-precision/main.thor")]
def nest_negative : Files := [("main.thor",include_str "fixtures/nested-negative/main.thor")]
def nest_width : Files := [("main.thor",include_str "fixtures/nested-width/main.thor")]

theorem localFloatInteger :
    Obligations nest_signed (printed ["-3 4 0 0"]) ∧
    Obligations nest_precision (printed ["-4 7"]) ∧
    Obligations nest_negative (printed ["-9223372036854775808 9223372036854774784"]) ∧
    Obligations nest_width (printed ["16777216 16777217 16777220"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_dispatch : Files := [("main.thor",include_str "fixtures/nested-dispatch/main.thor")]
def nest_shadow : Files := [("main.thor",include_str "fixtures/nested-shadow/main.thor")]
def nest_siblings : Files := [("main.thor",include_str "fixtures/nested-siblings/main.thor")]
def nest_onlylocal : Files := [("main.thor",include_str "fixtures/nested-onlylocal/main.thor")]

theorem localBoundaries :
    Obligations nest_dispatch (printed ["7 8 8"]) ∧
    Obligations nest_shadow (printed ["9 4"]) ∧
    Obligations nest_siblings (printed ["6 7"]) ∧
    Obligations nest_onlylocal (printed ["3 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_keymatch : Files := [("main.thor",include_str "fixtures/nested-keymatch/main.thor")]
def nest_forwardalias : Files := [("main.thor",include_str "fixtures/nested-forwardalias/main.thor")]
def nest_pair : Files := [("main.thor",include_str "fixtures/nested-pair/main.thor")]
def nest_defer : Files := [("main.thor",include_str "fixtures/nested-defer/main.thor")]

theorem localOrder :
    Obligations nest_keymatch (printed ["-4 4"]) ∧
    Obligations nest_forwardalias (printed ["7"]) ∧
    Obligations nest_pair (printed ["4 7"]) ∧
    Obligations nest_defer (printed ["2","1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_view : Files := [("main.thor",include_str "fixtures/nested-view/main.thor")]
def nest_collapsed : Files := [("main.thor",include_str "fixtures/nested-collapsed/main.thor")]
def nest_mutate : Files := [("main.thor",include_str "fixtures/nested-mutate/main.thor")]
def nest_exact : Files := [("main.thor",include_str "fixtures/nested-exact/main.thor")]

theorem localStorage :
    Obligations nest_view (printed ["7 2"]) ∧
    Obligations nest_collapsed (printed ["8 3"]) ∧
    Obligations nest_mutate (printed ["2 2"]) ∧
    Obligations nest_exact (printed ["5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_scalar : Files := [("main.thor",include_str "fixtures/nested-scalar/main.thor")]
def nest_narrow : Files := [("main.thor",include_str "fixtures/nested-narrow/main.thor")]
def nest_multiple : Files := [("main.thor",include_str "fixtures/nested-multiple/main.thor")]
def nest_deeper : Files := [("main.thor",include_str "fixtures/nested-deeper/main.thor")]

theorem localSignatures :
    Obligations nest_scalar (printed ["9 1.5 0.25"]) ∧
    Obligations nest_narrow (printed ["7 254"]) ∧
    Obligations nest_multiple (printed ["1.5 1.5"]) ∧
    Obligations nest_deeper (printed ["1.5 8"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_boolean : Files := [("main.thor",include_str "fixtures/nested-boolean/main.thor")]
def nest_value : Files := [("main.thor",include_str "fixtures/nested-value/main.thor")]
def nest_counter : Files := [("main.thor",include_str "fixtures/nested-counter/main.thor")]
def nest_condition : Files := [("main.thor",include_str "fixtures/nested-condition/main.thor")]

theorem localTruth :
    Obligations nest_boolean (printed ["1 0 1 0"]) ∧
    Obligations nest_value (printed ["1 0"]) ∧
    Obligations nest_counter (printed ["1 1"]) ∧
    Obligations nest_condition (printed ["false true true true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_offset : Files := [("main.thor",include_str "fixtures/nested-offset/main.thor")]
def nest_passed : Files := [("main.thor",include_str "fixtures/nested-passed/main.thor")]
def nest_localbias : Files := [("main.thor",include_str "fixtures/nested-localbias/main.thor")]
def nest_truth : Files := [("main.thor",include_str "fixtures/nested-truth/main.thor")]

theorem localExplicit :
    Obligations nest_offset (printed ["8"]) ∧
    Obligations nest_passed (printed ["5 8"]) ∧
    Obligations nest_localbias (printed ["7"]) ∧
    Obligations nest_truth (printed ["false true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_small : Files := [("main.thor",include_str "fixtures/nested-small/main.thor")]
def nest_large : Files := [("main.thor",include_str "fixtures/nested-large/main.thor")]
def nest_largecopy : Files := [("main.thor",include_str "fixtures/nested-largecopy/main.thor")]
def nest_indirect : Files := [("main.thor",include_str "fixtures/nested-indirect/main.thor")]

theorem localTransport :
    Obligations nest_small (printed ["1 [9, 2]"]) ∧
    Obligations nest_large (printed ["1 [9, 2, 3]"]) ∧
    Obligations nest_largecopy (printed ["5 [9, 2, 3]"]) ∧
    Obligations nest_indirect (printed ["1 1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_relay : Files := [("main.thor",include_str "fixtures/nested-relay/main.thor")]
def nest_buf : Files := [("main.thor",include_str "fixtures/nested-buf/main.thor")]
def nest_varbuf : Files := [("main.thor",include_str "fixtures/nested-varbuf/main.thor")]

theorem localRelay :
    Obligations nest_relay (printed ["1 [9, 2, 3]"]) ∧
    Obligations nest_buf (printed ["[42] 3"]) ∧
    Obligations nest_varbuf (printed ["5 9"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def nest_dtype : Files := [("main.thor",include_str "fixtures/nested-dtype/main.thor")]
def nest_recval : Files := [("main.thor",include_str "fixtures/nested-recval/main.thor")]
def nest_alias : Files := [("main.thor",include_str "fixtures/nested-alias/main.thor")]

theorem lexicalLayouts :
    Obligations nest_dtype (printed ["3 true"]) ∧
    Obligations nest_recval (printed ["3 true"]) ∧
    Obligations nest_alias (printed ["3 6"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
