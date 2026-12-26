import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def pt_local : Files := [("main.thor",include_str "fixtures/byref-local/main.thor")]
def pt_twice : Files := [("main.thor",include_str "fixtures/byref-twice/main.thor")]
def pt_bool : Files := [("main.thor",include_str "fixtures/byref-bool/main.thor")]
def pt_same : Files := [("main.thor",include_str "fixtures/byref-same/main.thor")]
def pt_pair : Files := [("main.thor",include_str "fixtures/byref-pair/main.thor")]
def pt_alias : Files := [("main.thor",include_str "fixtures/byref-alias/main.thor")]
def pt_via : Files := [("main.thor",include_str "fixtures/byref-via/main.thor")]
def pt_nested : Files := [("main.thor",include_str "fixtures/byref-nested/main.thor")]
def pt_defer : Files := [("main.thor",include_str "fixtures/byref-defer/main.thor")]
def pt_element : Files := [("main.thor",include_str "fixtures/byref-element/main.thor")]
def pt_slice : Files := [("main.thor",include_str "fixtures/byref-slice/main.thor")]
def pt_indexed : Files := [("main.thor",include_str "fixtures/byref-indexed/main.thor")]
def pt_field : Files := [("main.thor",include_str "fixtures/byref-field/main.thor")]
def pt_capture : Files := [("main.thor",include_str "fixtures/byref-capture/main.thor")]
def pt_display : Files := [("main.thor",include_str "fixtures/byref-display/main.thor")]
def pt_branch : Files := [("main.thor",include_str "fixtures/byref-branch/main.thor")]
def pt_sc : Files := [("main.thor",include_str "fixtures/byref-sc/main.thor")]
def pt_pure : Files := [("main.thor",include_str "fixtures/byref-pure/main.thor")]
def pt_host : Files := [("main.thor",include_str "fixtures/byref-host/main.thor")]
def pt_indirect : Files := [("main.thor",include_str "fixtures/byref-indirect/main.thor")]
def pt_pureLoop : Files := [("main.thor",include_str "fixtures/byref-pureLoop/main.thor")]
def pt_pureArray : Files := [("main.thor",include_str "fixtures/byref-pureArray/main.thor")]
def pt_read : Files := [("main.thor",include_str "fixtures/byref-read/main.thor")]
def pt_recur : Files := [("main.thor",include_str "fixtures/byref-recur/main.thor")]
def pt_nonlocal : Files := [("main.thor",include_str "fixtures/byref-nonlocal/main.thor")]
def pt_iter : Files := [("main.thor",include_str "fixtures/byref-iter/main.thor")]
def pt_itfixed : Files := [("main.thor",include_str "fixtures/byref-itfixed/main.thor")]
def pt_itdynamic : Files := [("main.thor",include_str "fixtures/byref-itdynamic/main.thor")]
def pt_forwarder : Files := [("main.thor",include_str "fixtures/byref-forwarder/main.thor")]
def pt_localView : Files := [("main.thor",include_str "fixtures/byref-localView/main.thor")]
def pt_temp : Files := [("main.thor",include_str "fixtures/byref-temp/main.thor")]
def pt_callorder : Files := [("main.thor",include_str "fixtures/byref-callorder/main.thor")]
def pt_named : Files := [("main.thor",include_str "fixtures/byref-named/main.thor")]
def pt_two : Files := [("main.thor",include_str "fixtures/byref-two/main.thor")]
def pt_none : Files := [("main.thor",include_str "fixtures/byref-none/main.thor")]
def pt_tail : Files := [("main.thor",include_str "fixtures/byref-tail/main.thor")]
def pt_marked : Files := [("main.thor",include_str "fixtures/byref-marked/main.thor")]
def pt_shadow : Files := [("main.thor",include_str "fixtures/byref-shadow/main.thor")]
def pt_guard : Files := [("main.thor",include_str "fixtures/byref-guard/main.thor")]
def pt_plus : Files := [("main.thor",include_str "fixtures/byref-plus/main.thor")]
def pt_sub : Files := [("main.thor",include_str "fixtures/byref-sub/main.thor")]
def pt_product : Files := [("main.thor",include_str "fixtures/byref-product/main.thor")]
def pt_explicit : Files := [("main.thor",include_str "fixtures/byref-explicit/main.thor")]
def pt_computed : Files := [("main.thor",include_str "fixtures/byref-computed/main.thor")]
def pt_deferred : Files := [("main.thor",include_str "fixtures/byref-deferred/main.thor")]
def pt_fieldEffect : Files := [("main.thor",include_str "fixtures/byref-fieldEffect/main.thor")]
def pt_branchEffect : Files := [("main.thor",include_str "fixtures/byref-branchEffect/main.thor")]
def pt_hostEffect : Files := [("main.thor",include_str "fixtures/byref-hostEffect/main.thor")]
def pt_mutual : Files := [("main.thor",include_str "fixtures/byref-mutual/main.thor")]
def pt_internal : Files := [("main.thor",include_str "fixtures/byref-internal/main.thor")]
def pt_deferredIter : Files := [("main.thor",include_str "fixtures/byref-deferredIter/main.thor")]
def pt_sliced : Files := [("main.thor",include_str "fixtures/byref-sliced/main.thor")]
def pt_pick : Files := [("main.thor",include_str "fixtures/byref-pick/main.thor")]
def pt_lateIndex : Files := [("main.thor",include_str "fixtures/byref-lateIndex/main.thor")]
def pt_hostPlain : Files := [("main.thor",include_str "fixtures/byref-hostPlain/main.thor")]

theorem pointerPassing :
    Obligations pt_local (printed ["7"]) ∧
    Obligations pt_twice (printed ["8"]) ∧
    Obligations pt_bool (printed ["false"]) ∧
    Obligations pt_pair (printed ["3 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerAliasing :
    Obligations pt_same (printed ["9"]) ∧
    Obligations pt_alias (printed ["9 9"]) ∧
    Obligations pt_via (printed ["12"]) ∧
    Obligations pt_nested (printed ["16"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerPaths :
    Obligations pt_defer (printed ["13"]) ∧
    Obligations pt_element (printed ["[5, 8, 13]"]) ∧
    Obligations pt_field (printed ["7 3"]) ∧
    Obligations pt_slice (printed ["[9, 8, 7]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerEarlier :
    Obligations pt_capture (printed ["3 12"]) ∧
    Obligations pt_indexed (printed ["once","[5, 13, 7]"]) ∧
    Obligations pt_display (printed ["9 4 3 9"]) ∧
    Obligations pt_branch (printed ["5 10"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerRecursive :
    Obligations pt_recur (printed ["5"]) ∧
    Obligations pt_mutual (printed ["6"]) ∧
    Obligations pt_internal (printed ["12"]) ∧
    Obligations pt_nonlocal (printed ["35","2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerPure :
    Obligations pt_sc (printed ["10 17"]) ∧
    Obligations pt_pure (printed ["11"]) ∧
    Obligations pt_host (printed ["11 9"]) ∧
    Obligations pt_indirect (printed ["12"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerLocalCopy :
    Obligations pt_pureLoop (printed ["3 [2, 4]"]) ∧
    Obligations pt_pureArray (printed ["6"]) ∧
    Obligations pt_read (printed ["5"]) ∧
    Obligations pt_guard (printed ["9 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerIterators :
    Obligations pt_iter (printed ["[5, 8, 13]"]) ∧
    Obligations pt_itfixed (printed ["[5, 7, 11]"]) ∧
    Obligations pt_itdynamic (printed ["[2, 2, 2]"]) ∧
    Obligations pt_forwarder (printed ["15"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerHost :
    Obligations pt_localView (printed ["9 12 [4, 5]"]) ∧
    Obligations pt_hostPlain (printed ["7 12"]) ∧
    Obligations pt_hostEffect (printed ["12 12"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerLiterals :
    Obligations pt_temp (printed ["4 8"]) ∧
    Obligations pt_none (printed ["0"]) ∧
    Obligations pt_two (printed ["12"]) ∧
    Obligations pt_marked (printed ["123 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerOrdering :
    Obligations pt_callorder (printed ["1","2","3","4","7"]) ∧
    Obligations pt_named (printed ["4","2","3","1","124"]) ∧
    Obligations pt_tail (printed ["6 [3, 4]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerCompound :
    Obligations pt_shadow (printed ["10"]) ∧
    Obligations pt_plus (printed ["12"]) ∧
    Obligations pt_sub (printed ["6"]) ∧
    Obligations pt_product (printed ["27"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerTargets :
    Obligations pt_computed (printed ["[6, 4] 1"]) ∧
    Obligations pt_lateIndex (printed ["[12, 4] 1"]) ∧
    Obligations pt_fieldEffect (printed ["12"]) ∧
    Obligations pt_explicit (printed ["8"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem pointerControl :
    Obligations pt_deferred (printed ["12"]) ∧
    Obligations pt_deferredIter (printed ["[4, 3, 6]"]) ∧
    Obligations pt_sliced (printed ["[1, 8, 10, 2]"]) ∧
    Obligations pt_pick (printed ["8"]) ∧
    Obligations pt_branchEffect (printed ["6 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
