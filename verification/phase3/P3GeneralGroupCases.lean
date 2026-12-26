import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def sw_pair : Files := [("main.thor",include_str "fixtures/static-pair/main.thor")]
def sw_active : Files := [("main.thor",include_str "fixtures/static-active/main.thor")]
def sw_three : Files := [("main.thor",include_str "fixtures/static-three/main.thor")]
def sw_cond : Files := [("main.thor",include_str "fixtures/static-cond/main.thor")]
def sw_calc : Files := [("main.thor",include_str "fixtures/static-calc/main.thor")]
def sw_label : Files := [("main.thor",include_str "fixtures/static-label/main.thor")]

def sw_siblings : Files := [
  ("main.thor",include_str "fixtures/static-siblings/main.thor"),
  ("members.thor",include_str "fixtures/static-siblings/members.thor"),
  ("seed.thor",include_str "fixtures/static-siblings/seed.thor")]

-- Directory enumeration is arbitrary. Ordinary commands select files
-- in sorted order. Separately check that resolving the same files in
-- any of their six orders still yields the same answer.
theorem staticSiblings :
    Obligations sw_siblings (printed ["7 8 6 21"]) ∧
    Obligations sw_siblings.reverse (printed ["7 8 6 21"]) ∧
    Obligations (sw_siblings.rotateLeft 1) (printed ["7 8 6 21"]) ∧
    Obligations (sw_siblings.rotateLeft 2) (printed ["7 8 6 21"]) ∧
    Obligations (sw_siblings.reverse.rotateLeft 1) (printed ["7 8 6 21"]) ∧
    Obligations (sw_siblings.reverse.rotateLeft 2) (printed ["7 8 6 21"]) ∧
    [sw_siblings,sw_siblings.reverse,sw_siblings.rotateLeft 1,sw_siblings.rotateLeft 2,
     sw_siblings.reverse.rotateLeft 1,sw_siblings.reverse.rotateLeft 2].all
      (fun fs => decide (confirm api requested host (input fs .build) 4800 =
        some (printed ["7 8 6 21"]))) := by
  have check : confirm api requested host (input sw_siblings .build) 4800 =
      some (printed ["7 8 6 21"]) := by decide +kernel
  have listing (fs : Files) (loadedAll : modes.all fun a => decide
      (ThorShipReads.run (Physical.effective (ask fs a))
        (Origins.prepare host (Origins.request (ask fs a))) = some (input sw_siblings a))) :
      Obligations fs (printed ["7 8 6 21"]) := by
    intro a ok rest
    have entry : Production.Scope.Entry Reviewed.Tests.installed host
        (ask fs a) (input sw_siblings a) :=
      ⟨of_decide_eq_true (List.all_eq_true.mp loadedAll _ ok),store _ _,
        by simp [input,sw_siblings],trivial⟩
    have canon : Reviewed.canonical (input sw_siblings a) = input sw_siblings .build := by
      simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
      rcases ok with rfl|rfl|rfl <;> rfl
    rw [← canon] at check
    obtain ⟨_,_,same,witness,safe⟩ := duties entry check rest
    exact ⟨_,same,witness,safe⟩
  refine ⟨listing _ ?_,listing _ ?_,listing _ ?_,listing _ ?_,listing _ ?_,listing _ ?_,?_⟩ <;>
    decide +kernel

theorem staticSelection :
    Obligations sw_pair (printed ["7 seven"]) ∧
    Obligations sw_active (printed ["2 true"]) ∧
    Obligations sw_three (printed ["4 i true"]) ∧
    Obligations sw_cond (printed ["5 6"]) ∧
    Obligations sw_calc (printed ["30 11"]) ∧
    Obligations sw_label (printed ["4 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_unselected : Files := [("main.thor",include_str "fixtures/static-unselected/main.thor")]
def sw_simple : Files := [("main.thor",include_str "fixtures/static-simple/main.thor")]
def sw_third : Files := [("main.thor",include_str "fixtures/static-third/main.thor")]
def sw_wrapped : Files := [("main.thor",include_str "fixtures/static-wrapped/main.thor")]
def sw_mixed : Files := [("main.thor",include_str "fixtures/static-mixed/main.thor")]
def sw_typecase : Files := [("main.thor",include_str "fixtures/static-typecase/main.thor")]

theorem staticArity :
    Obligations sw_unselected (printed ["4 5"]) ∧
    Obligations sw_simple (printed ["3 4"]) ∧
    Obligations sw_third (printed ["1 2"]) ∧
    Obligations sw_wrapped (printed ["1 2"]) ∧
    Obligations sw_mixed (printed ["3 8"]) ∧
    Obligations sw_typecase (printed ["4 5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_plainforward : Files := [("main.thor",include_str "fixtures/static-plainforward/main.thor")]
def sw_plain : Files := [("main.thor",include_str "fixtures/static-plain/main.thor")]
def sw_self : Files := [("main.thor",include_str "fixtures/static-self/main.thor")]
def sw_reverse : Files := [("main.thor",include_str "fixtures/static-reverse/main.thor")]
def sw_depends : Files := [("main.thor",include_str "fixtures/static-depends/main.thor")]
def sw_external : Files := [("main.thor",include_str "fixtures/static-external/main.thor")]

theorem staticDependencies :
    Obligations sw_plainforward (printed ["5 5"]) ∧
    Obligations sw_plain (printed ["5 5"]) ∧
    Obligations sw_self (printed ["5 5"]) ∧
    Obligations sw_reverse (printed ["5 5"]) ∧
    Obligations sw_depends (printed ["8 5"]) ∧
    Obligations sw_external (printed ["5 7"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_after : Files := [("main.thor",include_str "fixtures/static-after/main.thor")]
def sw_forward : Files := [("main.thor",include_str "fixtures/static-forward/main.thor")]
def sw_chain : Files := [("main.thor",include_str "fixtures/static-chain/main.thor")]
def sw_chained : Files := [("main.thor",include_str "fixtures/static-chained/main.thor")]
def sw_staged : Files := [("main.thor",include_str "fixtures/static-staged/main.thor")]
def sw_declared : Files := [("main.thor",include_str "fixtures/static-declared/main.thor")]

theorem staticClosure :
    Obligations sw_after (printed ["5 6 11"]) ∧
    Obligations sw_forward (printed ["1 value"]) ∧
    Obligations sw_chain (printed ["15 7 8 6 36"]) ∧
    Obligations sw_chained (printed ["7 9 2 3"]) ∧
    Obligations sw_staged (printed ["19 1"]) ∧
    Obligations sw_declared (printed ["3 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_local : Files := [("main.thor",include_str "fixtures/static-local/main.thor")]
def sw_localref : Files := [("main.thor",include_str "fixtures/static-localref/main.thor")]
def sw_order : Files := [("main.thor",include_str "fixtures/static-order/main.thor")]
def sw_localshadow : Files := [("main.thor",include_str "fixtures/static-localshadow/main.thor")]
def sw_localforward : Files := [("main.thor",include_str "fixtures/static-localforward/main.thor")]
def sw_lshadow : Files := [("main.thor",include_str "fixtures/static-lshadow/main.thor")]

theorem staticLocals :
    Obligations sw_local (printed ["3 three"]) ∧
    Obligations sw_localref (printed ["8 7"]) ∧
    Obligations sw_order (printed ["3 4"]) ∧
    Obligations sw_localshadow (printed ["4 4"]) ∧
    Obligations sw_localforward (printed ["17 9 8"]) ∧
    Obligations sw_lshadow (printed ["7 7"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_bothblank : Files := [("main.thor",include_str "fixtures/static-bothblank/main.thor")]
def sw_pkgblank : Files := [("main.thor",include_str "fixtures/static-pkgblank/main.thor")]
def sw_localblank : Files := [("main.thor",include_str "fixtures/static-localblank/main.thor")]
def sw_dropped : Files := [("main.thor",include_str "fixtures/static-dropped/main.thor")]
def sw_mask : Files := [("main.thor",include_str "fixtures/static-mask/main.thor")]
def sw_maskass : Files := [("main.thor",include_str "fixtures/static-maskass/main.thor")]

theorem staticMasks :
    Obligations sw_bothblank (printed ["9"]) ∧
    Obligations sw_pkgblank (printed ["9"]) ∧
    Obligations sw_localblank (printed ["9"]) ∧
    Obligations sw_dropped (printed ["18 9"]) ∧
    Obligations sw_mask (printed ["7"]) ∧
    Obligations sw_maskass (printed ["7"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_returns : Files := [("main.thor",include_str "fixtures/static-returns/main.thor")]
def sw_packs : Files := [("main.thor",include_str "fixtures/static-packs/main.thor")]
def sw_effects : Files := [("main.thor",include_str "fixtures/static-effects/main.thor")]
def sw_field : Files := [("main.thor",include_str "fixtures/static-field/main.thor")]
def sw_swap : Files := [("main.thor",include_str "fixtures/static-swap/main.thor")]
def sw_reassign : Files := [("main.thor",include_str "fixtures/static-reassign/main.thor")]

theorem staticResults :
    Obligations sw_returns (printed ["7 yes"]) ∧
    Obligations sw_packs (printed ["7 yes"]) ∧
    Obligations sw_effects (printed ["1 3 3"]) ∧
    Obligations sw_field (printed ["b"]) ∧
    Obligations sw_swap (printed ["2 1"]) ∧
    Obligations sw_reassign (printed ["4 3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_visit : Files := [("main.thor",include_str "fixtures/static-visit/main.thor")]
def sw_mark : Files := [("main.thor",include_str "fixtures/static-mark/main.thor")]
def sw_double : Files := [("main.thor",include_str "fixtures/static-double/main.thor")]
def sw_each : Files := [("main.thor",include_str "fixtures/static-each/main.thor")]
def sw_skip : Files := [("main.thor",include_str "fixtures/static-skip/main.thor")]
def sw_outer : Files := [("main.thor",include_str "fixtures/static-outer/main.thor")]

theorem staticPlaces :
    Obligations sw_visit (printed ["[1, 2] 1"]) ∧
    Obligations sw_mark (printed ["[3, 2] 1"]) ∧
    Obligations sw_double (printed ["[1, 2] 2"]) ∧
    Obligations sw_each (printed ["[8, 9] 2"]) ∧
    Obligations sw_skip (printed ["1 2"]) ∧
    Obligations sw_outer (printed ["3 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def sw_returnpack : Files := [("main.thor",include_str "fixtures/static-returnpack/main.thor")]
def sw_before : Files := [("main.thor",include_str "fixtures/static-before/main.thor")]
def sw_contextless : Files := [("main.thor",include_str "fixtures/static-contextless/main.thor")]
def sw_nestedstop : Files := [("main.thor",include_str "fixtures/static-nestedstop/main.thor")]
def sw_shadowed : Files := [("main.thor",include_str "fixtures/static-shadowed/main.thor")]
def sw_capture : Files := [("main.thor",include_str "fixtures/static-capture/main.thor")]
def sw_stopskip : Files := [("main.thor",include_str "fixtures/static-stopskip/main.thor")]
def sw_stopfirst : Files := [("main.thor",include_str "fixtures/static-stopfirst/main.thor")]
def sw_lastarm : Files := [("main.thor",include_str "fixtures/static-lastarm/main.thor")]
def sw_defaultarm : Files := [("main.thor",include_str "fixtures/static-defaultarm/main.thor")]
def sw_oncearm : Files := [("main.thor",include_str "fixtures/static-oncearm/main.thor")]
def sw_armdefer : Files := [("main.thor",include_str "fixtures/static-armdefer/main.thor")]
def sw_integerarm : Files := [("main.thor",include_str "fixtures/static-integerarm/main.thor")]

theorem stoppingResults :
    Obligations sw_returnpack (printed ["7 ok"]) ∧
    Obligations sw_before (printed ["5"]) ∧
    Obligations sw_contextless (printed ["12"]) ∧
    Obligations sw_nestedstop (printed ["3"]) ∧
    Obligations sw_shadowed (printed ["7"]) ∧
    Obligations sw_defaultarm (printed ["7"]) ∧
    Obligations sw_stopfirst (printed ["3 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem stoppingAssignments :
    Obligations sw_capture (printed ["[5, 4] 1"]) ∧
    Obligations sw_stopskip (printed ["3"]) ∧
    Obligations sw_lastarm (printed ["7"]) ∧
    Obligations sw_oncearm (printed ["2 3 3"]) ∧
    Obligations sw_armdefer (printed ["6","9"]) ∧
    Obligations sw_integerarm (printed ["8 11"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
