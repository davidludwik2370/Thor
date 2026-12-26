import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def charge_demo : Files := [("demo.thor",include_str "no_alloc.thor")]

theorem effectExample :
    Obligations charge_demo (printed []) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

def charge_local : Files := [("main.thor",include_str "fixtures/effect-local/main.thor")]
def charge_unused : Files := [("main.thor",include_str "fixtures/effect-unused/main.thor")]
def charge_called : Files := [("main.thor",include_str "fixtures/effect-called/main.thor")]

theorem effectSimple :
    Obligations charge_local (printed ["13"]) ∧
    Obligations charge_unused (printed ["21"]) ∧
    Obligations charge_called (printed ["8"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_rec : Files := [("main.thor",include_str "fixtures/effect-rec/main.thor")]
def charge_cycle : Files := [("main.thor",include_str "fixtures/effect-cycle/main.thor")]
def charge_deferred : Files := [("main.thor",include_str "fixtures/effect-deferred/main.thor")]

theorem effectMutual :
    Obligations charge_rec (printed ["4"]) ∧
    Obligations charge_cycle (printed ["2 3"]) ∧
    Obligations charge_deferred (printed ["3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_after : Files := [("main.thor",include_str "fixtures/effect-after/main.thor")]
def charge_view : Files := [("main.thor",include_str "fixtures/effect-view/main.thor")]
def charge_flag : Files := [("main.thor",include_str "fixtures/effect-flag/main.thor")]

theorem effectView :
    Obligations charge_after (printed ["[2, 6]"]) ∧
    Obligations charge_view (printed ["[6]"]) ∧
    Obligations charge_flag (printed ["3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_generic : Files := [("main.thor",include_str "fixtures/effect-generic/main.thor")]
def charge_retained : Files := [("main.thor",include_str "fixtures/effect-retained/main.thor")]
def charge_comptime : Files := [("main.thor",include_str "fixtures/effect-comptime/main.thor")]

theorem effectRetained :
    Obligations charge_generic (printed ["16"]) ∧
    Obligations charge_retained (printed ["6 5"]) ∧
    Obligations charge_comptime (printed ["4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_host : Files := [("main.thor",include_str "fixtures/effect-host/main.thor")]
def charge_static : Files := [("main.thor",include_str "fixtures/effect-static/main.thor")]
def charge_runtime : Files := [("main.thor",include_str "fixtures/effect-runtime/main.thor")]

theorem effectStaged :
    Obligations charge_host (printed ["3"]) ∧
    Obligations charge_static (printed ["3"]) ∧
    Obligations charge_runtime (printed ["3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_nested : Files := [("main.thor",include_str "fixtures/effect-nested/main.thor")]
def charge_indirect : Files := [("main.thor",include_str "fixtures/effect-indirect/main.thor")]
def charge_reporting : Files := [("main.thor",include_str "fixtures/effect-reporting/main.thor")]

theorem effectScope :
    Obligations charge_nested (printed ["5"]) ∧
    Obligations charge_indirect (printed ["42"]) ∧
    Obligations charge_reporting (printed ["5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_defaulted : Files := [("main.thor",include_str "fixtures/effect-defaulted/main.thor")]
def charge_short : Files := [("main.thor",include_str "fixtures/effect-short/main.thor")]
def charge_textlit : Files := [("main.thor",include_str "fixtures/effect-textlit/main.thor")]

theorem effectPorts :
    Obligations charge_defaulted (printed ["4"]) ∧
    Obligations charge_short (printed ["true"]) ∧
    Obligations charge_textlit (printed ["3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_module : Files := [("main.thor",include_str "fixtures/effect-module/main.thor")]
def charge_tags : Files := [("main.thor",include_str "fixtures/effect-tags/main.thor")]
def charge_main : Files := [("main.thor",include_str "fixtures/effect-main/main.thor")]

theorem effectFiles :
    Obligations charge_module (printed []) ∧
    Obligations charge_tags (printed []) ∧
    Obligations charge_main (printed []) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_branch : Files := [("main.thor",include_str "fixtures/effect-branch/main.thor")]
def charge_block : Files := [("main.thor",include_str "fixtures/effect-block/main.thor")]
def charge_usealias : Files := [("main.thor",include_str "fixtures/effect-usealias/main.thor")]

theorem effectControl :
    Obligations charge_branch (printed ["0 2"]) ∧
    Obligations charge_block (printed ["7"]) ∧
    Obligations charge_usealias (printed ["11"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_worker : Files := [("main.thor",include_str "fixtures/effect-worker/main.thor")]
def charge_stable : Files := [("main.thor",include_str "fixtures/effect-stable/main.thor")]
def charge_explicit : Files := [("main.thor",include_str "fixtures/effect-explicit/main.thor")]

theorem effectSlots :
    Obligations charge_worker (printed ["10"]) ∧
    Obligations charge_stable (printed ["6 0"]) ∧
    Obligations charge_explicit (printed ["6 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_swap : Files := [("main.thor",include_str "fixtures/effect-swap/main.thor")]
def charge_alias : Files := [("main.thor",include_str "fixtures/effect-alias/main.thor")]

theorem effectReplace :
    Obligations charge_swap (printed ["6 0"]) ∧
    Obligations charge_alias (printed ["6 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_cross : Files := [("helper.thor",include_str "fixtures/effect-cross/helper.thor"),
   ("main.thor",include_str "fixtures/effect-cross/main.thor")]
def charge_scoped : Files := [("helper.thor",include_str "fixtures/effect-scoped/helper.thor"),
   ("main.thor",include_str "fixtures/effect-scoped/main.thor")]
def charge_omit : Files := [("helper.thor",include_str "fixtures/effect-omit/helper.thor"),
   ("ignored.thor",include_str "fixtures/effect-omit/ignored.thor"),
   ("main.thor",include_str "fixtures/effect-omit/main.thor")]

theorem effectAdjacent :
    Obligations charge_cross (printed ["4"]) ∧
    Obligations charge_scoped (printed ["5"]) ∧
    Obligations charge_omit (printed []) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def charge_fmt : Files := [("main.thor",include_str "fixtures/effect-fmt/main.thor")]
def charge_literal : Files := [("main.thor",include_str "fixtures/effect-literal/main.thor")]
def charge_empty : Files := [("main.thor",include_str "fixtures/effect-empty/main.thor")]
def charge_release : Files := [("main.thor",include_str "fixtures/effect-release/main.thor")]
def charge_dispose : Files := [("main.thor",include_str "fixtures/effect-dispose/main.thor")]
def charge_printarg : Files := [("main.thor",include_str "fixtures/effect-printarg/main.thor")]

theorem effectOutput :
    Obligations charge_fmt (printed ["value 3"]) ∧
    Obligations charge_literal (printed ["[3, 4]"]) ∧
    Obligations charge_empty (printed ["[]"]) ∧
    Obligations charge_printarg (printed ["4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel


theorem effectDisposal :
    Obligations charge_release (printed ["1"]) ∧
    Obligations charge_dispose (printed ["1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def chargeTemp (src : String) : Files := [("main.thor",src)]

theorem effectTemporaries :
    Obligations (chargeTemp (include_str "fixtures/effect-temp-source/main.thor")) (printed ["ok"]) ∧
    Obligations (chargeTemp (include_str "fixtures/effect-temp-later/main.thor")) (printed ["8","3"]) ∧
    Obligations (chargeTemp (include_str "fixtures/effect-temp-zero/main.thor")) (printed ["0"]) ∧
    Obligations (chargeTemp (include_str "fixtures/effect-temp-nested/main.thor")) (printed ["4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
