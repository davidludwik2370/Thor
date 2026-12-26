import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def an_flag : Files := [("main.thor",include_str "fixtures/notice-flag/main.thor")]
def an_ignored : Files := [("main.thor",include_str "fixtures/notice-ignored/main.thor")]
def an_both : Files := [("main.thor",include_str "fixtures/notice-both/main.thor")]
def an_retained : Files := [("main.thor",include_str "fixtures/notice-retained/main.thor")]
def an_guarded : Files := [("main.thor",include_str "fixtures/notice-guarded/main.thor")]

theorem noticeImports :
    Obligations an_flag (printed ["3"]) ∧
    Obligations an_ignored (printed ["7"]) ∧
    Obligations an_both (printed ["8"]) ∧
    Obligations an_retained (printed ["8"]) ∧
    Obligations an_guarded (printed ["vacant"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_advice : Files := [("main.thor",include_str "fixtures/notice-advice/main.thor")]
def an_legacy : Files := [("main.thor",include_str "fixtures/notice-legacy/main.thor")]
def an_muted : Files := [("main.thor",include_str "fixtures/notice-muted/main.thor")]
def an_meta : Files := [("main.thor",include_str "fixtures/notice-meta/main.thor")]
def an_label : Files := [("main.thor",include_str "fixtures/notice-label/main.thor")]
def an_watched : Files := [("main.thor",include_str "fixtures/notice-watched/main.thor")]

theorem noticeAdvice :
    Obligations an_advice (printed ["7"]) ∧
    Obligations an_legacy (printed ["6"]) ∧
    Obligations an_muted (printed ["3"]) ∧
    Obligations an_meta (printed ["1"]) ∧
    Obligations an_label (printed ["3"]) ∧
    Obligations an_watched (printed ["3"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_group : Files := [("main.thor",include_str "fixtures/notice-group/main.thor")]
def an_mixed : Files := [("main.thor",include_str "fixtures/notice-mixed/main.thor")]
def an_joined : Files := [("main.thor",include_str "fixtures/notice-joined/main.thor")]
def an_bare : Files := [("main.thor",include_str "fixtures/notice-bare/main.thor")]
def an_localproc : Files := [("main.thor",include_str "fixtures/notice-localproc/main.thor")]
def an_constlocal : Files := [("main.thor",include_str "fixtures/notice-constlocal/main.thor")]
def an_none : Files := [("main.thor",include_str "fixtures/notice-none/main.thor")]

theorem noticeBindings :
    Obligations an_group (printed ["9"]) ∧
    Obligations an_mixed (printed ["9"]) ∧
    Obligations an_joined (printed ["3"]) ∧
    Obligations an_bare (printed ["2"]) ∧
    Obligations an_localproc (printed ["2"]) ∧
    Obligations an_constlocal (printed ["6"]) ∧
    Obligations an_none (printed ["5"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_effect : Files := [("main.thor",include_str "fixtures/notice-effect/main.thor")]
def an_order : Files := [("main.thor",include_str "fixtures/notice-order/main.thor")]
def an_automatic : Files := [("main.thor",include_str "fixtures/notice-automatic/main.thor")]
def an_slot : Files := [("main.thor",include_str "fixtures/notice-slot/main.thor")]
def an_inside : Files := [("main.thor",include_str "fixtures/notice-inside/main.thor")]

theorem noticeEffects :
    Obligations an_effect (printed ["hello","bye"]) ∧
    Obligations an_order (printed ["2"]) ∧
    Obligations an_automatic (printed ["5"]) ∧
    Obligations an_slot (printed ["stale"]) ∧
    Obligations an_inside (printed ["9"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_shadow : Files := [("main.thor",include_str "fixtures/notice-shadow/main.thor")]
def an_shadowouter : Files := [("main.thor",include_str "fixtures/notice-shadowouter/main.thor")]
def an_stage : Files := [("main.thor",include_str "fixtures/notice-stage/main.thor")]
def an_cond : Files := [("main.thor",include_str "fixtures/notice-cond/main.thor")]
def an_select : Files := [("main.thor",include_str "fixtures/notice-select/main.thor")]
def an_block : Files := [("main.thor",include_str "fixtures/notice-block/main.thor")]

theorem noticeBranches :
    Obligations an_shadow (printed ["2","3"]) ∧
    Obligations an_shadowouter (printed ["8"]) ∧
    Obligations an_stage (printed ["ok"]) ∧
    Obligations an_cond (printed ["3"]) ∧
    Obligations an_select (printed ["7"]) ∧
    Obligations an_block (printed ["1"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_scnested : Files := [("main.thor",include_str "fixtures/notice-scnested/main.thor")]
def an_scswap : Files := [("main.thor",include_str "fixtures/notice-scswap/main.thor")]
def an_scforward : Files := [("main.thor",include_str "fixtures/notice-scforward/main.thor")]
def an_scslot : Files := [("main.thor",include_str "fixtures/notice-scslot/main.thor")]
def an_scimmutable : Files := [("main.thor",include_str "fixtures/notice-scimmutable/main.thor")]

theorem scopeInitialization :
    Obligations an_scnested (printed ["3","4","1"]) ∧
    Obligations an_scswap (printed ["3 2","2 3"]) ∧
    Obligations an_scforward (printed ["9"]) ∧
    Obligations an_scslot (printed ["2","12"]) ∧
    Obligations an_scimmutable (printed ["6","2"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def an_scloop : Files := [("main.thor",include_str "fixtures/notice-scloop/main.thor")]
def an_sccaseinner : Files := [("main.thor",include_str "fixtures/notice-sccaseinner/main.thor")]
def an_scdefer : Files := [("main.thor",include_str "fixtures/notice-scdefer/main.thor")]
def an_scmasking : Files := [("main.thor",include_str "fixtures/notice-scmasking/main.thor")]
def an_sclocked : Files := [("main.thor",include_str "fixtures/notice-sclocked/main.thor")]

theorem scopeRestoration :
    Obligations an_scloop (printed ["1","2","3"]) ∧
    Obligations an_sccaseinner (printed ["7","6"]) ∧
    Obligations an_scdefer (printed ["4","1"]) ∧
    Obligations an_scmasking (printed ["4","2"]) ∧
    Obligations an_sclocked (printed ["4","1"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
