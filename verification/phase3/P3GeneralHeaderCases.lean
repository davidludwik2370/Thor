import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def bundledResults : Files := [("demo.thor",include_str "switch-results.thor")]

theorem switchResultsExample :
    Obligations bundledResults (printed ["Multiple switch results and assignment skipping passed."]) := by
  apply fromFiles (n := 4000) <;> decide +kernel

def mh_header : Files := [("main.thor",include_str "fixtures/header-header/main.thor")]
def mh_single : Files := [("main.thor",include_str "fixtures/header-single/main.thor")]
def mh_unicode : Files := [("main.thor",include_str "fixtures/header-unicode/main.thor")]
def mh_typed : Files := [("main.thor",include_str "fixtures/header-typed/main.thor")]
def mh_field : Files := [("main.thor",include_str "fixtures/header-field/main.thor")]
def mh_emptytext : Files := [("main.thor",include_str "fixtures/header-emptytext/main.thor")]
def mh_longtext : Files := [("main.thor",include_str "fixtures/header-longtext/main.thor")]

theorem stringSlots :
    Obligations mh_header (printed ["0","π! 3","0"]) ∧
    Obligations mh_single (printed ["different x"]) ∧
    Obligations mh_unicode (printed ["💡 α 4 2"]) ∧
    Obligations mh_typed (printed ["after"]) ∧
    Obligations mh_field (printed ["end start"]) ∧
    Obligations mh_emptytext (printed ["0 4"]) ∧
    Obligations mh_longtext (printed ["20 16 0123456789abcdef"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_branch : Files := [("main.thor",include_str "fixtures/header-branch/main.thor")]
def mh_call : Files := [("main.thor",include_str "fixtures/header-call/main.thor")]
def mh_skiptext : Files := [("main.thor",include_str "fixtures/header-skiptext/main.thor")]
def mh_staged : Files := [("main.thor",include_str "fixtures/header-staged/main.thor")]
def mh_readgroup : Files := [("main.thor",include_str "fixtures/header-readgroup/main.thor")]
def mh_conditional : Files := [("main.thor",include_str "fixtures/header-conditional/main.thor")]
def mh_conditionalnames : Files := [("main.thor",include_str "fixtures/header-conditionalnames/main.thor")]

theorem stringSwitches :
    Obligations mh_branch (printed ["8 eight"]) ∧
    Obligations mh_call (printed ["7 seven"]) ∧
    Obligations mh_skiptext (printed ["2 before"]) ∧
    Obligations mh_staged (printed ["3 three"]) ∧
    Obligations mh_readgroup (printed ["beta alpha"]) ∧
    Obligations mh_conditional (printed ["next"]) ∧
    Obligations mh_conditionalnames (printed ["unchanged"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_late : Files := [("main.thor",include_str "fixtures/header-late/main.thor")]
def mh_deferred : Files := [("main.thor",include_str "fixtures/header-deferred/main.thor")]
def mh_live : Files := [("main.thor",include_str "fixtures/header-live/main.thor")]
def mh_replace : Files := [("main.thor",include_str "fixtures/header-replace/main.thor")]
def mh_fresh : Files := [("main.thor",include_str "fixtures/header-fresh/main.thor")]
def mh_rescope : Files := [("main.thor",include_str "fixtures/header-rescope/main.thor")]
def mh_switchnew : Files := [("main.thor",include_str "fixtures/header-switchnew/main.thor")]

theorem stringCleanup :
    Obligations mh_late (printed ["after","after"]) ∧
    Obligations mh_deferred (printed ["pong","pong"]) ∧
    Obligations mh_live (printed ["live 3","later"]) ∧
    Obligations mh_replace (printed ["value 3"]) ∧
    Obligations mh_fresh (printed ["new 2"]) ∧
    Obligations mh_rescope (printed ["two 2"]) ∧
    Obligations mh_switchnew (printed ["item 1"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_alias : Files := [("main.thor",include_str "fixtures/header-alias/main.thor")]
def mh_moves : Files := [("main.thor",include_str "fixtures/header-moves/main.thor")]
def mh_duo : Files := [("main.thor",include_str "fixtures/header-duo/main.thor")]
def mh_defswap : Files := [("main.thor",include_str "fixtures/header-defswap/main.thor")]
def mh_reshuffle : Files := [("main.thor",include_str "fixtures/header-reshuffle/main.thor")]
def mh_firsteach : Files := [("main.thor",include_str "fixtures/header-firsteach/main.thor")]

theorem sharedStrings :
    Obligations mh_alias (printed ["new owned 1"]) ∧
    Obligations mh_moves (printed ["new 2 old 1"]) ∧
    Obligations mh_duo (printed ["b 2 a 1"]) ∧
    Obligations mh_defswap (printed ["two 2 one 1"]) ∧
    Obligations mh_reshuffle (printed ["two 2 one 1"]) ∧
    Obligations mh_firsteach (printed ["first 7 second 9"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_named : Files := [("main.thor",include_str "fixtures/header-named/main.thor")]
def mh_both : Files := [("main.thor",include_str "fixtures/header-both/main.thor")]
def mh_pgroup : Files := [("main.thor",include_str "fixtures/header-pgroup/main.thor")]
def mh_fexplicit : Files := [("main.thor",include_str "fixtures/header-fexplicit/main.thor")]
def mh_retained : Files := [("main.thor",include_str "fixtures/header-retained/main.thor")]
def mh_keptpair : Files := [("main.thor",include_str "fixtures/header-keptpair/main.thor")]
def mh_keptchoice : Files := [("main.thor",include_str "fixtures/header-keptchoice/main.thor")]

theorem textPacks :
    Obligations mh_named (printed ["3 three"]) ∧
    Obligations mh_both (printed ["left 2 right 3"]) ∧
    Obligations mh_pgroup (printed ["n 1 m 2"]) ∧
    Obligations mh_fexplicit (printed ["a 1 b 2"]) ∧
    Obligations mh_retained (printed ["number 8"]) ∧
    Obligations mh_keptpair (printed ["value 2 2"]) ∧
    Obligations mh_keptchoice (printed ["next 3 3"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_keep : Files := [("main.thor",include_str "fixtures/header-keep/main.thor")]
def mh_blank : Files := [("main.thor",include_str "fixtures/header-blank/main.thor")]
def mh_front : Files := [("main.thor",include_str "fixtures/header-front/main.thor")]
def mh_swapblank : Files := [("main.thor",include_str "fixtures/header-swapblank/main.thor")]
def mh_fblank : Files := [("main.thor",include_str "fixtures/header-fblank/main.thor")]
def mh_sblank : Files := [("main.thor",include_str "fixtures/header-sblank/main.thor")]
def mh_immutable : Files := [("main.thor",include_str "fixtures/header-immutable/main.thor")]
def mh_unselected : Files := [("main.thor",include_str "fixtures/header-unselected/main.thor")]

theorem blankResults :
    Obligations mh_keep (printed ["number 8"]) ∧
    Obligations mh_blank (printed ["1"]) ∧
    Obligations mh_front (printed ["4"]) ∧
    Obligations mh_swapblank (printed ["second"]) ∧
    Obligations mh_fblank (printed ["5"]) ∧
    Obligations mh_sblank (printed ["text 7"]) ∧
    Obligations mh_immutable (printed ["text 7"]) ∧
    Obligations mh_unselected (printed ["1"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_discards : Files := [("main.thor",include_str "fixtures/header-discards/main.thor")]
def mh_blankalone : Files := [("main.thor",include_str "fixtures/header-blankalone/main.thor")]
def mh_blankstore : Files := [("main.thor",include_str "fixtures/header-blankstore/main.thor")]
def mh_static : Files := [("main.thor",include_str "fixtures/header-static/main.thor")]
def mh_paren : Files := [("main.thor",include_str "fixtures/header-paren/main.thor")]
def mh_stageset : Files := [("main.thor",include_str "fixtures/header-stageset/main.thor")]

theorem blankExpressions :
    Obligations mh_discards (printed ["4"]) ∧
    Obligations mh_blankalone (printed ["7"]) ∧
    Obligations mh_blankstore (printed ["7"]) ∧
    Obligations mh_static (printed ["10"]) ∧
    Obligations mh_paren (printed ["5"]) ∧
    Obligations mh_stageset (printed ["2"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_borrow : Files := [("main.thor",include_str "fixtures/header-borrow/main.thor")]
def mh_select : Files := [("main.thor",include_str "fixtures/header-select/main.thor")]
def mh_tern : Files := [("main.thor",include_str "fixtures/header-tern/main.thor")]
def mh_whenborrow : Files := [("main.thor",include_str "fixtures/header-whenborrow/main.thor")]
def mh_deep : Files := [("main.thor",include_str "fixtures/header-deep/main.thor")]
def mh_keypass : Files := [("main.thor",include_str "fixtures/header-keypass/main.thor")]
def mh_keynest : Files := [("main.thor",include_str "fixtures/header-keynest/main.thor")]

theorem blankChoices :
    Obligations mh_borrow (printed ["7 named 6"]) ∧
    Obligations mh_select (printed ["6 kept 7"]) ∧
    Obligations mh_tern (printed ["6 kept 7"]) ∧
    Obligations mh_whenborrow (printed ["kept 3 4"]) ∧
    Obligations mh_deep (printed ["6 kept 7"]) ∧
    Obligations mh_keypass (printed ["3 2"]) ∧
    Obligations mh_keynest (printed ["3 2"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_set : Files := [("main.thor",include_str "fixtures/header-set/main.thor")]
def mh_empty : Files := [("main.thor",include_str "fixtures/header-empty/main.thor")]
def mh_aliasset : Files := [("main.thor",include_str "fixtures/header-aliasset/main.thor")]
def mh_setkeep : Files := [("main.thor",include_str "fixtures/header-setkeep/main.thor")]
def mh_setmask : Files := [("main.thor",include_str "fixtures/header-setmask/main.thor")]
def mh_keyscope : Files := [("main.thor",include_str "fixtures/header-keyscope/main.thor")]
def mh_keyimm : Files := [("main.thor",include_str "fixtures/header-keyimm/main.thor")]

theorem setLiterals :
    Obligations mh_set (printed ["3 true true"]) ∧
    Obligations mh_empty (printed ["0 false"]) ∧
    Obligations mh_aliasset (printed ["4 true"]) ∧
    Obligations mh_setkeep (printed ["2 true"]) ∧
    Obligations mh_setmask (printed ["3 2"]) ∧
    Obligations mh_keyscope (printed ["2 true"]) ∧
    Obligations mh_keyimm (printed ["2 true"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def mh_twice : Files := [("main.thor",include_str "fixtures/header-twice/main.thor")]
def mh_testonce : Files := [("main.thor",include_str "fixtures/header-testonce/main.thor")]
def mh_order : Files := [("main.thor",include_str "fixtures/header-order/main.thor")]
def mh_switchcounter : Files := [("main.thor",include_str "fixtures/header-switchcounter/main.thor")]
def mh_retired : Files := [("main.thor",include_str "fixtures/header-retired/main.thor")]

theorem discardOrder :
    Obligations mh_twice (printed ["2 4"]) ∧
    Obligations mh_testonce (printed ["3 3"]) ∧
    Obligations mh_order (printed ["2 2 true true"]) ∧
    Obligations mh_switchcounter (printed ["id 4 4"]) ∧
    Obligations mh_retired (printed ["2 4 4"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
