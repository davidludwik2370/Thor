import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def label_demo : Files := [("demo.thor",include_str "switch_comparisons.thor")]

theorem textExample :
    Obligations label_demo (printed ["-5 negative","0 zero through ten","10 zero through ten","12 above ten, except twenty","20 twenty","large","matched"]) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

def label_simple : Files := [("main.thor",include_str "fixtures/label-simple/main.thor")]
def label_formatted : Files := [("main.thor",include_str "fixtures/label-formatted/main.thor")]
def label_empty : Files := [("main.thor",include_str "fixtures/label-empty/main.thor")]

theorem textConstruction :
    Obligations label_simple (printed ["n=3"]) ∧
    Obligations label_formatted (printed ["|cat|"]) ∧
    Obligations label_empty (printed ["0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_mix : Files := [("main.thor",include_str "fixtures/label-mix/main.thor")]
def label_alter : Files := [("main.thor",include_str "fixtures/label-alter/main.thor")]
def label_cased : Files := [("main.thor",include_str "fixtures/label-cased/main.thor")]

theorem textArms :
    Obligations label_mix (printed ["0"]) ∧
    Obligations label_alter (printed ["bcat"]) ∧
    Obligations label_cased (printed ["2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_branch : Files := [("main.thor",include_str "fixtures/label-branch/main.thor")]
def label_post : Files := [("main.thor",include_str "fixtures/label-post/main.thor")]
def label_constarm : Files := [("main.thor",include_str "fixtures/label-constarm/main.thor")]

theorem textBranch :
    Obligations label_branch (printed ["pos.1 neg.-1"]) ∧
    Obligations label_post (printed ["ok:cat"]) ∧
    Obligations label_constarm (printed ["static 3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_sw : Files := [("main.thor",include_str "fixtures/label-sw/main.thor")]
def label_nested : Files := [("main.thor",include_str "fixtures/label-nested/main.thor")]
def label_iteration : Files := [("main.thor",include_str "fixtures/label-iteration/main.thor")]

theorem textSwitch :
    Obligations label_sw (printed ["-1 negative","2 low 2","20 other 20"]) ∧
    Obligations label_nested (printed ["-1 negative","2 pair","20 other 20"]) ∧
    Obligations label_iteration (printed ["1","2","3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_named : Files := [("main.thor",include_str "fixtures/label-named/main.thor")]
def label_typed : Files := [("main.thor",include_str "fixtures/label-typed/main.thor")]
def label_alias : Files := [("main.thor",include_str "fixtures/label-alias/main.thor")]

theorem textTransfers :
    Obligations label_named (printed ["item 4"]) ∧
    Obligations label_typed (printed ["v3"]) ∧
    Obligations label_alias (printed ["item 4"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_forward : Files := [("main.thor",include_str "fixtures/label-forward/main.thor")]
def label_chain : Files := [("main.thor",include_str "fixtures/label-chain/main.thor")]
def label_repeat : Files := [("main.thor",include_str "fixtures/label-repeat/main.thor")]

theorem textForwarding :
    Obligations label_forward (printed ["item 1"]) ∧
    Obligations label_chain (printed ["ok 7"]) ∧
    Obligations label_repeat (printed ["end"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_paid : Files := [("main.thor",include_str "fixtures/label-paid/main.thor")]
def label_cleanup : Files := [("main.thor",include_str "fixtures/label-cleanup/main.thor")]
def label_deferred : Files := [("main.thor",include_str "fixtures/label-deferred/main.thor")]

theorem textReleases :
    Obligations label_paid (printed ["7"]) ∧
    Obligations label_cleanup (printed ["len=2"]) ∧
    Obligations label_deferred (printed ["(item 2)"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_early : Files := [("main.thor",include_str "fixtures/label-early/main.thor")]
def label_proc : Files := [("main.thor",include_str "fixtures/label-proc/main.thor")]
def label_checked : Files := [("main.thor",include_str "fixtures/label-checked/main.thor")]

theorem textOwners :
    Obligations label_early (printed ["(item 1) [item -1]"]) ∧
    Obligations label_proc (printed ["1"]) ∧
    Obligations label_checked (printed ["n=3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_clone : Files := [("main.thor",include_str "fixtures/label-clone/main.thor")]
def label_blank : Files := [("main.thor",include_str "fixtures/label-blank/main.thor")]
def label_copy : Files := [("main.thor",include_str "fixtures/label-copy/main.thor")]

theorem textCopied :
    Obligations label_clone (printed ["abc"]) ∧
    Obligations label_blank (printed ["0"]) ∧
    Obligations label_copy (printed ["(abc)"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_calls : Files := [("main.thor",include_str "fixtures/label-calls/main.thor")]
def label_capture2 : Files := [("main.thor",include_str "fixtures/label-capture2/main.thor")]
def label_multi : Files := [("main.thor",include_str "fixtures/label-multi/main.thor")]

theorem textArguments :
    Obligations label_calls (printed ["|abc|"]) ∧
    Obligations label_capture2 (printed ["|q=13|"]) ∧
    Obligations label_multi (printed ["left right"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_raw : Files := [("main.thor",include_str "fixtures/label-raw/main.thor")]
def label_capture : Files := [("main.thor",include_str "fixtures/label-capture/main.thor")]
def label_stage : Files := [("main.thor",include_str "fixtures/label-stage/main.thor")]

theorem textFormats :
    Obligations label_raw (printed ["v3"]) ∧
    Obligations label_capture (printed ["|cat|"]) ∧
    Obligations label_stage (printed ["v3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_hostselect : Files := [("main.thor",include_str "fixtures/label-hostselect/main.thor")]
def label_hostlocal : Files := [("main.thor",include_str "fixtures/label-hostlocal/main.thor")]
def label_hostclone : Files := [("main.thor",include_str "fixtures/label-hostclone/main.thor")]

theorem textHost :
    Obligations label_hostselect (printed ["other 20 negative"]) ∧
    Obligations label_hostlocal (printed ["n=3"]) ∧
    Obligations label_hostclone (printed ["abc"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def label_payboth : Files := [("main.thor",include_str "fixtures/label-payboth/main.thor")]
def label_payother : Files := [("main.thor",include_str "fixtures/label-payother/main.thor")]
def label_payindirect : Files := [("main.thor",include_str "fixtures/label-payindirect/main.thor")]
def label_paymulti : Files := [("main.thor",include_str "fixtures/label-paymulti/main.thor")]

theorem textPaidArms :
    Obligations label_payboth (printed ["ok"]) ∧
    Obligations label_payother (printed ["ok"]) ∧
    Obligations label_payindirect (printed ["ok"]) ∧
    Obligations label_paymulti (printed ["ok"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
