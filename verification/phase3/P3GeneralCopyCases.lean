import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def cp_right : Files := [("main.thor",include_str "fixtures/copyview-right/main.thor")]
def cp_left : Files := [("main.thor",include_str "fixtures/copyview-left/main.thor")]
def cp_same : Files := [("main.thor",include_str "fixtures/copyview-same/main.thor")]
def cp_empty : Files := [("main.thor",include_str "fixtures/copyview-empty/main.thor")]
def cp_swap : Files := [("main.thor",include_str "fixtures/copyview-swap/main.thor")]
def cp_literal : Files := [("main.thor",include_str "fixtures/copyview-literal/main.thor")]
def cp_blank : Files := [("main.thor",include_str "fixtures/copyview-blank/main.thor")]
def cp_named : Files := [("main.thor",include_str "fixtures/copyview-named/main.thor")]
def cp_alive : Files := [("main.thor",include_str "fixtures/copyview-alive/main.thor")]
def cp_local : Files := [("main.thor",include_str "fixtures/copyview-local/main.thor")]
def cp_cloned : Files := [("main.thor",include_str "fixtures/copyview-cloned/main.thor")]
def cp_scoped : Files := [("main.thor",include_str "fixtures/copyview-scoped/main.thor")]
def cp_nil : Files := [("main.thor",include_str "fixtures/copyview-nil/main.thor")]
def cp_ordered : Files := [("main.thor",include_str "fixtures/copyview-ordered/main.thor")]
def cp_reversed : Files := [("main.thor",include_str "fixtures/copyview-reversed/main.thor")]
def cp_chain : Files := [("main.thor",include_str "fixtures/copyview-chain/main.thor")]
def cp_pure : Files := [("main.thor",include_str "fixtures/copyview-pure/main.thor")]
def cp_shadow : Files := [("main.thor",include_str "fixtures/copyview-shadow/main.thor")]
def cp_later : Files := [("main.thor",include_str "fixtures/copyview-later/main.thor")]
def cp_zero : Files := [("main.thor",include_str "fixtures/copyview-zero/main.thor")]
def cp_over : Files := [("main.thor",include_str "fixtures/copyview-over/main.thor")]
def cp_mod : Files := [("main.thor",include_str "fixtures/copyview-mod/main.thor")]

theorem copyOverlap :
    Obligations cp_left (printed ["[2, 3, 4, 5, 5]","4"]) ∧
    Obligations cp_right (printed ["[1, 1, 2, 3, 4]","4"]) ∧
    Obligations cp_same (printed ["3","[1, 2, 3, 4, 5]"]) ∧
    Obligations cp_over (printed ["3","[1, 2, 2, 3]","[1, 2, 2, 3, 4]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem copyBoundaries :
    Obligations cp_empty (printed ["0","0","[1, 2, 3, 4, 5]"]) ∧
    Obligations cp_nil (printed ["0","0","[]"]) ∧
    Obligations cp_zero (printed ["0","[]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem copyPlacement :
    Obligations cp_swap (printed ["2","[1, 2, 6, 7, 5]","[6, 7, 5]"]) ∧
    Obligations cp_literal (printed ["2","[1, 2, 9, 7, 5]"]) ∧
    Obligations cp_blank (printed ["[1, 1, 2, 3, 4]"]) ∧
    Obligations cp_named (printed ["3","[1, 1, 2, 3, 5]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem copyLifetime :
    Obligations cp_alive (printed ["[3, 3]","[2, 3, 3, 4, 5]"]) ∧
    Obligations cp_local (printed ["[0, 1, 2, 0]","[1, 2, 3, 4, 5]"]) ∧
    Obligations cp_scoped (printed ["[1, 2, 3, 4]","[1, 2, 3, 4, 5]"]) ∧
    Obligations cp_cloned (printed ["[2, 3, 4, 5]","[2, 42, 4, 5]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem copyEffects :
    Obligations cp_ordered (printed ["1","2","4","[1, 1, 2, 3, 4]"]) ∧
    Obligations cp_reversed (printed ["1","2","4","[1, 1, 2, 3, 4]"]) ∧
    Obligations cp_mod (printed ["[2, 3, 49, 5, 5]"]) ∧
    Obligations cp_later (printed ["[42, 2, 42, 2, 5]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem copyPermissions :
    Obligations cp_chain (printed ["[1, 2, 1, 2, 3]"]) ∧
    Obligations cp_pure (printed ["3"]) ∧
    Obligations cp_shadow (printed ["35"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

def requireWritable := fieldChange cp_pure "fn(xs" "fn(#mut xs"

theorem copyQualifiers :
    Obligations requireWritable (printed ["3"]) ∧
    Obligations (fieldChange cp_pure "fn(xs" "fn(#ro xs") (printed ["3"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- These controls assert absence of a positive reading. Diagnostic
-- rejection at the source site is checked independently by the CLI.
theorem copyLimits :
    [fieldChange cp_pure "a[:],xs" "xs,a[:]",
     fieldChange requireWritable "a[:],xs" "xs,a[:]",
     fieldChange requireWritable "a := [5]" "a :> [5]",
     fieldChange cp_chain "send(r,a[2:])" "send(a[2:],r)",
     fieldChange cp_alive "copy(a[:],part)" "copy(part,a[:])",
     fieldChange cp_named "dst=" "src=",
     fieldChange cp_named ",dst=a[1:]" "",
     fieldChange cp_swap "[3]int" "[3]u64",
     fieldChange cp_ordered "show(1,a[1:])" "1"].all
        (fun fs => (openMain fs).isNone) := by
  decide +kernel

theorem copyMutations :
    execution cp_right = some (printed ["[1, 1, 2, 3, 4]","4"]) ∧
    execution cp_right ≠ some (printed ["[1, 1, 1, 1, 1]","4"]) ∧
    execution cp_right ≠ some (printed ["[1, 1, 2, 3, 4]","5"]) ∧
    execution cp_reversed = some (printed ["1","2","4","[1, 1, 2, 3, 4]"]) ∧
    execution cp_reversed ≠ some (printed ["2","1","4","[1, 1, 2, 3, 4]"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
