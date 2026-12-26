import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def rc_alias : Files := [("main.thor",include_str "fixtures/receipt-alias/main.thor")]
def rc_explicit : Files := [("main.thor",include_str "fixtures/receipt-explicit/main.thor")]
def rc_copy : Files := [("main.thor",include_str "fixtures/receipt-copy/main.thor")]
def rc_frozen : Files := [("main.thor",include_str "fixtures/receipt-frozen/main.thor")]

theorem deliveredRows :
    Obligations rc_alias (printed ["id 7 id 7"]) ∧
    Obligations rc_explicit (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_copy (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_frozen (printed ["Box{label = \"id 4\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_forward : Files := [("main.thor",include_str "fixtures/receipt-forward/main.thor")]
def rc_nested : Files := [("main.thor",include_str "fixtures/receipt-nested/main.thor")]
def rc_named : Files := [("main.thor",include_str "fixtures/receipt-named/main.thor")]
def rc_branch : Files := [("main.thor",include_str "fixtures/receipt-branch/main.thor")]

theorem deliveredNesting :
    Obligations rc_forward (printed ["Box{label = \"id 5\"}"]) ∧
    Obligations rc_nested (printed ["Envelope{data = Box{label = \"id 7\"}, id = 7}"]) ∧
    Obligations rc_named (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_branch (printed ["Box{label = \"yes 4\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_pair : Files := [("main.thor",include_str "fixtures/receipt-pair/main.thor")]
def rc_empty : Files := [("main.thor",include_str "fixtures/receipt-empty/main.thor")]
def rc_keyed : Files := [("main.thor",include_str "fixtures/receipt-keyed/main.thor")]
def rc_mixed : Files := [("main.thor",include_str "fixtures/receipt-mixed/main.thor")]

theorem deliveredMembers :
    Obligations rc_pair (printed ["Pair{first = \"a3\", second = \"b3\", count = 3}"]) ∧
    Obligations rc_empty (printed ["Pair{first = \"a3\", second = \"\", count = 3}"]) ∧
    Obligations rc_keyed (printed ["Pair{first = \"one3\", second = \"two3\", count = 3}"]) ∧
    Obligations rc_mixed (printed ["Bag{nums = [2, 0], title = \"len 2\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_proc : Files := [("main.thor",include_str "fixtures/receipt-proc/main.thor")]
def rc_plain : Files := [("main.thor",include_str "fixtures/receipt-plain/main.thor")]
def rc_strlocal : Files := [("main.thor",include_str "fixtures/receipt-strlocal/main.thor")]
def rc_rebind : Files := [("main.thor",include_str "fixtures/receipt-rebind/main.thor")]

theorem deliveredOrigins :
    Obligations rc_proc (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_plain (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_strlocal (printed ["Box{label = \"id 4\"}"]) ∧
    Obligations rc_rebind (printed ["Box{label = \"n=3\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_late : Files := [("main.thor",include_str "fixtures/receipt-late/main.thor")]
def rc_both : Files := [("main.thor",include_str "fixtures/receipt-both/main.thor")]
def rc_slice : Files := [("main.thor",include_str "fixtures/receipt-slice/main.thor")]

theorem deliveredViews :
    Obligations rc_late (printed ["Box{label = \"id 8\"}"]) ∧
    Obligations rc_both (printed ["Bag{nums = [0, 0], title = \"len 2\"}"]) ∧
    Obligations rc_slice (printed ["Row{nums = [4, 0]}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_duo : Files := [("main.thor",include_str "fixtures/receipt-duo/main.thor")]
def rc_duoalias : Files := [("main.thor",include_str "fixtures/receipt-duoalias/main.thor")]
def rc_recur : Files := [("main.thor",include_str "fixtures/receipt-recur/main.thor")]

theorem distinctHeaders :
    Obligations rc_duo (printed ["Pair{first = \"n=3\", second = \"n=3\", count = 3}"]) ∧
    Obligations rc_duoalias (printed ["Pair{first = \"n=3\", second = \"n=3\", count = 3}"]) ∧
    Obligations rc_recur (printed ["Box{label = \"n=1\"}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def rc_tworows : Files := [("main.thor",include_str "fixtures/receipt-tworows/main.thor")]
def rc_localrows : Files := [("main.thor",include_str "fixtures/receipt-localrows/main.thor")]
def rc_nestedrows : Files := [("main.thor",include_str "fixtures/receipt-nestedrows/main.thor")]
def rc_sharerows : Files := [("main.thor",include_str "fixtures/receipt-sharerows/main.thor")]

theorem distinctRows :
    Obligations rc_tworows (printed ["Rows{a = [9, 0], b = [3, 0]}"]) ∧
    Obligations rc_localrows (printed ["Rows{a = [9, 0], b = [0, 0]}"]) ∧
    Obligations rc_nestedrows (printed ["Pair{x = Row{nums = [9, 0]}, y = Row{nums = [0, 0]}}"]) ∧
    Obligations rc_sharerows (printed ["Rows{a = [9, 0], b = [9, 0]}"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
