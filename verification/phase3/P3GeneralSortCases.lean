import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def sorted_example : Files :=
  [("demo.thor",include_str "imports-main.thor"),("selected.thor",include_str "imports-selected.thor")]

theorem selectedExample :
    Obligations sorted_example (printed ["wildcard: [3, 5, 8]","a local variable","selected: [2, 4, 6]"]) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

def ord_normal : Files := [("main.thor",include_str "fixtures/sort-normal/main.thor")]
def ord_direct : Files := [("main.thor",include_str "fixtures/sort-direct/main.thor")]
def ord_again : Files := [("main.thor",include_str "fixtures/sort-again/main.thor")]

theorem sortCopies :
    Obligations ord_normal (printed ["[2, -1, 0, -1] [-1, -1, 0, 4]"]) ∧
    Obligations ord_direct (printed ["[-4, -4, 0, 5]"]) ∧
    Obligations ord_again (printed ["[1, 2, 3] [9, 2, 3]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_empty : Files := [("main.thor",include_str "fixtures/sort-empty/main.thor")]
def ord_masked : Files := [("main.thor",include_str "fixtures/sort-masked/main.thor")]
def ord_sliced : Files := [("main.thor",include_str "fixtures/sort-sliced/main.thor")]

theorem sortViews :
    Obligations ord_empty (printed ["0"]) ∧
    Obligations ord_masked (printed ["0"]) ∧
    Obligations ord_sliced (printed ["[1, 7, 4, 2] [4, 7]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_locked : Files := [("main.thor",include_str "fixtures/sort-locked/main.thor")]
def ord_data : Files := [("main.thor",include_str "fixtures/sort-data/main.thor")]
def ord_caller : Files := [("main.thor",include_str "fixtures/sort-caller/main.thor")]

theorem sortArguments :
    Obligations ord_locked (printed ["[-4, -4, 3, 5]"]) ∧
    Obligations ord_data (printed ["[-1, 0, 2, 7]"]) ∧
    Obligations ord_caller (printed ["[1, 2, 3]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_base : Files := [("main.thor",include_str "fixtures/sort-base/main.thor")]
def ord_prefix : Files := [("main.thor",include_str "fixtures/sort-prefix/main.thor")]
def ord_radix : Files := [("main.thor",include_str "fixtures/sort-radix/main.thor")]

theorem parseRadix :
    Obligations ord_base (printed ["-3 true 2748 true"]) ∧
    Obligations ord_prefix (printed ["66 true 0 false"]) ∧
    Obligations ord_radix (printed ["18 true 143 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_signed : Files := [("main.thor",include_str "fixtures/sort-signed/main.thor")]
def ord_overflow : Files := [("main.thor",include_str "fixtures/sort-overflow/main.thor")]
def ord_digits : Files := [("main.thor",include_str "fixtures/sort-digits/main.thor")]

theorem parseBoundary :
    Obligations ord_signed (printed ["-922337203685477580 false 9223372036854775807 true"]) ∧
    Obligations ord_overflow (printed ["922337203685477580 false -9223372036854775808 true"]) ∧
    Obligations ord_digits (printed ["0 false 1 false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_zero : Files := [("main.thor",include_str "fixtures/sort-zero/main.thor")]
def ord_status : Files := [("main.thor",include_str "fixtures/sort-status/main.thor")]
def ord_underscores : Files := [("main.thor",include_str "fixtures/sort-underscores/main.thor")]

theorem parseSyntax :
    Obligations ord_zero (printed ["0 false 0 false"]) ∧
    Obligations ord_status (printed ["0 false -42 true"]) ∧
    Obligations ord_underscores (printed ["0 false 18 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_opt : Files := [("main.thor",include_str "fixtures/sort-opt/main.thor")]
def ord_namedelse : Files := [("main.thor",include_str "fixtures/sort-namedelse/main.thor")]
def ord_borrow : Files := [("main.thor",include_str "fixtures/sort-borrow/main.thor")]

theorem parseResults :
    Obligations ord_opt (printed ["12 99"]) ∧
    Obligations ord_namedelse (printed ["3 71"]) ∧
    Obligations ord_borrow (printed ["14 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

def ord_named : Files := [("main.thor",include_str "fixtures/sort-named/main.thor")]
def ord_callorder : Files := [("main.thor",include_str "fixtures/sort-callorder/main.thor")]
def ord_alias : Files := [("main.thor",include_str "fixtures/sort-alias/main.thor")]

theorem parseOrder :
    Obligations ord_named (printed ["132 true 12 true"]) ∧
    Obligations ord_callorder (printed ["rad","str","11 true"]) ∧
    Obligations ord_alias (printed ["[-3, 9] true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
