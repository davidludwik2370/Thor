import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def vc_grouped : Files := [("main.thor",include_str "fixtures/viewcall-grouped/main.thor")]
def vc_rec : Files := [("main.thor",include_str "fixtures/viewcall-rec/main.thor")]
def vc_peritem : Files := [("main.thor",include_str "fixtures/viewcall-peritem/main.thor")]
def vc_writetwo : Files := [("main.thor",include_str "fixtures/viewcall-writetwo/main.thor")]
def vc_request : Files := [("main.thor",include_str "fixtures/viewcall-request/main.thor")]
def vc_readonly : Files := [("main.thor",include_str "fixtures/viewcall-readonly/main.thor")]
def vc_mixed : Files := [("main.thor",include_str "fixtures/viewcall-mixed/main.thor")]
def vc_named : Files := [("main.thor",include_str "fixtures/viewcall-named/main.thor")]
def vc_split : Files := [("main.thor",include_str "fixtures/viewcall-split/main.thor")]
def vc_alias : Files := [("main.thor",include_str "fixtures/viewcall-alias/main.thor")]
def vc_implicit : Files := [("main.thor",include_str "fixtures/viewcall-implicit/main.thor")]
def vc_skip : Files := [("main.thor",include_str "fixtures/viewcall-skip/main.thor")]
def vc_forwarded : Files := [("main.thor",include_str "fixtures/viewcall-forwarded/main.thor")]

theorem qualifiedViews :
    Obligations vc_grouped (printed ["2 3","[6, 2]"]) ∧
    Obligations vc_readonly (printed ["[5, 6]"]) ∧
    Obligations vc_implicit (printed ["[7, 2]","[5, 6, 7]"]) ∧
    Obligations vc_alias (printed ["[1, 18]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem borrowedResults :
    Obligations vc_peritem (printed ["[6, 7]","[1, 2]"]) ∧
    Obligations vc_writetwo (printed ["[31, 2]","[31, 2]"]) ∧
    Obligations vc_request (printed ["[7, 2]","[41, 7]"]) ∧
    Obligations vc_split (printed ["[33]","[1, 33]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem recursiveAccess :
    Obligations vc_rec (printed ["[6, 2]"]) ∧
    Obligations vc_mixed (printed ["[5, 25, 7]","[25, 2]","[5, 25]"]) ∧
    Obligations vc_named (printed ["[1, 6]"]) ∧
    Obligations vc_forwarded (printed ["[4, 2]","[5, 6, 7]"]) ∧
    Obligations vc_skip (printed ["18","[1, 4]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- These are failures of successful formation. Diagnostic evidence,
-- including an extra compiler error on two inputs, is separate.
theorem viewLimits :
    [fieldChange vc_grouped "both(b[:],lock)" "both(lock,b[:])",
     fieldChange vc_rec "if n <= 1 { return xs[0] }" "if n <= 1 { xs[0] = 3; return xs[0] }",
     fieldChange vc_writetwo "_, two := parts(lock,b[:])" "two, _ := parts(lock,b[:])",
     fieldChange vc_implicit "view :> read_only(a[:])" "view := read_only(a[:])",
     fieldChange vc_named "go(dst=b[:],src=lock)" "go(dst=lock,src=b[:])",
     fieldChange vc_readonly "return data[0]" "data[0] = 8; return data[0]",
     fieldChange vc_forwarded "through(b[:])" "through(lock)",
     fieldChange vc_split "_, tail := get(lock,b[:])" "tail, _ := get(lock,b[:])",
     fieldChange vc_alias "#ro xs: Nums" "#ro xs: int"].all
        (fun fs => (openMain fs).isNone) := by
  decide +kernel

-- Keeping the protected first result is legal when that binding is
-- itself read-only. An update through the original array stays visible.
theorem firstResult :
    execution (fieldChange (fieldChange vc_writetwo "_, two :=" "two, _ :>")
      "two[0] = 31" "a[1] = 31") = some (printed ["[31, 7]","[1, 2]"]) ∧
    execution (fieldChange (fieldChange vc_split "_, tail :=" "tail, _ :>")
      "tail[0] = 33" "a[0] = 33") = some (printed ["[33]","[1, 2]"]) := by
  decide +kernel

theorem viewMutations :
    execution vc_skip = some (printed ["18","[1, 4]"]) ∧
    execution vc_skip ≠ some (printed ["18","18","[1, 4]"]) ∧
    execution vc_mixed = some (printed ["[5, 25, 7]","[25, 2]","[5, 25]"]) ∧
    execution vc_mixed ≠ some (printed ["[5, 25, 7]","[6, 2]","[5, 6]"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
