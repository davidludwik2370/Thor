import P3GeneralBoundsCases

namespace Production.Standard.General.Reference.Surface
open PartC Packages.Replay
set_option autoImplicit false
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

-- Substitution can never change the borrow on an already elaborated
-- input, regardless of how many other parameters get specialized.
theorem preserveProtected (vars : Substitution) :
    replaceBase vars .protectedSlice = some .protectedSlice := by rfl

namespace Tests

def genericBounds : Files := [
  ("helper.thor",include_str "fixtures/migrated/helper.thor"),
  ("main.thor",include_str "fixtures/migrated/main.thor")]

def readsBorrow (body : String) : Files := fieldChange genericBounds "xs[i]" body

theorem sameGenericSource :
    Obligations genericBounds (printed ["42"]) ∧
    Compare.same (Compare.priorReplay genericBounds) (Compare.fresh genericBounds) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,?_⟩ <;> decide +kernel

theorem filePolicyAfterSubstitution :
    justBounds (fieldChange (switchedBounds "" markerText) "i: int" "i: $T")
      ("/p/helper.thor",73,78) ∧
    Compare.fresh (readsBorrow "xs[i]+1") = some (printed ["43"]) := by
  decide +kernel

def throughBorrow (name init : String) : Bool :=
  let start := if name == "xs" then "" else name ++ " :> " ++ init ++ "\n    "
  let read := "return " ++ name ++ "[i]"
  let write := name ++ "[i] = 99\n    "
  let ok := readsBorrow (start ++ read)
  Compare.same (Compare.fresh ok) (some (printed ["42"])) &&
    Compare.same (Compare.priorReplay ok) (Compare.fresh ok) &&
    (openMain (readsBorrow (start ++ write ++ read))).isNone

theorem borrowedDirectAndView :
    throughBorrow "xs" "" ∧ throughBorrow "alias" "xs" ∧ throughBorrow "view" "xs[:]" := by
  decide +kernel

-- The local holding a view may be writable without granting write
-- permission on the input storage. This case needs a richer slot
-- representation. Keep the earlier reader's positive result visible.
theorem mutableHeaderPending :
    let fs := readsBorrow "alias := xs\n    return alias[i]"
    Compare.priorReplay fs = some (printed ["42"]) ∧
    (openMain fs).isSome = false ∧
    (openMain (readsBorrow "alias := xs\n    alias[i] = 99\n    return alias[i]")).isSome = false := by
  decide +kernel

-- Implicit borrowing by a fn and an explicit #ro declaration do
-- not license exactly the same local declarations. Re-check the
-- distinction whenever the header representation becomes richer.
def withPermission (body : String) : Files :=
  fieldChange (readsBorrow body) "fn(xs:" "fn(#ro xs:"

theorem permissionFrontier :
    let rebind := readsBorrow "alias := xs\n    alias = xs[:2]\n    return alias[i]"
    let locked := withPermission "alias :> xs\n    return alias[i]"
    let errors := [withPermission "alias := xs\n    return alias[i]",
      readsBorrow "locked :> xs\n    alias := locked\n    return alias[i]"]
    Compare.fresh rebind = none ∧ Compare.priorReplay rebind = none ∧
    Compare.priorReplay locked = some (printed ["42"]) ∧
    errors.all (fun fs => (openMain fs).isNone && (Compare.priorReplay fs).isNone) := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
