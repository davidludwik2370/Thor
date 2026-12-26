import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface
open PartC
open Resolved.Core (Expr)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 65000000

-- The number of retained destinations depends only on the discard
-- positions. Skipping all positions never skips the producer.
theorem keptWidth {α : Type} (vs : List α) (mask : List Bool)
    (size : vs.length = mask.length) :
    (keep vs mask).length = (mask.filter (!·)).length := by
  induction vs generalizing mask with
  | nil => cases mask <;> simp_all [keep]
  | cons v vs ih =>
    cases mask with
    | nil => simp at size
    | cons skip rest =>
      have eq := ih rest (Nat.succ.inj size)
      cases skip <;> simp_all [keep]

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def optional_array : Files := [("main.thor",include_str "fixtures/optional-array/main.thor")]
def optional_values : Files := [("main.thor",include_str "fixtures/optional-values/main.thor")]
def optional_through : Files := [("main.thor",include_str "fixtures/optional-through/main.thor")]
def optional_stop : Files := [("main.thor",include_str "fixtures/optional-stop/main.thor")]
def optional_short : Files := [("main.thor",include_str "fixtures/optional-short/main.thor")]
def optional_all : Files := [("main.thor",include_str "fixtures/optional-all/main.thor")]

theorem optionalCommands :
    Obligations optional_array (printed ["6","9"]) ∧
    Obligations optional_values (printed ["true","12","14","false","3","4","3","4","false","5","5","true","12"]) ∧
    Obligations optional_through (printed ["false","false","9","9","false","true","89","true","42","42","true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem optionalExits :
    Obligations optional_stop (printed ["7","14","10"]) ∧
    Obligations optional_short (printed ["1","45","false","2","4","45","true"]) ∧
    Obligations optional_all (printed ["true","false","false","77"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

def optional_failure : Files := [("main.thor","package main\npair :: proc() -> (int, int, bool) { return 3, 4, false }\nmain :: proc() { a,b := pair( ) or_panic }\n")]

theorem optionalTrap :
    Obligations optional_failure
      ⟨[],.trapped ("/p/main.thor",95,111)
        "unexpected failure\n  expression: pair( )\n  procedure: main\n  error: false",Literal.initial⟩ := by
  apply fromFiles (n := 1200) <;> decide +kernel

def badDefault (main : String) :=
  (openMain (outputs "int,int,bool" "return 1,2,false" main)).isSome

theorem optionalFormation :
    badDefault "_,b := pair() or_else (7,8)" = false ∧
    badDefault "a,b := pair() or_else (_,8)" = false ∧
    badDefault "a,b := pair() or_else (7,8,9)" = false ∧
    badDefault "a,b := pair() or_else (7,false)" = false ∧
    badDefault "a,b := pair() or_return" = false ∧
    badDefault "a,b :> pair() or_else (7,8); b = 3" = false ∧
    badDefault "_,b := pair() or_else (_,8)" = true ∧
    (openMain (outputs "int,int" "return 5,6" "x := pair() or_else 9")).isSome = false := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
