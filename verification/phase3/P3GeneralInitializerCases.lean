import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

theorem initializationStable (hs : Table) (rows : List Demand) (n m : Nat)
    (a : rows.length ≤ n) (b : rows.length ≤ m) :
    initializePackage n hs rows = initializePackage m hs rows := by
  induction n generalizing hs rows m with
  | zero =>
    have h : rows = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)
    subst rows
    cases m <;> rfl
  | succ n ih =>
    cases rows with
    | nil => cases m <;> rfl
    | cons r rs =>
      cases m with
      | zero => simp at b
      | succ m =>
        simp only [initializePackage]
        obtain ⟨next,pending⟩ := initializerPass hs (r::rs)
        by_cases small : pending.length < (r::rs).length
        · simp only [small,guard,ite_true]
          exact ih next pending.reverse m (by simp only [List.length_reverse]; omega)
            (by simp only [List.length_reverse]; omega)
        · simp only [guard,small,ite_false]
          rfl

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def init_calls : Files := [("main.thor",include_str "fixtures/init-calls/main.thor")]
def init_chain : Files := [("main.thor",include_str "fixtures/init-chain/main.thor")]
def init_texts : Files := [("main.thor",include_str "fixtures/init-texts/main.thor"),
  ("helper.thor",include_str "fixtures/init-texts/helper.thor")]
def init_reentrant : Files := [("main.thor",include_str "fixtures/init-reentrant/main.thor")]
def init_deferred : Files := [("main.thor",include_str "fixtures/init-deferred/main.thor")]

theorem stagedCommands :
    Obligations init_calls (printed ["4 16"]) ∧
    Obligations init_chain (printed ["3 6 10"]) ∧
    Obligations init_texts.reverse (printed ["demo true"]) := by
  refine ⟨fromFiles (n := 800) ?_ ?_ ?_,fromFiles (n := 800) ?_ ?_ ?_,
    fromFiles (n := 800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem stagedNested :
    Obligations init_reentrant (printed ["30 9"]) ∧
    Obligations init_deferred (printed ["11 55"]) ∧
    execution init_chain ≠ some (printed ["3 6 6"]) := by
  refine ⟨fromFiles (n := 1000) ?_ ?_ ?_,fromFiles (n := 800) ?_ ?_ ?_,?_⟩ <;> decide +kernel

def unfinished (rows : String) : Bool := (openMain (definitionsForHost rows)).isNone
where
  definitionsForHost (decls : String) : Files := [("main.thor",
    "package main\nimport \"core:fmt\"\n" ++ decls ++ "\nmain :: proc() {fmt.println(A)}\n")]

-- Missing evidence must not be filled in with a value from an
-- unsuccessful evaluation or a branch chosen at run time.
theorem deferredJudgments :
    unfinished "A :: f(3)\nf :: proc(x:int) -> int { return x }" ∧
    unfinished "A :: #run f()\nf :: proc() -> (int,int) { return 1,2 }" ∧
    unfinished "A :: f()\nf :: fn() -> string { \"borrowed\" }" ∧
    unfinished "A :: f(B)\nB :: f(A)\nf :: fn(x:int)->int { x }" ∧
    unfinished "A :: #run f(1)\nf :: proc(x:int)->int { return missing(x) }" ∧
    unfinished "A :: #run f()\nf :: proc()->bool { return 1 }" ∧
    unfinished ("A :: #run f(false)\nf :: proc(x:bool)->int { if x { return g() }; return 1 }\n" ++
      "g :: proc()->int { fmt.println(0); return 2 }") ∧
    unfinished "A :: #run f()\nf :: proc()->int { fmt.println(0); return 1 }" ∧
    Resolved.Core.Early.compute [] (.literal (.data (.flag true))) 0 = none ∧
    Resolved.Core.Early.compute [] (.list []) 12 = none ∧
    Resolved.Core.Early.compute [] (.trapAt ("host",1,2) "failed") 12 = none := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
