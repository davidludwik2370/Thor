import P3GeneralSurfaceCases

namespace Production.Standard.General.Reference.Surface
open PartC
open Resolved.Core (Abi Expr)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 45000000

-- If one expression supplies all destinations, its tree appears
-- exactly once. The ordered evaluator distributes the result pack.
theorem oneProducer {s : Scope} {dest : List Abi} {xs one : Terms} {e : Expr}
    (split : Calls.arguments xs = [one]) (many : dest.length > 1)
    (found : read s one = some e) (fits : s.pack (demandPair e) = some (Resolved.Formation.valueTypes dest)) :
    supply s dest xs = some [demandPair e] := by
  simp [supply,split,many,found,fits,guard]

theorem slotNames (s : Scope) (rows : Slots) :
    (openSlots s rows).names.map Prod.fst =
      rows.map Prod.fst ++ s.names.map Prod.fst := by
  simp [openSlots,Function.comp_def]

theorem temporaries (x : Calls.Node) (nonempty : x.site.2.1 < x.site.2.2) :
    (savedKey x).1 ≠ x.site := by
  intro h
  have eq := congrArg (fun k : Site => k.2.1) h
  simp only [savedKey] at eq
  omega

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

-- A fixture's observed command duties follow from loading its source,
-- type formation and a linear execution. The proof below needs no
-- special cases for its declarations, number of files or tree shape.
def Obligations (fs : Files) (answer : Flow.Answer) :=
  ∀ a ∈ modes, ∀ rest : Flow.Source,
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (reader api requested) rest)
        host (ask fs a) = some ((input fs a).settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite answer.output answer.result answer.shared) ∧
      Vetting.Safe b.memory

theorem fromFiles {fs : Files} {answer : Flow.Answer} {n : Nat}
    (nonempty : fs ≠ []) (all : modes.all (loaded fs))
    (check : confirm api requested host (input fs .build) n = some answer) :
    Obligations fs answer := by
  intro a ok rest
  have entry : Production.Scope.Entry Reviewed.Tests.installed host (ask fs a) (input fs a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,by simp [input,nonempty],trivial⟩
  have canon : Reviewed.canonical (input fs a) = input fs .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  rw [← canon] at check
  obtain ⟨m,_,same,witness,safe⟩ := duties entry check rest
  exact ⟨_,same,witness,safe⟩

def namedFiles : Files := [("main.thor",include_str "fixtures/named-packs/main.thor")]
def repeatFiles : Files := [("main.thor",include_str "fixtures/repeated-calls/main.thor")]

theorem packCommands :
    Obligations multiple (printed ["42"]) ∧
    Obligations namedFiles (printed ["4","4","4","5","-1","0","0","9"]) ∧
    Obligations repeatFiles (printed ["1","2","3","2","3","true","4","true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

def outputs (names body use : String) : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\npair :: proc() -> (" ++ names ++ ") { " ++ body ++
  " }\nmain :: proc() { " ++ use ++ " }\n")]

theorem wrongPacks :
    (openMain (outputs "int,int" "return 3,4" "a,b,c := pair()")).isSome = false ∧
    (openMain (outputs "int,int" "return 3" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "int,bool" "return 3,4" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "int,int" "return" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "x,x:int" "return" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "x,y:int" "defer x = 100; return" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "x,y:int" "return" "a,a := pair()")).isSome = false ∧
    (openMain (outputs "x,y:int" "return" "a,b :> pair(); b = 2")).isSome = false ∧
    (openMain (outputs "int,bool" "return 3,true" "a,b := 1,2; a,b = pair()")).isSome = false ∧
    (openMain (withBody "a,b := 1,a; fmt.println(b)")).isSome = false := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
