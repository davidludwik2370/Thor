import P3GeneralMigration

namespace Production.Standard.General.Dialect.Tests
open PartC Rename
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def pos : Site := ("src.thor",32,33)
def row : Sequence := ⟨⟨⟨5,7,1⟩,24,true,some 11⟩,3,8⟩

def inspectRow (a : Sequence) (mode : Source) (compat bounds : Bool) (form : Calls.Subscript)
    (keys : List Int) : Option (Option Site × Option (Nat × Nat × Option Nat)) :=
  (select mode compat bounds pos a form keys).map fun
  | .selected b => (none,some (b.backing.base.offset,b.count,b.backing.owner))
  | .trapped s => (some s,none)
  | .undefined => (none,none)

def observed := inspectRow row

theorem markers :
    source "a.thor" (ThorInput.word "a \t/*odin-bounds*/") 1 = .migrated ∧
    source "a.thor" (ThorInput.word "a\n/*odin-bounds*/") 1 = .thor ∧
    source "a.odin" [] 0 = .odin ∧
    source "a.thor" (ThorInput.word "a/*odin-bounds*/") 2 = .thor := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem policyCases :
    observed .thor false true .item [-1] = some (none,some (17,1,none)) ∧
    observed .thor false true .item [-3] = some (none,some (1,1,none)) ∧
    observed .thor true true .item [-1] = some (some pos,none) ∧
    observed .migrated false true .item [-1] = some (some pos,none) ∧
    observed .odin false false .item [-1] = some (none,none) ∧
    observed .thor false true .item [-9223372036854775808] = some (some pos,none) ∧
    inspectRow { row with count := 0 } .thor false true .item [0] = some (some pos,none) ∧
    observed .thor false false .item [] = none := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem endpoints :
    observed .thor false true (.range false false) [] = some (none,some (1,3,none)) ∧
    observed .thor false true (.range true false) [-2] = some (none,some (9,2,none)) ∧
    observed .thor false true (.range false true) [-1] = some (none,some (1,2,none)) ∧
    observed .thor false true (.range true true) [3,3] = some (none,some (25,0,none)) ∧
    observed .thor false true (.range true true) [-1,1] = some (some pos,none) ∧
    observed .migrated false true (.range true false) [-2] = some (some pos,none) := by
  repeat' apply And.intro
  all_goals decide +kernel

def outer : Row := ("fn",(pos,[]))
def inner : Row := ("fn_odin",(("src.thor",65,72),[]))
def env : Lexical Callee := [[inner],[outer]]
def proposal (s : String) := spell [] (fun _ => s) .localName

theorem noCapture :
    nearest env "fn" = some outer.2 ∧
      nearest (rewrite (proposal "fn_odin2") env) (proposal "fn_odin2" outer) = some outer.2 := by
  apply keeps (prior := [inner]) (rest := []) (use := outer) rfl
  · simp [inner,outer]
  · intro x mem
    rw [List.mem_singleton.mp mem]
    decide +kernel

theorem badCapture :
    nearest (rewrite (proposal "fn_odin") env) (proposal "fn_odin" outer) ≠ some outer.2 :=
  captured (prior := []) (rest := [outer]) (other := inner) (use := outer)
    rfl rfl (by simp [Clear]) (by decide +kernel)

theorem reflection :
    spell [("Integer",.typeName)] (fun _ => "bad") .localName ("Integer",outer.2) = "Integer" ∧
    spell [("fn",.generic)] (fun _ => "bad") .localName outer = "fn" ∧
    spell [] (fun _ => "bad") .link outer = "fn" ∧
    proposal "fn_odin2" outer = "fn_odin2" := by
  repeat' apply And.intro
  all_goals decide +kernel

end Production.Standard.General.Dialect.Tests
