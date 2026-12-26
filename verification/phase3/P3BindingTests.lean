import P3SyntaxTests

namespace Production.BindingTests
open Locals
open ThorFrontDiscovery (Entry)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def view (s : String) := do
  let e : Entry := ⟨"","quad.thor",ThorFrontResolve.spelling s⟩
  let ts ← Syntax.trees SyntaxTests.img [e]
  pages ts

def inspect (s : String) := (view s).map fun ps => ps.flatMap writes
def body (s : String) := inspect ("package main\nmain :: proc() { " ++ s ++ " }\n")

def localWrite (useAt decl name : Nat × Nat) (fixed : Bool) : Write :=
  ⟨("quad.thor",useAt),("quad.thor",decl),("quad.thor",name),fixed⟩

-- These cases exercise the full syntax and position reader. No fixed
-- index, textual pattern or declaration offset selects a diagnostic.
#guard inspect Pilot.source == some []
#guard inspect (include_str "fixtures/unused_block.thor") == some []
#guard inspect Pilot.forbidden == some [localWrite (83,84) (48,58) (48,49) true]
#guard (view Pilot.forbidden).map errors == some [Pilot.writeError]
#guard body "x, y :> 1, 2; y, x = 3, 4" == some [
  localWrite (44,45) (30,42) (33,34) true, localWrite (47,48) (30,42) (30,31) true]
#guard body "x :> 0; { x := x; x += 1 }; x += 1" == some [
  localWrite (48,49) (40,46) (40,41) false, localWrite (58,59) (30,36) (30,31) true]
#guard body "x :> 0; { x += 1 }" == some [localWrite (40,41) (30,36) (30,31) true]
#guard body "x := 1; x = 3" == some [localWrite (38,39) (30,36) (30,31) false]
#guard body "x ~:> 1; x = 3" == some [localWrite (39,40) (30,37) (30,31) true]
#guard body "x ~:= make([]int, 1); x = nil" == some [localWrite (52,53) (30,50) (30,31) false]
#guard body "@(unused) π :> 1; π = 3" == some [localWrite (49,51) (30,47) (40,42) true]
#guard body "/* π */ a :> 1; a = 3" == some [localWrite (47,48) (39,45) (39,40) true]
-- These require further activity or place analysis. A successful scan
-- with no *direct* writes is not acceptance.
#guard body "x :> 0; when false { x += 1 }" == some []
#guard body "x :> 0; when true { x += 1 }" == some []
#guard body "x :> [1]int{2}; x[0] = 3" == some []
#guard body "x :> 1; _ = x" == some []
#guard (inspect "package main\nx :: proc(\n").isNone

def bindAt (u d : Nat × Nat) : PartC.Binding :=
  ⟨("quad.thor",u),"write",("quad.thor",d),[],[],[]⟩

-- A second binding pointing at the wrong member is a conflict even if
-- the first one happens to be right.
example (w : Write) : ¬ agrees [] w := by simp [agrees]
example : ¬ agrees [bindAt (44,45) (33,34), bindAt (44,45) (30,31)]
    (localWrite (44,45) (30,42) (33,34) false) := by
  intro h
  have wrong := h.2 (bindAt (44,45) (30,31)) (by simp) rfl
  exact (by decide : (("quad.thor",30,31) : PartC.Site) ≠ ("quad.thor",33,34)) wrong

end Production.BindingTests
