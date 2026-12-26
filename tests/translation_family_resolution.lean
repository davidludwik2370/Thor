import ThorFamilySchedule

open ThorScalar
open ThorFamilyRegistry (o)
open ThorFamilyTargets (predicted)
open ThorFamilyCatalog (image)
open ThorFamilyAnswers (read)
open ThorSemanticArithmetic (plan)
open ThorSemanticSites (openFile target)
set_option maxRecDepth 32000
set_option maxHeartbeats 25000000

-- There is no successful tree, packet, observed lookup or edit premise.
example {lib f} (h : admissible lib f) :
    read (image lib f) = some ((ThorFamilyTargets.expected lib f).map predicted) :=
  ThorFamilyAnswers.complete h

example {lib f} (h : admissible lib f) :
    ThorFamilyPacket.tree lib f = ThorFamilyResolution.obligations lib f :=
  ThorFamilyResolution.equivalent h

def fixture (lib : Bool) : File :=
  ⟨ascii (if lib then "type_of" else "main"),ascii "export",ascii "x",
    [⟨ascii "X",ascii "0",43⟩,⟨ascii "x2",ascii "9",45⟩]⟩

-- Concrete expected IDs independent of both the derivation and the formula.
example : read (image true (fixture true)) = some ([
    (3,some (1,4)), (4,some (1,4)), (9,some (8,9)), (10,none), (13,none),
    (16,some (15,16)), (19,some (8,9)), (21,some (20,21)), (24,some (15,16)),
    (26,some (20,21))].map predicted) := by
  rw [ThorFamilyAnswers.complete (by decide +kernel)]
  rfl

example : read (image false (fixture false)) = some ([
    (2,some (1,2)), (7,some (6,7)), (8,none), (11,none), (14,some (13,14)),
    (17,some (6,7)), (19,some (18,19)), (22,some (13,14)), (24,some (18,19)),
    (26,some (25,26))].map predicted) := by
  rw [ThorFamilyAnswers.complete (by decide +kernel)]
  rfl

def checkChanges (lib : Bool) (f : File) : IO Unit := do
  let i := o lib
  let raw := ThorFamilyParse.raw lib f
  let some a := openFile "pilot.thor" raw | throw <| IO.userError "open failed"
  let some actual := read (image lib f) | throw <| IO.userError "project failed"
  unless admissible lib f && actual == (ThorFamilyTargets.expected lib f).map predicted &&
      plan a i == some (ThorFamilySelection.expected lib f) &&
      ThorFamilyResolution.obligations lib f do
    throw <| IO.userError "chain rejected"
  let trace := ThorFrontProject.replay (ThorFamilyDeclarations.catalog lib f)
    (ThorFamilyProject.project lib f)
  let once := actual.map ThorFamilySchedule.record
  let alternates := once.zipIdx.filterMap fun (item,j) => if j%2 == 0 then some item else none
  unless trace == once ++ once.reverse ++ alternates && trace == ThorFamilySchedule.trace lib f do
    throw <| IO.userError "wrong repeated query sequence"
  -- Changing just a repeated hit must be visible even with the entire
  -- first pass intact. The last site in that pass is always a hit.
  let some (k, some _) := trace[once.length]? | throw <| IO.userError "missing repeated hit"
  if trace.set once.length (k,none) == ThorFamilySchedule.trace lib f then
    throw <| IO.userError "lost repeated hit"
  -- Corrupt each declaration and slot separately, including the final
  -- read. Even if all the bytes still match, a different slot must fail.
  let input := ThorFamilyRegistry.input lib f
  for (n,expected,_) in actual do
    let some (kind,frames,t,es) := a.table[n]? | throw <| IO.userError "missing site"
    unless expected == t do throw <| IO.userError "inconsistent target"
    let bad := match t with
      | some (d,x) => [none,some (d+1,x),some (d,x+1),some (x,d)]
      | none => [some (i+3,i+4)]
    for alt in bad do
      let forged := {a with table := a.table.set n (kind,frames,alt,es)}
      if ThorFrontResolve.accepts raw input forged.table then
        throw <| IO.userError s!"bad observation accepted at {n}"
      if n == i+5 || n == i+8 || (n >= i+10 && (n-i-10)%5 == 4) ||
          n == i+11+5*f.steps.length then
        if (plan forged i).isSome then throw <| IO.userError s!"bad operand accepted at {n}"
    if ThorFrontResolve.accepts raw input (a.table.set n (kind,[],t,es)) then
      throw <| IO.userError s!"dropped scope chain at {n}"
  if ThorFrontResolve.accepts raw input (a.table.drop 1) ||
      ThorFrontResolve.accepts raw input a.table.reverse then
    throw <| IO.userError "wrong order or missing rows"

#eval show IO Unit from do
  for lib in [false,true] do
    let f := fixture lib
    checkChanges lib f
    checkChanges lib {f with
      symbol := ascii "f", param := ascii "type_of"
      steps := [⟨ascii "export",ascii "999999999",42⟩]}
    checkChanges lib {f with symbol := ascii "type_of", param := ascii "export"}
    -- Same length, different binding. Query the actual reader before
    -- asking for a chain. Forward and self reads have no visible target.
    let i := o lib
    for (n,byte,want) in [
        (i+14,88,none), (i+14,89,none), (i+19,89,none),
        (i+19,120,some (i+3,i+4)), (i+21,88,some (i+10,i+11))] do
      let g := {f with steps := [⟨ascii "X",ascii "0",43⟩,⟨ascii "Y",ascii "9",45⟩]}
      let raw := ThorFamilyParse.raw lib g
      let some a := openFile "pilot.thor" raw | throw <| IO.userError "source"
      let offset := (ThorSemanticSites.site a n).first
      let some b := openFile "pilot.thor" (raw.set offset byte) | throw <| IO.userError "rewrite"
      unless target b n == want && (plan b i).isNone do
        throw <| IO.userError s!"wrong visibility at {n} in mode {lib}, got {repr (target b n)}"
    for n in [1,4,13,33] do
      let g := {f with steps := (List.range n).map fun k =>
        ⟨ascii ("value_" ++ toString k),ascii (toString k),43⟩}
      let report := read (image lib g)
      unless report == some ((ThorFamilyTargets.expected lib g).map predicted) do
        throw <| IO.userError s!"lookup divergence at length {n}"
