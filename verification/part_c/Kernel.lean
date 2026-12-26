import Lean

/- The driver supplies one tactic sequence per file. Parse the sequence as
   the body of a *term* so it cannot terminate a declaration or add a command.
   All submitted proofs are trusted local Lean code, not sandboxed programs. -/
open Lean Elab Term

elab "submitted% " text:str : term <= expectedType => do
  let input := "by\n" ++ String.intercalate "\n" ((text.getString.splitOn "\n").map ("  " ++ ·))
  match Parser.runParserCategory (← getEnv) `term input with
  | .error e => throwError "invalid Sol body: {e}"
  | .ok stx =>
    -- Parsed positions are relative to the isolated string. Relocate
    -- them so even a nested tactic failure names the right task.
    let info := SourceInfo.fromRef text.raw
    let located := stx.rewriteBottomUp (Syntax.setInfo info)
    elabTermEnsuringType located expectedType

namespace CInventory
-- Inspect the checked terms in a separate importer, never the text of a tactic.
def dependencies (env : Environment) (mod : ModuleIdx) (ids : NameSet) (c : ConstantInfo) :
    Array String := Id.run do
  let mut todo := c.getUsedConstantsAsSet.toList
  let mut seen : NameSet := {}
  let mut edges := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if ids.contains n then
      edges := edges.push n.toString
      continue
    if env.getModuleIdxFor? n != some mod then continue
    if let some d := env.find? n then todo := d.getUsedConstantsAsSet.toList ++ todo
  return edges.qsort (· < ·)

-- No command in a submitted term can add a second task, a replacement
-- statement, or a new supporting axiom and have it counted as a proof.
def inspect (names : List Name) (fingerprint : Expr → String) : MetaM Unit := do
  let env ← getEnv
  let some mod := env.getModuleIdx? `Outline | throwError "missing Outline"
  let ids := names.foldl (init := ({} : NameSet)) fun s n => s.insert n
  for c in env.header.moduleData[mod.toNat]!.constants do
    if let .axiomInfo _ := c then throwError "new axiom {c.name}"
    if c.isTheorem && !ids.contains c.name then
      let used ← collectAxioms c.name
      for a in used do
        unless [``propext, ``Quot.sound, ``Classical.choice, ``sorryAx].contains a do
          throwError "unexpected axiom {a} in {c.name}"
  for n in names do
    let some c := env.find? n | throwError "unknown task {n}"
    unless (c.isTheorem || c.isDefinition) && env.getModuleIdxFor? n == some mod do throwError "not a theorem {n}"
    let axs ← collectAxioms n
    let row := Json.mkObj [
      ("name", toJson n.toString), ("isTheorem", toJson c.isTheorem), ("signature",toJson (fingerprint c.type)),
      ("deps",toJson (dependencies env mod ids c)),
      ("axioms",toJson (axs.toList.map Name.toString))]
    IO.println ("TASK " ++ row.compress)
end CInventory
