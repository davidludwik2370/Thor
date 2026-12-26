-- Appended to the kernel audit after the imports. Use elaborated types,
-- including implicit binders and module-private declarations. A proposition
-- in a type is a premise to inspect, not necessarily an external assumption.
namespace ThorPremiseAudit
open Lean Meta

-- A pretty printer can omit implicit arguments and proof terms. Keep
-- de Bruijn indices and explicit applications in the review fingerprint.
-- Ignore source annotations and the spelling of bound variables.
partial def signature (e : Expr) : String :=
  match e with
  | .bvar i => s!"b{i};"
  | .sort u => "s" ++ reprStr u ++ ";"
  | .const n us => s!"c{n.toString.length}:{n}" ++ reprStr us ++ ";"
  | .app f x => "a" ++ signature f ++ signature x
  | .lam _ t b bi => "l" ++ reprStr bi ++ signature t ++ signature b
  | .forallE _ t b bi => "p" ++ reprStr bi ++ signature t ++ signature b
  | .letE _ t v b _ => "d" ++ signature t ++ signature v ++ signature b
  | .lit l => "v" ++ reprStr l ++ ";"
  | .proj n i t => s!"r{n.toString.length}:{n}:{i};" ++ signature t
  | .mdata _ t => signature t
  | .fvar _ | .mvar _ => panic! "unexpected free variable in kernel signature"

def references (env : Environment) (mods : NameSet) (e : Expr) : Array String := Id.run do
  let mut result := #[]
  for n in e.getUsedConstants do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if mods.contains mod && !result.contains mod.toString then
        result := result.push mod.toString
  return result

-- Follow *uses*, including constants in definition bodies, generated helpers
-- and private proofs. Imported but unused modules are not dependencies.
def closure (env : Environment) (mods : NameSet) (root : Name) : MetaM Json := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut byModule : NameMap (Array String) := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !mods.contains m then continue
    let some decl := env.find? n | throwError "unknown dependency {n}"
    byModule := byModule.insert m ((byModule.find? m).getD #[] |>.push n.toString)
    todo := decl.getUsedConstantsAsSet.toList ++ todo
  return Json.mkObj (byModule.toList.map fun (m,ns) => (m.toString,toJson (ns.qsort (· < ·))))

-- B13. A general dependency can come from a type, a constructor or a
-- shared definition. Trace the narrower paths consisting only of theorem
-- references in proof terms. This is syntactic evidence, not a claim
-- that a lemma is necessary or that a particular input reaches a branch.
def proofUses (env : Environment) (mods : NameSet) (root : Name) : MetaM Json := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut names := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    if !mods.contains env.header.moduleNames[idx.toNat]! then continue
    let some (.thmInfo th) := env.find? n | continue
    names := names.push n.toString
    todo := th.value.getUsedConstants.toList ++ todo
  return toJson (names.qsort (· < ·))

def describe (mods : NameSet) (mod name : Name) (info : ConstantInfo) (kind : String) : MetaM Json := do
  let env ← getEnv
  let statement := (← ppExpr info.type).pretty
  let args ← forallTelescope info.type fun xs _ => do
    let mut entries := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      entries := entries.push (Json.mkObj [
        ("name", toJson d.userName.toString),
        ("proposition", toJson (← isProp d.type)),
        ("implicit", toJson (!d.binderInfo.isExplicit)),
        ("references", toJson (references env mods d.type)),
        ("type", toJson (← ppExpr d.type).pretty)])
    pure entries
  return Json.mkObj [("module", toJson mod.toString), ("name", toJson name.toString),
    ("kind", toJson kind), ("private", toJson (isPrivateName info.name)),
    ("signature", toJson (signature info.type)),
    ("references", toJson (references env mods info.type)),
    ("statement", toJson statement), ("binders", Json.arr args)]

def inspect (mods names : List Name) (roots proofRoots : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let localMods := mods.foldl (init := ({} : NameSet)) fun s n => s.insert n
  let wanted := names.foldl (init := ({} : NameSet)) fun s n => s.insert n
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      let name := privateToUserName info.name
      if info.isTheorem && wanted.contains name then
        let mut row ← describe localMods mod name info "theorem"
        -- Dependency lists keep kernel identities. Preserve the exact
        -- correspondence even when the private prefix changes with -R.
        if isPrivateName info.name then
          row := row.setObjVal! "kernelName" (toJson info.name.toString)
        if roots.contains name then
          row := row.setObjVal! "dependencies" (← closure env localMods info.name)
        if proofRoots.contains name then
          row := row.setObjVal! "proofUses" (← proofUses env localMods info.name)
        IO.println ("PREMISE " ++ row.compress)
      else if let .inductInfo ind := info then
        if isStructure env info.name then
          let some ctor := env.find? ind.ctors.head! | throwError "missing constructor {name}"
          IO.println ("PREMISE " ++ (← describe localMods mod name ctor "structure").compress)

end ThorPremiseAudit
