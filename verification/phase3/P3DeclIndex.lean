import P3DeclSyntax

namespace Production.Delivery.Child.Decl
open PartC
open ThorInput (Bytes)
open ThorIndexFrontend (Wire)
set_option autoImplicit false

-- A projection of the loaded project and its filesystem observations.
-- absolute records the observed normalization of diagnostic spellings.
-- Output iteration order matters on an identity fallback. The table
-- never supplies declaration names, source spans or edit decisions.
structure Project where
  destination : String
  outputs : List String
  sources : Tree
  absolute : List (String × String)
  identity : List (String × Nat)

def emitted (p : Project) (file : String) : Option String := do
  let path ← p.absolute.lookup file
  if p.outputs.contains path then return path
  let id ← p.identity.lookup path
  p.outputs.find? (fun key => p.identity.lookup key == some id)

structure Native where
  file : String
  stop : Nat
  fileVet : Bool
  wrap : Option Block
  site : Site
  deriving DecidableEq

def native (parse : Missing) (p : Project) (b : Bundle) (file : String) (off : Nat) :
    Option Native := do
  let key ← emitted p file
  guard (Physical.under key p.destination)
  let bytes ← b.files.lookup key
  let tree ← read parse false bytes
  let decl ← tree.nodes.find? (declaration · off)
  let body ← tree.nodes[← decl.parent]?
  guard (body.kind == "Block")
  let whereAt ← b.origins.lookup (key,off,off+1)
  return ⟨key,decl.span.2,tree.tags.any vetTag,← wrapper bytes tree body,whereAt⟩

def ident (raw : Bytes) (row : ThorIndexFrontend.Row) : Option String := do
  let (lo,hi) := row.span
  guard (row.kind == "Ident" && lo < hi && hi ≤ raw.length)
  ThorFrontLex.decode ((raw.drop lo).take (hi-lo))

def original (parse : Missing) (p : Project) (site : Site) (msg : String) :
    Option (String × Site × Bool) := do
  let raw ← p.sources.lookup site.1
  let tree ← read parse (ThorFrontParse.thorMode site.1 false) raw
  let (row,i) ← tree.nodes.zipIdx.find? fun (r,_) =>
    r.span.1 == site.2.1 && (ident raw r).any fun name =>
      msg == "'" ++ name ++ "' declared but not used"
  let name ← ident raw row
  return (name, (site.1,row.span), inProcedure tree.nodes tree.nodes.length i)

def index (parse : Missing) (p : Project) (b : Bundle) : Index := fun file off msg => do
  let info ← native parse p b file off
  let (name,span,localProc) ← original parse p info.site msg
  return ⟨info.file,name,off,info.stop,span,info.fileVet,localProc,info.wrap⟩

theorem priority {p : Project} {file path} (found : p.absolute.lookup file = some path)
    (exactKey : p.outputs.contains path) : emitted p file = some path := by
  simp only [emitted,found,bind,Option.bind_some,exactKey,ite_true,Option.pure_def]

theorem sameFile {p : Project} {file path key} (found : p.absolute.lookup file = some path)
    (mapped : emitted p file = some key) :
    key = path ∨ ∃ id, p.identity.lookup path = some id ∧ p.identity.lookup key = some id := by
  simp only [emitted,found,bind,Option.bind_some] at mapped
  split at mapped
  · exact .inl (Option.some.inj mapped).symm
  · obtain ⟨id,lookup,hit⟩ := Option.bind_eq_some_iff.mp mapped
    have yes := List.find?_some hit
    exact .inr ⟨id,lookup,eq_of_beq yes⟩

end Production.Delivery.Child.Decl
