import RustPaths

namespace Independent.RustPaths
open Independent.Cargo (Bytes Files)
open Independent.RustSegment (piece localName quote literalOK)
set_option autoImplicit false

abbrev Tokens := List String

def namesOK (ns : List String) :=
  ns.all localName && ns.eraseDups.length == ns.length

-- A recursive walk with no observable use of the vector between pushes.
-- The grammar ties recursive arguments to the directory entry, filter,
-- and mutable vector of this invocation. Require standard name resolution.
structure Walker where
  call : String
  dir : String
  ext : String
  vec : String
  item : String
  param : String

def Walker.ok (w : Walker) :=
  namesOK [w.call,w.dir,w.ext,w.vec,w.item,w.param,"main"]

def Walker.tokens (w : Walker) : Tokens :=
  let path := [w.item,".","path","(",")"]
  ["fn",w.call,"(",w.dir,":","&","Path",",",w.ext,":","&","str",",",w.vec,":","&","mut",
   "Vec","<","PathBuf",">",")","->","std","::","io","::","Result","<","(",")",">","{",
   "for",w.item,"in","fs","::","read_dir","(",w.dir,")","?","{",
   "let",w.item,"=",w.item,"?",";",
   "if",w.item,".","file_type","(",")","?",".","is_dir","(",")","{",w.call,"(","&"] ++
   path ++ [",",w.ext,",",w.vec,")","?",";","}","else","if"] ++ path ++
   [".","extension","(",")",".","is_some_and","(","|",w.param,"|",w.param,"==",w.ext,")","{",
    w.vec,".","push","("] ++ path ++ [")",";","}","}","Ok","(","(",")",")","}"]

structure ListBlock where
  var : String
  seeds : List String
  scans : List Scan

def ListBlock.ok (b : ListBlock) (w : Walker) (bound : List String) : Bool :=
  namesOK [w.call,b.var] && !bound.contains w.call &&
    (!b.seeds.isEmpty || !b.scans.isEmpty) && b.seeds.all literalOK &&
    b.scans.all fun q => literalOK q.root && literalOK q.ext && literalOK q.message

def ListBlock.tokens (b : ListBlock) (w : Walker) : Tokens :=
  let paths := b.seeds.map fun s => ["PathBuf","::","from","(",quote s,")"]
  let calls := b.scans.flatMap fun q =>
    [w.call,"(","Path","::","new","(",quote q.root,")",",",quote q.ext,",","&","mut",b.var,")",
     ".","expect","(",quote q.message,")",";"]
  ["let","mut",b.var,"=","vec","!","["] ++ List.intercalate [","] paths ++ ["]",";"] ++
    calls ++ [b.var,".","sort","(",")",";"]

-- The helper definition and statement boundary must be identified by
-- the enclosing grammar. Keep the original bytes after both matches.
def runBlock (fs : Files) (view : View) (windows : Bool) (cwd bound : Parts)
    (w : Walker) (b : ListBlock) (src : Bytes) : Option (Result × Bytes) := do
  guard (w.ok && b.ok w bound)
  let rest ← (b.tokens w).foldlM piece src
  let outcome ← select fs view windows cwd b.seeds b.scans
  return (outcome,rest)

theorem blockChecked {fs view windows cwd bound w b src result rest}
    (ok : runBlock fs view windows cwd bound w b src = some (result,rest)) :
    (b.tokens w).foldlM piece src = some rest ∧
    select fs view windows cwd b.seeds b.scans = some result := by
  simp only [runBlock,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,hit,_,done,rfl,rfl⟩ := ok
  exact ⟨hit,done⟩

end Independent.RustPaths
