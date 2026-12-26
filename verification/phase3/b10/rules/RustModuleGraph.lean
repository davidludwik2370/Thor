import RustModuleItems

namespace Independent.RustItems
open Cargo (Bytes Files)
open RustPaths (Parts)
set_option autoImplicit false

-- A logical module and its file are different identities. #[path] is
-- relative to the containing file. Ordinary out-of-line submodules use
-- the module directory, which can differ even for a sibling file.
structure Location where
  names : Parts
  file : String
  search : Parts
  deriving Repr, BEq

def Location.root (s : String) : Option Location := do
  let path ← RustPaths.parts s
  return ⟨[],s,path.dropLast⟩

def childFile (fs : Files) (loc : Location) (q : Child) : Option Location := do
  guard (RustSegment.localName q.name)
  let names := loc.names ++ [q.name]
  match q.explicit with
  | some p =>
    let path ← RustPaths.seed ((loc.file.splitOn "/").dropLast) p
    let _ ← Cargo.read fs path.address
    return ⟨names,path.address,(path.address.splitOn "/").dropLast⟩
  | none =>
    let dir := loc.search ++ [q.name]
    let direct := Cargo.join loc.search (q.name ++ ".rs")
    let nested := Cargo.join dir "mod.rs"
    let [path] := [direct,nested].filter (fun s => fs.any (·.1 == s)) | none
    let _ ← Cargo.read fs path
    return ⟨names,path,dir⟩

structure Source where
  location : Location
  content : Bytes
  embeds : Files
  children : List Location
  deriving Repr, BEq

def unit (fs : Files) (loc : Location) : Option Source := do
  let bs ← Cargo.read fs loc.file
  let items ← inspect bs
  let names := items.modules.map (·.name)
  guard (names.eraseDups.length == names.length)
  let children ← items.modules.mapM (childFile fs loc)
  let embeds ← items.embeds.mapM fun n => do
    let path ← RustPaths.seed ((loc.file.splitOn "/").dropLast) n
    return (path.address,← Cargo.read fs path.address)
  return ⟨loc,bs,embeds,children⟩

-- An acyclic branch cannot use more distinct source paths than there
-- are input files. Siblings can legally refer to the same physical file.
def visit (fs : Files) (above : List String) (loc : Location) : Nat → Option (List Source)
  | 0 => none
  | n+1 => do
    guard (!above.contains loc.file)
    let src ← unit fs loc
    let sub ← src.children.mapM fun child => visit fs (loc.file :: above) child n
    return src :: sub.flatten

def graph (fs : Files) (entry : String) : Option (List Source) := do
  let loc ← Location.root entry
  visit fs [] loc fs.length

def paths (sources : List Source) :=
  ((sources.map (·.location.file) ++ sources.flatMap (fun s => s.embeds.map Prod.fst)).eraseDups).mergeSort

theorem rootFile (fs : Files) (entry : String) (xs : List Source)
    (ok : graph fs entry = some xs) :
    ∃ src tail, xs = src :: tail ∧ src.location.file = entry ∧
      src.location.names = [] ∧ Cargo.read fs entry = some src.content := by
  simp only [graph,Location.root,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨loc,⟨_,_,rfl⟩,rest⟩ := ok
  cases h : fs.length with
  | zero => rw [h,visit] at rest; contradiction
  | succ n =>
    rw [h,visit] at rest
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at rest
    obtain ⟨_,_,src,atRoot,items,_,rfl⟩ := rest
    refine ⟨src,items.flatten,rfl,?_⟩
    simp only [unit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at atRoot
    obtain ⟨_,read,_,_,_,_,_,_,_,_,rfl⟩ := atRoot
    exact ⟨rfl,rfl,read⟩

end Independent.RustItems
