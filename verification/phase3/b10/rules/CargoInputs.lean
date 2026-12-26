import CargoFragment

/- One package with a library, one executable and a build script. The
   language is a subset of Cargo's formats. Unsupported syntax gives no
   judgment. No application or compiler output is an input. -/
namespace Independent.Cargo.Inputs
set_option autoImplicit false

def lines (bs : Bytes) : Option (List String) := do
  guard (bs.all fun n => n == 10 || (32 ≤ n && n < 127))
  let rows := (String.ofList (bs.map Char.ofNat)).splitOn "\n"
  return (rows.map fun s => s.trimAscii.toString).filter fun s => !s.isEmpty && !s.startsWith "#"

def atom (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c =>
    c.isAlphanum || ['_', '-', '.', '/', ':', '=', '+'].contains c

def literal (s : String) : Option String := do
  let ["",x,""] := s.splitOn "\"" | none
  guard (atom x)
  return x

def between (l r s : String) : Option String := do
  let mid := ((s.drop l.length).dropEnd r.length).toString
  guard (s == l ++ mid ++ r)
  return mid

def array (s : String) : Option (List String) := do
  let body ← between "[" "]" s
  if body.isEmpty then return []
  (body.splitOn ", ").mapM literal

def assignment (s : String) : Option (String × String) := do
  let key :: first :: rest := s.splitOn " = " | none
  guard (atom key)
  return (key,String.intercalate " = " (first :: rest))

def field (key row : String) : Option String := do
  let (k,v) ← assignment row
  guard (key == k)
  literal v

def decimal (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (toString n == s)
  return n

def version (s : String) : Option (List Nat) := do
  let v ← (s.splitOn ".").mapM decimal
  guard (v.length == 3)
  return v

-- Numeric release requirements in the selected grammar. No prereleases.
-- A bare version is a caret requirement, including the leading-zero rules.
def compatible (req actual : String) : Bool := Id.run do
  let some [x,y,z] := version actual | return false
  if req.startsWith "=" then return req == "=" ++ actual
  let some nums := (req.splitOn ".").mapM decimal | return false
  match nums with
  | [a] => return x == a
  | [a,b] => return x == a && (if a == 0 then y == b else y >= b)
  | [a,b,c] =>
    return x == a && (if a != 0 then y > b || (y == b && z >= c)
      else y == b && (if b == 0 then z == c else z >= c))
  | _ => return false

inductive Platform where
  | unix | windows
  deriving BEq, Repr

structure Dependency where
  name : String
  req : String
  defaults : Bool
  features : List String
  build : Bool
  target : Option Platform
  deriving BEq, Repr

def dependency (row : String) (build : Bool) (target : Option Platform) :
    Option Dependency := do
  let (name,value) ← assignment row
  guard (nameOK name)
  if let some req := literal value then return ⟨name,req,true,[],build,target⟩
  let body ← between "{ " " }" value
  let props := body.splitOn ", features = "
  let (front,features) ← match props with
    | [v] => some (v,[])
    | [v,fs] => (array fs).map fun xs => (v,xs)
    | _ => none
  let (v,defaults) ← match front.splitOn ", " with
    | [v] => some (v,true)
    | [v,"default-features = false"] => some (v,false)
    | _ => none
  return ⟨name,← field "version" v,defaults,features,build,target⟩

-- All four recipes use --release. Preserve the effective switches, not
-- just the fact that a profile section was present.
def releaseFlags (rows : List String) : Option (List String) := do
  if rows.isEmpty then return ["-C","opt-level=3","-C","strip=debuginfo"]
  let [lto,units,strip] := rows | none
  let kind ← field "lto" lto
  let ("codegen-units",count) ← assignment units | none
  let n ← decimal count
  let mode ← field "strip" strip
  guard (["thin","fat"].contains kind && n > 0 && ["debuginfo","symbols"].contains mode)
  return ["-C","opt-level=3","-C","lto=" ++ kind,"-C","codegen-units=" ++ count,"-C","strip=" ++ mode]

structure Package where
  name : String
  release : String
  edition : String
  minimumRust : String
  library : String
  binary : String
  path : String
  dependencies : List Dependency
  profile : List String
  deriving BEq, Repr

-- Each section occurs at most once, in this order. Unrecognised sections
-- cannot be silently treated as dependencies or as empty profiles.
def takeSection (header : String) (rows : List String) : List String × List String :=
  if rows.head? == some header then rows.tail.span (!·.startsWith "[") else ([],rows)

def parse (bs : Bytes) : Option Package := do
  let "[package]" :: n :: v :: e :: minimum :: "publish = false" ::
    "[lib]" :: lib :: "[[bin]]" :: b :: p :: rest ← lines bs | none
  let name ← field "name" n
  let release ← field "version" v
  let _ ← version release
  let ed ← field "edition" e
  let rust ← field "rust-version" minimum
  let [_,_] ← (rust.splitOn ".").mapM decimal | none
  let library ← field "name" lib
  let bin ← field "name" b
  let path ← field "path" p
  guard (nameOK name && nameOK bin && nameOK library && !library.contains '-' &&
    relative path && rustFile path && ["2018","2021","2024"].contains ed)
  let (regular,rest) := takeSection "[dependencies]" rest
  let (build,rest) := takeSection "[build-dependencies]" rest
  let (unix,rest) := takeSection "[target.'cfg(unix)'.dependencies]" rest
  let (win,rest) := takeSection "[target.'cfg(windows)'.dependencies]" rest
  let (profile,rest) := takeSection "[profile.release]" rest
  let (dev,rest) := takeSection "[profile.dev]" rest
  let (test,rest) := takeSection "[profile.test]" rest
  guard (rest.isEmpty && [dev,test].all (fun xs =>
    xs.isEmpty || xs == ["debug = 1","incremental = false"]))
  let options ← releaseFlags profile
  let deps ← (regular.mapM (dependency · false none))
  let tools ← build.mapM (dependency · true none)
  let posix ← unix.mapM (dependency · false (some .unix))
  let windows ← win.mapM (dependency · false (some .windows))
  let all := deps ++ tools ++ posix ++ windows
  let keys := all.map fun d => (d.name,d.build,d.target)
  guard (keys.eraseDups.length == keys.length)
  return ⟨name,release,ed,rust,library,bin,path,all,options⟩

end Independent.Cargo.Inputs
