import CargoSelection

namespace Independent.Cargo.Inputs
set_option autoImplicit false

-- One invocation. Rerun paths affect future invocations and are retained
-- for dependency tracking. Environment and link directives affect this one.
structure Directives where
  watch : List String := []
  environment : Env := []
  link : List String := []
  deriving BEq, Repr

def directive (bin : String) (d : Directives) (s : String) : Option Directives := do
  match s.splitOn "=" with
  | ["cargo:rerun-if-changed",path] =>
    guard (!path.isEmpty)
    return {d with watch := d.watch ++ [path]}
  | "cargo:rustc-env" :: key :: first :: more =>
    guard (!key.isEmpty && key.toList.all (fun c => c == '_' || c.isAlphanum))
    guard (!(d.environment.map Prod.fst).contains key)
    return {d with environment := d.environment ++ [(key,String.intercalate "=" (first :: more))]}
  | "cargo:rustc-link-arg-bin" :: name :: first :: more =>
    guard (name == bin)
    let value := String.intercalate "=" (first :: more)
    guard (!value.isEmpty)
    return {d with link := d.link ++ ["-C","link-arg=" ++ value]}
  | _ => none

-- Unlike manifest lines, spaces and '#' in stdout are data.
def directives (bin : String) (bs : Bytes) : Option Directives := do
  guard (bs.all fun n => n == 10 || (32 ≤ n && n < 127))
  let rows := (String.ofList (bs.map Char.ofNat)).splitOn "\n"
  (rows.filter (!·.isEmpty)).foldlM (directive bin) {}

-- The auxiliary material must eventually be derived from the selected
-- library and registry inputs. It cannot supply the entry point, change
-- the package files, or overwrite the script's environment directives.
structure Support where
  generated : Files
  artifact : String → String
  environment : Env

-- Normalized semantic inputs, not a claim about rustc argument order.
-- Only regular, target-selected crates are linked into the application.
def names (p : Plan) : List String :=
  p.packageInfo.library :: (p.inputs.filter (!·.requested.build)).map
    (fun dep => dep.requested.name.replace "-" "_")

def compileFlags (p : Plan) (d : Directives) (aux : Support) : List String :=
  let externs := (names p).flatMap (fun name => ["--extern",name ++ "=" ++ aux.artifact name])
  ["--crate-name",p.packageInfo.binary.replace "-" "_","--edition=" ++ p.packageInfo.edition,
    "--crate-type=bin"] ++ p.packageInfo.profile ++ externs ++ d.link ++ p.options

def compileEnv (d : Directives) (aux : Support) : Env :=
  d.environment ++ aux.environment.filter (fun pair => !(d.environment.map Prod.fst).contains pair.1)

theorem emitted (d : Directives) (aux : Support) (key value : String)
    (present : d.environment.lookup key = some value) :
    (compileEnv d aux).lookup key = some value := by
  simp [compileEnv,List.lookup_append,present]

end Independent.Cargo.Inputs
