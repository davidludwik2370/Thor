import CargoLocked

namespace Independent.Cargo.Inputs
set_option autoImplicit false

-- Observed from rustc's target configuration. The OS name alone does
-- not determine the compiler ABI. In particular Windows need not be MSVC.
structure Facts where
  os : String
  abi : String
  family : Platform
  deriving Repr, BEq

structure Settings where
  build : List String
  conditional : Option (String × String × List String)
  deriving Repr, BEq

def flagLine (row : String) : Option (List String) := do
  let ("rustflags",v) ← assignment row | none
  array v

def settings (bs : Bytes) : Option Settings := do
  let (build,rest) := takeSection "[build]" (← lines bs)
  let fallback ← match build with
    | [] => some []
    | [row] => flagLine row
    | _ => none
  if rest.isEmpty then return ⟨fallback,none⟩
  let [header,row] := rest | none
  let condition ← between "[target.'cfg(all(target_os = " "))']" header
  let [os,env] := condition.splitOn ", target_env = " | none
  let abi ← if env == "\"\"" then some "" else literal env
  return ⟨fallback,some (← literal os,abi,← flagLine row)⟩

def configured (t : Facts) (s : Settings) (extra : List String) : List String :=
  match s.conditional with
  | some (os,abi,args) =>
    if t.os == os && t.abi == abi then args else s.build ++ extra
  | none => s.build ++ extra

abbrev Env := List (String × String)

def plainFlags (s : String) : List String :=
  ((s.toList.map fun c => if c.isWhitespace then ' ' else c) |>
    String.ofList).splitOn " " |>.filter (!·.isEmpty)

-- A present, empty override is different from an absent override.
-- This fragment has one config layer and no target-triple override.
def flags (t : Facts) (s : Settings) (env : Env) : Option (List String) := do
  let keys := env.map Prod.fst
  guard (keys.eraseDups.length == keys.length)
  guard (!keys.any fun k => k == "CARGO_BUILD_TARGET" || k.startsWith "CARGO_PROFILE_RELEASE_" ||
    (k.startsWith "CARGO_TARGET_" && k.endsWith "_RUSTFLAGS"))
  if let some raw := env.lookup "CARGO_ENCODED_RUSTFLAGS" then
    return if raw.isEmpty then [] else raw.splitOn (String.singleton (Char.ofNat 31))
  if let some raw := env.lookup "RUSTFLAGS" then return plainFlags raw
  return configured t s (plainFlags ((env.lookup "CARGO_BUILD_RUSTFLAGS").getD ""))

structure Plan where
  packageInfo : Package
  cfg : Facts
  options : List String
  graph : List Locked
  inputs : List Bound
  offline : Bool
  jobs : Option Nat
  script : String
  library : String
  binary : String
  deriving BEq, Repr

-- One manifest at the command's supplied relative path. Validate all
-- locked root edges before filtering cfg-specific direct dependencies.
def plan (t : Facts) (env : Env) (dir : List String) (requested : Option String)
    (offline : Bool) (jobs : Option Nat) (m l cfg : Bytes) : Option Plan := do
  guard (dir.all component)
  let pkg ← parse m
  guard (requested.isNone || requested == some pkg.binary)
  let graph ← parseLock l
  let deps ← bindRoot pkg graph
  let options ← flags t (← settings cfg) env
  return ⟨pkg,t,options,graph,active t.family deps,offline,jobs,
    join dir "build.rs",join dir "src/lib.rs",join dir pkg.path⟩

-- Keep the original files as the source of each build input. An implicit
-- second binary or a parent package needs a different selection rule.
def present (p : Plan) (dir : List String) (fs : Files) : Bool :=
  let paths := fs.map Prod.fst
  paths.eraseDups.length == paths.length &&
    [p.script,p.library,p.binary].all (fun file => paths.contains file) &&
    !paths.contains ".cargo/config" &&
    (dir.isEmpty || !paths.contains "Cargo.toml") &&
    (p.binary == join dir "src/main.rs" || !paths.contains (join dir "src/main.rs")) &&
    !paths.any (fun file => file.startsWith (join dir "src/bin/"))

-- Every successful projection retains the selected manifest, including
-- the library, declared binary and all direct declarations. The proof
-- does not assume any particular name, version or host.
theorem selected {t env dir name offline jobs m l cfg p}
    (hit : plan t env dir name offline jobs m l cfg = some p) :
    parse m = some p.packageInfo ∧ parseLock l = some p.graph ∧
    p.binary = join dir p.packageInfo.path ∧ p.cfg = t ∧
    (name = none ∨ name = some p.packageInfo.binary) ∧
    (∃ s, settings cfg = some s ∧ flags t s env = some p.options) ∧
    ∃ deps, bindRoot p.packageInfo p.graph = some deps ∧ p.inputs = active t.family deps := by
  simp only [plan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨_,_,pkg,pkgRead,_,chosen,graph,graphRead,deps,bound,s,config,options,used,rfl⟩ := hit
  refine ⟨pkgRead,graphRead,rfl,rfl,?_,⟨s,config,used⟩,deps,bound,rfl⟩
  simp [guard,show (failure : Option Unit) = none from rfl] at chosen
  exact if h : name = none then .inl h else .inr (chosen h)

end Independent.Cargo.Inputs
