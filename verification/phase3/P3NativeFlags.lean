import P3RoutingProofs

/- Command projection for the regular project driver. The evidence still
   has to identify the selected installation, roots and policy pass.
   None of these parameters supplies a replacement user argument vector. -/
namespace Production.Delivery.Routing.Flags
open PartC
open ThorShipPlan (Action)
set_option autoImplicit false

inductive App where
  | absent
  | layout (value : String)
  | source (path : String)
  deriving DecidableEq

def App.flags : App → List String
  | .absent => []
  | .layout v => ["-define:THOR_APP_LAYOUT=" ++ v]
  | .source p => ["-define:THOR_APP_SOURCE_ROOT=" ++ p]

structure Inputs where
  -- The driver has already merged the collection map. The order is
  -- significant. Foreign resource bindings are appended afterwards.
  roots : Collections.Roots := []
  support : Option String := none
  runtime : String
  installed : String
  foreignRoots : Collections.Roots := []
  app : App := .absent
  policyChecked : Bool := false
  noSanitize : Bool := false
  -- Present only after the platform, tool, resource and existing
  -- linker settings have established the bundled runtime is needed.
  clangResource : Option String := none
  environment : List (String × String) := []
  output : String
  raw : Bool := false
  -- The publishing service has a separate final packaging command.
  published : Option (List String) := none
  deriving DecidableEq

def value (flags : List String) (key fallback : String) :=
  ((flags.find? (·.startsWith key)).map (fun f => String.ofList (f.toList.drop key.length))).getD fallback

def quote (dir : String) :=
  let chars := dir.toList.flatMap fun c =>
    if c == '\\' || c == '"' then ['\\',c] else [c]
  String.ofList ('"'::chars ++ ['"'])

def linker (flags : List String) (resource : String) :=
  let previous := value flags.reverse "-extra-linker-flags:" ""
  "-extra-linker-flags:" ++ previous ++ " -resource-dir=" ++ quote resource

def instrumentation (os : String) (i : Image) (src : Inputs) : List String :=
  let flags := i.settings.flags
  let target := value flags "-target:" ""
  let native := (os == "darwin" || os == "macos") &&
    (target.isEmpty || target.startsWith "darwin_")
  let mode := value flags "-build-mode:" "exe"
  let executable := [Action.build,.run,.test,.publish].contains i.action &&
    (mode == "exe" || mode == "test") && !flags.contains "-no-entry-point"
  let automatic := flags.contains "-debug" && !src.noSanitize &&
    !flags.any (·.startsWith "-sanitize:")
  if native && executable && (automatic || flags.contains "-sanitize:address") then
    (if automatic then ["-sanitize:address"] else []) ++
    (if flags.contains "-use-single-module" || flags.contains "-use-separate-modules"
     then [] else ["-use-single-module"]) ++
    (if flags.any (·.startsWith "-linker:") then []
     else src.clangResource.toList.map (linker flags))
  else []

def keep (act : Action) (merged : Bool) (flag : String) :=
  !(flag.startsWith "-collection:" ||
    (merged && flag.startsWith "-extra-linker-flags:") ||
    flag == "-json-errors" || flag == "-keep-executable" ||
    (act == .strip && flag == "-keep-temp-files"))

def retained (checked : Bool) (flag : String) :=
  !(checked && (flag.startsWith "-vet" || flag.startsWith "-strict-style"))

def relocated (src : Inputs) (root : String × String) :=
  let base := if root.1 == "thor" then
      ((src.support.bind (src.roots.lookup ·)).getD root.2) else root.2
  (root.1,if base == src.runtime then src.installed else base)

def roots (src : Inputs) :=
  (src.roots.map (relocated src) ++ src.foreignRoots).map Odin.flag

def project (os : String) (i : Image) (src : Inputs) :=
  let extra := instrumentation os i src
  let merged := extra.any (·.startsWith "-extra-linker-flags:")
  let user := i.settings.flags.filter (keep i.action merged)
  (extra ++ user ++ roots src ++ src.app.flags).filter (retained src.policyChecked)

def select (os : String) (i : Image) (src : Inputs) :=
  if i.action == .publish then src.published.getD (project os i src)
  else project os i src

structure Integration where
  inputs : Platform → Bundle → Inputs
  observe : Attempt → Nat → ThorShipCall.Call → Bundle → Feedback

def options (s : Integration) (p : Platform) (b : Bundle) : NativeOptions :=
  let cfg := s.inputs p b
  let flags := ((parse b.flags).map fun i => select p.host.1 i cfg).getD []
  ⟨flags,cfg.environment,cfg.output,cfg.raw⟩

def adapter (s : Integration) : Adapter := ⟨options s,s.observe⟩
def bind (s : Integration) : Backend := backend (adapter s)

-- Recover the original argument order, with all duplicates. Neither
-- auxiliary paths nor publishing settings can replace these operands.
theorem ordinary (os : String) (src : Inputs) {i : Image} (ordinary : i.action ≠ .publish) :
    let extra := instrumentation os i src
    let merged := extra.any (·.startsWith "-extra-linker-flags:")
    let accept := retained src.policyChecked
    select os i src = extra.filter accept ++
      (i.settings.flags.filter (keep i.action merged)).filter accept ++
      (roots src).filter accept ++ src.app.flags.filter accept := by
  simp only [select,beq_eq_false_iff_ne.mpr ordinary,Bool.false_eq_true,ite_false,
    project,List.filter_append]

theorem cannotOverride {i : Image} (os : String) (src : Inputs) (override : List String)
    (regular : i.action ∈ [Action.build,.run,.vet]) :
    select os i {src with published := some override} = select os i src := by
  have different : i.action ≠ .publish := by intro e; simp [e] at regular
  rw [ordinary os _ different,ordinary os _ different]
  rfl

theorem request {s : Integration} {a b y}
    (success : execute (sender (bind s)) a b = .done y) :
    ∃ i, parse b.flags = some i ∧ Sent i y ∧
      ((bind s).request a.platform b).2.flags = select a.platform.host.1 i (s.inputs a.platform b) := by
  obtain ⟨i,hit,_,_,ran⟩ := sent (api := adapter s) success
  obtain ⟨j,hit',_,req,_,_⟩ := fromBundle (api := adapter s) success
  cases Option.some.inj (hit.symm.trans hit')
  refine ⟨i,hit,ran,?_⟩
  unfold bind
  rw [req]
  simp only [adapter,options,hit,Option.map_some,Option.getD_some,Image.config]

end Production.Delivery.Routing.Flags
