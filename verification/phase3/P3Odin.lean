import P3Entry
import P3Input
import P3Collections

/- The same native semantics handles an actual launch and an independent
   reading of the delivered bytes. A direct reading receives no Thor
   program, translator transcript, expected diagnostics or repair pass.
   The only effect of looking for a manifest is to locate a directory. -/
namespace Production.Odin
open PartC
open ThorShipCall (Call)
open ThorShipReads (run)
set_option autoImplicit false

inductive Paths where
  | bare
  | collections
  deriving DecidableEq

def name : Start.Root → String
  | .file file | .directory file => file

def mode : Start.Root → List String
  | .file _ => ["-file"]
  | .directory _ => []

-- Finite list of enclosing directories, innermost first. A returned
-- package may be nested under the output root. The bound is the number
-- of characters in the original key, independent of any compiler limit.
def parents (win : Bool) (dir : String) : Nat → List String
  | 0 => []
  | n+1 =>
    let up := (Origins.components win dir).1
    dir :: (if up.isEmpty || up.length ≥ dir.length then [] else parents win up n)

def directories (win : Bool) (r : Start.Root) :=
  let dir := match r with
    | .file file => (Origins.components win file).1
    | .directory d => d
  parents win dir (dir.length+1)

def locate : List String → ThorShipReads.Task String
  | [] => .fail
  | d::ds => .ask (.file d "thor-manifest.json") fun
    | .data _ => .done d
    | .missing => locate ds
    | _ => .fail

theorem located {w paths dir} (found : run w (locate paths) = some dir) :
    dir ∈ paths ∧ ∃ raw, w (.file dir "thor-manifest.json") = some (.data raw) := by
  induction paths with
  | nil => contradiction
  | cons d ds ih =>
    simp only [locate,run,Option.bind_eq_some_iff] at found
    obtain ⟨answer,reply,result⟩ := found
    cases answer <;> try contradiction
    · exact ⟨List.mem_cons_of_mem _ (ih result).1,(ih result).2⟩
    · change some d = some dir at result
      cases result
      exact ⟨List.mem_cons_self,_,reply⟩

theorem noManifestOptions {w v : ThorShipReads.World}
    (same : ∀ path, (w (.file path "thor-manifest.json")).map (fun x =>
        match x with | .data _ => ThorShipReads.Value.data [] | _ => x) =
      (v (.file path "thor-manifest.json")).map (fun x =>
        match x with | .data _ => ThorShipReads.Value.data [] | _ => x)) (paths) :
    run w (locate paths) = run v (locate paths) := by
  induction paths with
  | nil => rfl
  | cons d rest ih =>
    specialize same d
    simp only [locate,run]
    cases a : w (.file d "thor-manifest.json") <;>
      cases b : v (.file d "thor-manifest.json") <;> simp [a,b] at same ⊢
    rename_i x y
    cases x <;> cases y <;> simp_all [run]

-- Input roots are presented in lookup order, most recent first.
-- Never print a duplicate key or promote an earlier shadowed binding.
def unique (roots : Collections.Roots) :=
  (roots.map Prod.fst).eraseDups.filterMap fun k => (roots.lookup k).map (k,·)

def flag (kv : String × String) := "-collection:" ++ kv.1 ++ "=" ++ kv.2

def supplied (policy : Options) (lib dir : String) :=
  let named := unique policy.collections
  let roots := named.map fun pair =>
    if pair.1 == "thor" && !(policy.flags.filterMap Argv.collection).any (fun kv => kv.1 == "thor")
    then ("thor",lib) else pair
  Collections.standard roots lib dir

def nativeFlags (opts : Options) :=
  let flags := opts.flags.filter (fun s => !(s.startsWith "-collection:"))
  if opts.command == "test" then flags ++ ["-build-mode:test"] else flags

def action (opts : Options) :=
  if opts.command == "transpile" then Argv.verb opts.flags
  else ThorShipPlan.verb opts.command (opts.command == "test" || opts.flags.contains "-build-mode:test")

def call (r : Start.Root) (opts : Options) (roots : Collections.Roots) : Call :=
  (opts.tool,action opts :: name r :: (mode r ++ nativeFlags opts ++ roots.map flag),[])

def direct (policy : Paths) (p : Platform) (r : Start.Root) (opts : Options) :
    ThorShipReads.Task Call :=
  match policy with
  | .bare => .done (opts.tool,action opts :: name r ::
      (mode r ++ opts.flags ++ if opts.command == "test" then ["-build-mode:test"] else []),[])
  | .collections =>
    match p.resources (.tool "thor/backend-runtime") with
    | some (.resolved lib) =>
      ThorShipReads.bind (locate (directories (p.host.1 == "windows") r)) fun dir =>
        .done (call r opts (supplied opts lib dir))
    | _ => .fail

-- This is the trusted Odin interface. Initial files and further reads
-- are physical data. Some none denotes native source rejection. Failure
-- to read a dependency is not by itself evidence of rejection.
abbrev Engine := Platform → String → Call → Tree → ThorShipReads.Task (Option Program)

def interpret (policy : Paths) (engine : Engine) : Start.Interpret := fun p req files =>
  match req.mode with
  | .invoked cwd c => engine p cwd c files
  | .image opts =>
    ThorShipReads.bind (direct policy p req.root opts) fun c => engine p opts.cwd c files

theorem independent {policy engine p r opts files w result}
    (judged : run w (interpret policy engine p ⟨r,.image opts⟩ files) = some result) :
    ∃ c, run w (direct policy p r opts) = some c ∧
      run w (engine p opts.cwd c files) = some result ∧ c.1 = opts.tool ∧ c.2.2 = [] ∧
      ∃ flags, c.2.1 = action opts :: name r :: (mode r ++ flags) := by
  simp only [interpret,ThorShipReads.chain,Option.bind_eq_some_iff] at judged
  obtain ⟨cmd,selected,checked⟩ := judged
  refine ⟨cmd,selected,checked,?_⟩
  cases policy with
  | bare =>
    simp only [direct,run,Option.some.injEq] at selected
    subst cmd
    exact ⟨rfl,rfl,opts.flags ++ (if opts.command == "test" then ["-build-mode:test"] else []),by simp⟩
  | collections =>
    simp only [direct] at selected
    split at selected
    · rename_i lib found
      simp only [ThorShipReads.chain,run,Option.bind_eq_some_iff,Option.some.injEq] at selected
      obtain ⟨dir,_,rfl⟩ := selected
      exact ⟨rfl,rfl,nativeFlags opts ++ (supplied opts lib dir).map flag,by simp [call]⟩
    · contradiction

theorem noRewrite (policy engine p r cwd c files) :
    interpret policy engine p ⟨r,.invoked cwd c⟩ files = engine p cwd c files := rfl

private def sample : Options := ⟨"/src","/odin","transpile",["-target:linux_arm64"],
  [("thor","src/lib"),("K","new"),("K","old"),("__thor_project","reserved")]⟩
example : directories false (.file "/p/gen/src/file.odin") = ["/p/gen/src","/p/gen","/p","/"] :=
  by decide +kernel
example : (supplied sample "/lib" "/p").lookup "K" = some "new" := by decide +kernel
example : (supplied sample "/lib" "/p").lookup "__thor_project_" = some "/p" := by decide +kernel
example : (supplied sample "/lib" "/p").lookup "thor" = some "/lib" := by decide +kernel
example : call (.file "a.odin") sample [("a","b=c")] =
    ("/odin",["check","a.odin","-file","-target:linux_arm64","-collection:a=b=c"],[]) :=
  by decide +kernel
example : run (Surface.contents [("p/inner/thor-manifest.json",[1]),("p/thor-manifest.json",[2])])
    (locate ["p/inner","p"]) = some "p/inner" := by decide +kernel

end Production.Odin
