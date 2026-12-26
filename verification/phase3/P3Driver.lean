import P3Load
import ThorGrammarProject

/- Canonical selection witness. Its inputs are the grouped command, the
   original files and the failure rules of the operational reader. No
   syntax tree, bounds table or artifact can be chosen by a proof. -/
namespace Production.Load.Bound
open PartC Physical
open ThorShipReads (World run capture)
open ThorFrontDiscovery (Image Entry)
set_option autoImplicit false

def options (p : Platform) (src : Origins.Prepared) : Load.Options :=
  let opts := src.settings p
  let help := src.command.flags.any (["--help","-h","-help","-full"].contains ·)
  ⟨src.root,opts.tool,opts.flags,opts.collections,help,true⟩

-- The package name is a token of the selected physical file. Ignore
-- strings and unrelated comments, including marker text on another line.
def suffix (u : Frontend.Unit) : Option ThorInput.Bytes := do
  let kw::name::semi::_ := u.pieces | none
  guard (ThorFrontParse.txt kw == "package" && ThorFrontParse.isName name &&
    ThorFrontParse.txt semi == ";")
  return u.file.raw.drop (name.pos + name.text.length)

def native (compat : Bool) (u : Frontend.Unit) : Bool :=
  compat || !ThorFrontParse.thorMode u.file.name false ||
    (suffix u).any ThorGrammarProject.usesMarker

def policy (compat : Bool) (img : Image) (e : Entry) :
    Option (Option (String × Bool)) := do
  let some u ← Frontend.select img e | return none
  return some (Origins.key e.dir e.name, native compat u)

def table (cmd : Argv.Command) (img : Image) (sources : List Entry) :=
  (sources.mapM (policy (cmd.has "--odin-compatible") img)).map List.reduceOption

-- There is no implicit asset import at selection. Include all SDK
-- bytes in assemble. Publication has its own resource read task.
def settings (argv : List String) (job : ThorShipInput.Request) (sources : List Entry) :
    ThorShipReads.Task Settings :=
  match Argv.parse argv, Imports.setup job with
  | some command,some img =>
    match table command img sources with
    | some bounds => .done ⟨bounds,[]⟩
    | none => .fail
  | _,_ => .fail

abbrev Early := Platform → Origins.Prepared → Locals.Problem → ThorShipReads.Task Locals.Failure

-- Render a known rejection only. An unavailable read or missing
-- diagnostic has no evidentiary value in the terminal obligations.
def render (c : Cause) : Notice :=
  ⟨c.phase,c.rule,c.location,c.related,"Thor: " ++ c.rule⟩

def report (fail : Early) (p : Platform) (x : Input) (whereAt : Locals.Problem) :
    List Notice :=
  let w := effective x
  let issues := do
    let src ← run w (Origins.prepare p (Origins.request x))
    let some (first,others) ← run w (fail p src whereAt) | none
    return (first::others).map render
  issues.getD []

def driver (fail : Early) : Driver where
  options p _ src := .done (options p src)
  settings := settings
  failure := report fail

-- The journal is exactly the original preparation, not just a
-- second parse that happens to give the same selected root.
theorem observe (fail : Early) (p : Platform) (req : Origins.Request) (w : World) :
    capture w (acceptedOptions (driver fail) p req) =
      (capture w (Origins.prepare p req)).map (fun r => (options p r.1,r.2)) := by
  unfold acceptedOptions
  generalize Origins.prepare p req = t
  induction t with
  | fail => rfl
  | done src => simp [driver,options,ThorShipReads.bind,capture]
  | ask q k ih =>
    simp only [ThorShipReads.bind,capture]
    cases w q with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,ih]
      cases capture w (k v) <;> rfl

theorem causes (fail : Early) (p x problem) {src c cs}
    (prep : run (effective x) (Origins.prepare p (Origins.request x)) = some src)
    (bad : run (effective x) (fail p src problem) = some (some (c,cs))) :
    (report fail p x problem).map cause = c::cs := by
  simp [report,prep,bad,List.map_map,show cause ∘ render = id from rfl]
  rfl

theorem fromSource {fail : Early} {p x problem n} (h : n ∈ report fail p x problem) :
    ∃ src c cs, run (effective x) (Origins.prepare p (Origins.request x)) = some src ∧
      run (effective x) (fail p src problem) = some (some (c,cs)) ∧
      cause n ∈ c::cs ∧ n.message ≠ "" := by
  cases prep : run (effective x) (Origins.prepare p (Origins.request x)) with
  | none => simp [report,prep] at h
  | some src =>
    cases bad : run (effective x) (fail p src problem) with
    | none => simp [report,prep,bad] at h
    | some outcome =>
      cases outcome with
      | none => simp [report,prep,bad] at h
      | some pair =>
        rcases pair with ⟨c,cs⟩
        refine ⟨src,c,cs,rfl,bad,?_,?_⟩
        · rw [← causes fail p x problem prep bad]
          exact List.mem_map_of_mem h
        · have mem : n ∈ (c::cs).map render := by simpa [report,prep,bad] using h
          obtain ⟨origin,_,rfl⟩ := List.mem_map.mp mem
          simp [render]

end Production.Load.Bound
