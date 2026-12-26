import ThorScalarDelivery

/- Ordinary, normalized file requests. Interpret the admitted typed options
   separately from the actual spelling tests in Project::scalar_file. -/
namespace ThorScalarDriver
open ThorScalar ThorScalarDelivery ThorBoundary

def spell : Flag → String
  | .object => "-build-mode:obj"
  | .noEntry => "-no-entry-point"
  | .singleModule => "-use-single-module"
  | .out path => "-out:" ++ path
  | .speed => "-o:speed"
  | .size => "-o:size"
  | .plain => "-o:none"
  | .noAssert => "-disable-assert"
  | .noBounds => "-no-bounds-check"
  | .noTypeAssert => "-no-type-assert"
  | .other => "<other>"

def choices : List (List Flag) :=
  [[.object,.noEntry,.singleModule],[.speed,.size,.plain,.noAssert],[.noBounds,.noTypeAssert]]

def accepts (s : String) :=
  "-out:".toList.isPrefixOf s.toList || (choices.flatten.map spell).contains s

def recognize (options : List String) : Option Bool :=
  let object := options.contains (spell .object)
  if options.all accepts && (object == options.contains (spell .noEntry))
  then some object else none

theorem acceptance (f : Flag) : accepts (spell f) = (f != .other) := by
  cases f
  case out path =>
    simp [accepts,spell,String.toList_append,List.isPrefixOf]
  all_goals decide +kernel

theorem mode (f : Flag) :
    (spell .object == spell f) = (.object == f) ∧
    (spell .noEntry == spell f) = (.noEntry == f) := by
  cases f
  case out path =>
    have neq (x y : String) (ne : x.toList.take 5 ≠ y.toList.take 5) : (x == y) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun eq => ne (by rw [eq])
    have eq : (spell (.out path)).toList.take 5 = "-out:".toList := by
      simp [spell,String.toList_append,show "-out:".toList = ['-', 'o', 'u', 't', ':'] by decide]
    constructor
    · apply neq; rw [eq]; decide
    · apply neq; rw [eq]; decide
  all_goals decide +kernel

theorem decode (fs : List Flag) :
    (fs.map spell).all accepts = fs.all (· != .other) ∧
    (fs.map spell).contains (spell .object) = fs.contains .object ∧
    (fs.map spell).contains (spell .noEntry) = fs.contains .noEntry := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    simp only [List.map_cons,List.all_cons,List.contains_cons,acceptance,
      (mode f).1,(mode f).2,ih.1,ih.2.1,ih.2.2]
    simp only [and_self]

theorem selected {r : Request} (ok : ordinary r) :
    recognize (r.flags.map spell) = some r.object := by
  simp only [ordinary,Bool.and_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨allowed,obj,no⟩ := decode r.flags
  simp only [recognize,allowed,obj,no,ok.1.1,ok.1.2,ok.2]
  simp

-- Driver execution uses only the concrete flag tests, source length and
-- parser. The fallback is arbitrary and need not be successful.
def start (other : Fallback) (r : Request) (s : Bytes) : Option Bytes :=
  match recognize (r.flags.map spell) with
  | none => other r s
  | some lib =>
    if s.length > 65536 then other r s
    else match ThorScalarRust.execute lib s with
      | none => other r s
      | some out => consume r (command r) (publish r.history r.file out)

theorem dispatch {r s} (ok : domain r s) (fallback) :
    start fallback r s = build fallback r s := by
  have route := selected ok.1
  have mode : r.flags.contains .object = r.object := by
    have opts := ok.1
    simp only [ordinary,Bool.and_eq_true_iff,beq_iff_eq] at opts
    exact opts.1.2
  rw [start,build,route,mode]
  simp [ok.1,ok.2.1,Nat.not_lt.mpr ok.2.1]
  cases ThorScalarRust.execute r.object s <;> rfl

theorem production {w} (width : 32 ≤ w) (World : Type) (other : Fallback) :
    Correct (source w World) (target w World) (start other) := by
  intro r s ok
  rw [dispatch ok]
  exact ordinary_build width World other r s ok

def alternatives :=
  String.intercalate " |\n" (choices.map fun row => "                " ++
    String.intercalate " | " (row.map fun f => "\"" ++ spell f ++ "\""))

-- check_vet_proof feeds the corresponding production excerpts to the
-- kernel. The option alternatives are generated from the same choices
-- used in recognize. Fixed host operations remain explicit review points.
def selectText := r###"    let loaded = match Project::start(options)? {
        thor_compiler::project::Prepared::Built(status) => return Ok(status),
        thor_compiler::project::Prepared::General(project) => project,
    };
"###

def startText := r###"    pub fn start(options: Options) -> Result<Prepared> {
        let mut project = Self::prepare(options)?;
        if let Some(target) = project.scalar_file()? {
            return project.compile(&target).map(Prepared::Built);
        }
        project.load_sources().map(Prepared::General)
    }
"###

def routeText := r###"    fn scalar_file(&mut self) -> Result<Option<PathBuf>> {
        let o = &self.options;
        if !self.file_entry || o.command != "build" || o.entry.extension().is_none_or(|s| s != "thor")
            || o.odin_compatible || o.native_policy_probe || o.native_policy_only || o.maps
            || o.editor_info || o.vet.is_some() || !o.overlays.is_empty() || self.memory.enabled()
            || o.cache_report || o.clear_cache || o.entry.starts_with(o.root.join("runtime"))
            || o.entry.ancestors().any(|p| p.join("thor-manifest.json").is_file())
            || !o.flags.iter().all(|s| s.starts_with("-out:") || matches!(s.as_str(),
"### ++ alternatives ++ r###"))
        {
            return Ok(None);
        }
        let library = o.flags.iter().any(|s| s == "-build-mode:obj");
        if library != o.flags.iter().any(|s| s == "-no-entry-point")
            || fs::metadata(&o.entry)?.len() > 65536
        {
            return Ok(None);
        }
        let raw = crate::platform_io::read(&o.entry)?;
        let Some(bytes) = scalar::translate(&raw, library) else { return Ok(None) };
        if o.entry.starts_with(&self.destination) {
            return Err(Error::new("output directory cannot contain original source files"));
        }
        let old = self.previous_outputs()?;
        self.backend_runtime = runtimeview::prepare(&o.root, false)?;
        self.collections.insert("__thor_runtime".into(), o.root.join("runtime"));
        self.collections.insert("__thor_project".into(), self.destination.clone());
        let target = self.destination.join(self.generated_file(&o.entry)?);
        self.publish_files(old, BTreeMap::from([(target.clone(), bytes)]), &BTreeMap::new(), Some(&target))?;
        crate::profile::count("emit.scalar_files", 1);
        Ok(Some(target))
    }

"###

def retirementText := r###"            let live = files.keys().chain(links.keys()).chain([&manifest_path])
                .map(|path| published_id(path)).collect::<std::io::Result<HashSet<_>>>()?;
            for (_, path) in obsolete {
                // Parent links can change while the SDK is materialized.
                if self.validate_output(&path).is_ok() && (path.is_file() || sdkmirror::is_link(&path)) {
                    if live.contains(&published_id(&path)?) {
                        continue;
                    }
                    sdkmirror::remove_file_or_link(&path)?;
                }
            }
"###

def backendText := r###"        command.arg(delivery_plan::verb(action, self.frontend.test)).arg(target);
        if self.file_entry {
            command.arg("-file");
        }
        let effective_flags = self
            .native_override
            .clone()
            .unwrap_or_else(|| self.native_flags());
        command.args(&effective_flags);
"###

end ThorScalarDriver
