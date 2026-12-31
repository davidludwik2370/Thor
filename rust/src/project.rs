use crate::{
    ast::{Source, Span},
    diagnostic::{Error, Result},
    digest::sha256,
    emit::Emitted,
    frontend::{atomic_write, bootstrap_with_probe, Frontend},
    lower::unquote,
    semantics::Resolver,
    VERSION,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    env, fs,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
};
#[path = "backend.rs"]
mod backend;
#[path = "delivery.rs"]
mod delivery;
#[path = "delivery_plan.rs"]
mod delivery_plan;
#[path = "scalar.rs"]
mod scalar;
#[path = "scalar_directory.rs"]
mod scalar_directory;
#[path = "evaluationexec.rs"]
mod evaluationexec;
#[path = "evaluationrequest.rs"]
mod evaluationrequest;
#[path = "evaluationinstall.rs"]
mod evaluationinstall;
pub(crate) use evaluationexec::capture as capture_command;
#[cfg(unix)]
pub use evaluationexec::{cancel_active_evaluation, evaluation_cancelled};
#[path = "nativefacts.rs"]
mod nativefacts;
#[path = "lifetimecache.rs"]
mod lifetimecache;
#[path = "dependencylookahead.rs"]
mod dependencylookahead;
#[path = "discoverywork.rs"]
mod discoverywork;
#[path = "noallocdiscovery.rs"]
mod noallocdiscovery;
#[path = "runtimeview.rs"]
mod runtimeview;
#[path = "sdkmirror.rs"]
mod sdkmirror;
#[path = "filelowering.rs"]
mod filelowering;
#[path = "nativechecks.rs"]
pub(crate) mod nativechecks;

#[derive(Clone)]
pub struct Options {
    pub odin_compatible: bool,
    /// Internal source-policy validation uses a syntax-preserving native view.
    pub native_policy_probe: bool,
    /// Internal reference-engine entry point; validate policies without running a program.
    pub native_policy_only: bool,
    pub command: String,
    pub entry: PathBuf,
    pub output: Option<PathBuf>,
    pub cache: Option<PathBuf>,
    pub odin: String,
    pub flags: Vec<String>,
    pub args: Vec<String>,
    pub no_cache: bool,
    pub json: bool,
    pub root: PathBuf,
    pub maps: bool,
    pub tracking: String,
    pub no_sanitize: bool,
    pub overlays: BTreeMap<PathBuf, String>,
    pub editor_info: bool,
    /// Zero leaves compile-time helper compilation and execution unlimited.
    pub run_timeout: std::time::Duration,
    pub comptime: crate::comptime::Mode,
    pub fn_safety: crate::fnsafety::Mode,
    pub clear_cache: bool,
    pub cache_report: bool,
    pub raw_diagnostics: bool,
    pub vet: Option<Vec<String>>,
    pub vet_apply: bool,
    pub vet_ask: bool,
    pub unverified: crate::unverified::Mode,
}
struct LoweringNotes {
    operation: Option<crate::semantics::Ref>,
    related: Vec<Value>,
}
#[derive(Clone)]
struct SourceFacts {
    sources: Vec<Source>,
    flags: Vec<String>,
    test: bool,
}
impl SourceFacts {
    fn same_flags(&self, flags: &[String], test: bool) -> bool {
        let relevant = |flag: &&String| !flag.starts_with("-out:")
            && flag.as_str() != "-keep-executable"
            && flag.as_str() != "-ignore-unused-defineables"
            && flag.as_str() != "-all-packages"
            && !(self.test && flag.as_str() == "-build-mode:test");
        self.test == test && self.flags.iter().filter(relevant).eq(flags.iter().filter(relevant))
    }
}
#[derive(Clone)]
struct IndexedSources {
    sources: Vec<Source>,
    index: crate::semantics::ResolverIndex,
}


impl IndexedSources {
    fn prefix_matches(&self, sources: &[Source]) -> bool {
        self.sources.len() <= sources.len() && self.sources.iter().zip(sources).all(|(old, current)| {
            crate::semantics::resolver_policy::same_source(old, current)
        })
    }
    fn can_extend(&self, sources: &[Source]) -> bool {
        if self.sources.len() >= sources.len() || !self.prefix_matches(sources) {
            return false;
        }
        let packages = self.sources.iter().filter_map(|source| source.path.parent()).collect::<HashSet<_>>();
        sources[self.sources.len()..].iter().all(|source| {
            source.path.parent().is_none_or(|path| !packages.contains(path))
        })
    }
}
pub struct Project {
    pub publish_layout: Option<String>,
    pub native_override: Option<Vec<String>>,
    pub collected_diagnostics: Option<std::cell::RefCell<Vec<Value>>>,
    pub options: Options,
    pub frontend: Frontend,
    pub sources: Vec<Source>,
    pub destination: PathBuf,
    #[cfg(unix)]
    output_lease: std::cell::RefCell<Option<delivery::Lease>>,
    pub outputs: BTreeMap<PathBuf, (usize, Emitted)>,
    pub emit_certificate: bool,
    pub errors: HashMap<String, String>,
    pub editor_info: Vec<Value>,
    fn_safety_diagnostics: Vec<Value>,
    pub(crate) fn_safety_proofs: Option<crate::fnsafety::Proofs>,
    contract_sites: Option<Box<crate::memory_verdict::ContractSites>>,
    pub evaluated: BTreeMap<crate::semantics::Ref, Value>,
    pub(crate) vet_constants: BTreeMap<crate::semantics::Ref, Value>,
    pub timings: BTreeMap<&'static str, f64>,
    pub specialized: crate::specialization::Cases,
    pub evaluation_scheduled: bool,
    pub evaluation_skips: BTreeMap<crate::semantics::Ref, bool>,
    pub evaluation_witnesses: BTreeMap<crate::semantics::Ref, String>,
    related: HashMap<String, LoweringNotes>,
    type_sites: HashMap<String, (crate::semantics::Ref, String)>,
    pure_error_sites: HashMap<String, crate::semantics::Ref>,
    pure_call_paths: BTreeMap<
        crate::semantics::Ref,
        BTreeSet<(crate::semantics::Ref, Vec<crate::semantics::Ref>)>,
    >,
    collections: BTreeMap<String, PathBuf>,
    common: PathBuf,
    file_entry: bool,
    memory: crate::memory::Memory,
    native_environment: BTreeMap<String, PathBuf>,
    backend_runtime: PathBuf,
    evaluation: Option<crate::evaluation::Plan>,
    type_probes: BTreeMap<crate::semantics::Ref, Vec<String>>,
    type_probe_imports: BTreeMap<usize, BTreeMap<String, String>>,
    source_facts: Option<SourceFacts>,
    resolver_index: std::cell::RefCell<Option<IndexedSources>>,
    resolver_state: std::cell::RefCell<Option<crate::semantics::ResolverSeed>>,
    permission_cache: std::cell::RefCell<crate::permissioncache::Cache>,
    // Parsed import frontiers are consumed in the original depth-first order.
    // Workers may finish in any order without changing source/evaluation order.
    parsed_imports: HashMap<(PathBuf, bool), Result<Source>>,
}
/// Canonical filesystem identity in a spelling accepted by native compiler flags.
/// Windows canonicalization adds verbatim prefixes even to ordinary short paths.
pub fn canonicalize(path: impl AsRef<Path>) -> std::io::Result<PathBuf> {
    std::fs::canonicalize(path).map(native_path)
}
fn native_path(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        use std::path::Prefix;
        let mut components = path.components();
        if let Some(Component::Prefix(prefix)) = components.next() {
            let mut ordinary = match prefix.kind() {
                Prefix::VerbatimDisk(drive) => PathBuf::from(format!("{}:", drive as char)),
                Prefix::VerbatimUNC(server, share) => {
                    let mut unc = PathBuf::from(r"\\");
                    unc.push(server);
                    unc.push(share);
                    unc
                }
                _ => return path,
            };
            ordinary.extend(components);
            return ordinary;
        }
    }
    path
}

pub fn absolute(path: &Path) -> Result<PathBuf> {
    let input = if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir()?.join(path)
    };
    if input.exists() {
        return Ok(crate::project::canonicalize(input)?);
    }
    if let Some(parent) = input.parent() {
        if parent.exists() {
            return Ok(crate::project::canonicalize(parent)?.join(
                input
                    .file_name()
                    .ok_or_else(|| Error::new("invalid output path"))?,
            ));
        }
    }
    let mut result = PathBuf::new();
    for part in input.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                result.pop();
            }
            other => result.push(other.as_os_str()),
        }
    }
    Ok(result)
}
fn reference_coordinates(suffix: &str) -> Option<(usize, usize, usize)> {
    let (line, column, length) = if let Some(rest) = suffix.strip_prefix('(') {
        let close = rest.find(')')?;
        let (line, column) = rest[..close].split_once([':', ','])?;
        (line, column, close + 2)
    } else {
        let rest = suffix.strip_prefix(':')?;
        let (line, rest) = rest.split_once(':')?;
        let column_end = rest.bytes().take_while(u8::is_ascii_digit).count();
        let delimiter = usize::from(rest.as_bytes().get(column_end) == Some(&b':'));
        (line, &rest[..column_end], line.len() + 2 + column_end + delimiter)
    };
    let line = line.trim().parse::<usize>().ok()?;
    let column = column.trim().parse::<usize>().ok()?;
    (line > 0 && column > 0).then_some((line, column, length))
}

// Odin prints forward slashes on Windows even when native paths use '\\'.
// Match known file spellings, rather than rewriting backslashes in user text.
fn diagnostic_paths(path: &Path, windows: bool) -> impl Iterator<Item = std::borrow::Cow<'_, str>> {
    let native = path.to_string_lossy();
    let forward = (windows && native.contains('\\'))
        .then(|| std::borrow::Cow::Owned(native.replace('\\', "/")));
    std::iter::once(native).chain(forward)
}

fn support_file(root: &Path, view: &Path, file: &Path) -> PathBuf {
    if !view.as_os_str().is_empty() {
        if let Ok(relative) = file.strip_prefix(view) {
            return root.join("runtime").join(relative);
        }
    }
    file.to_path_buf()
}

pub(crate) fn package_files(entry: &Path, skip_support_tests: bool, overlays: &BTreeMap<PathBuf, String>) -> Result<Vec<PathBuf>> {
    if entry.is_file() || overlays.contains_key(entry) {
        return Ok(vec![entry.to_path_buf()]);
    }
    let mut files = vec![];
    for item in fs::read_dir(entry)? {
        let item = item?;
        let path = item.path();
        if !item.file_type()?.is_file()
            || !path
                .extension()
                .is_some_and(|ext| ext == "thor" || ext == "odin")
        {
            continue;
        }
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        if skip_support_tests && (name.ends_with("_test.thor") || name.ends_with("_test.odin")) {
            continue;
        }
        files.push(crate::project::canonicalize(path)?);
    }
    for path in overlays.keys() {
        if path.parent() != Some(entry)
            || !path.extension().is_some_and(|ext| ext == "thor" || ext == "odin") {
            continue;
        }
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        if skip_support_tests && (name.ends_with("_test.thor") || name.ends_with("_test.odin")) {
            continue;
        }
        files.push(path.clone());
    }
    files.sort();
    files.dedup();
    Ok(files)
}
pub enum Prepared {
    General(Project),
    Built(i32),
}

// Compare after publication, when every current name exists. On Unix
// distinguish two links to the same SDK file from two spellings of one
// entry. Generated regular files have just been atomically replaced.
#[cfg(unix)]
fn published_id(path: &Path) -> std::io::Result<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::symlink_metadata(path)?;
    Ok((meta.dev(), meta.ino()))
}
#[cfg(not(unix))]
fn published_id(path: &Path) -> std::io::Result<PathBuf> {
    match canonicalize(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && sdkmirror::is_link(path) => Ok(path.to_owned()),
        other => other,
    }
}

impl Project {
    /// Attribute metadata and syntax destruction separately. Keep cleanup
    /// serial: concurrent frees contended with the host allocator in profiling.
    pub fn release(mut self) {
        let sources = std::mem::take(&mut self.sources);
        crate::profile::destroy("project.metadata_teardown", self);
        let _phase = crate::profile::span("project.syntax_teardown");
        drop(sources);
    }
    pub fn new(options: Options) -> Result<Self> {
        Self::prepare(options)?.load_sources()
    }
    /// Only the CLI may consume a closed file without constructing an arena.
    /// The library, publish and policy clients always receive full projects.
    pub fn start(options: Options) -> Result<Prepared> {
        let mut project = Self::prepare(options)?;
        if let Some(target) = project.scalar_file()? {
            return project.compile(&target).map(Prepared::Built);
        }
        project.load_sources().map(Prepared::General)
    }
    fn prepare(mut options: Options) -> Result<Self> {
        options.fn_safety = options.fn_safety.enforced(&options.flags);
        let _phase = crate::profile::span("project.load");
        options.entry = absolute(&options.entry)?;
        if !options.entry.exists() && !options.overlays.contains_key(&options.entry) {
            return Err(Error::new(format!(
                "source does not exist: {}",
                options.entry.display()
            )));
        }
        let file_entry = options.entry.is_file() || options.overlays.contains_key(&options.entry);
        if file_entry
            && !options
                .entry
                .extension()
                .is_some_and(|ext| ext == "thor" || ext == "odin")
        {
            return Err(Error::new(
                "a source file must have a .thor or .odin extension",
            ));
        }
        let (parser, odin, odin_root, probe) = bootstrap_with_probe(&options.root, &options.odin)?;
        let cache = options
            .cache
            .clone()
            .or_else(|| env::var_os("THOR_CACHE_DIR").map(PathBuf::from))
            .or_else(crate::diskcache::default_root)
            .unwrap_or_else(|| options.root.join(".thor-cache"));
        if options.clear_cache {
            crate::evaluationcache::EvaluationCache::new(&cache, true).clear();
            crate::frontend::clear_parser_cache(&cache);
        }
        let test = options.command == "test"
            || options.flags.iter().any(|flag| flag == "-build-mode:test");
        let target = options
            .flags
            .iter()
            .find_map(|flag| flag.strip_prefix("-target:"))
            .and_then(|target| target.split_once('_'))
            .map(|(os, arch)| (os.into(), arch.into()));
        let frontend = Frontend {
            workers: Default::default(),
            toolchain_probe: Some(probe),
            odin_syntax: options.native_policy_probe,
            normalized_cache: true,
            fingerprint: sha256(&fs::read(&parser)?),
            executable: parser,
            odin,
            odin_root,
            cache_dir: if options.no_cache { None } else { Some(cache) },
            test,
            target,
            project_name: options
                .entry
                .parent().filter(|_|file_entry).unwrap_or(&options.entry)
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned(),
        };
        let mut collections = BTreeMap::new();
        collections.insert("thor".into(), options.root.join("runtime"));
        for flag in &options.flags {
            if let Some(value) = flag.strip_prefix("-collection:") {
                let (name, path) = value
                    .split_once('=')
                    .ok_or_else(|| Error::new(format!("invalid collection flag: {flag}")))?;
                collections.insert(name.into(), absolute(Path::new(path))?);
            }
        }
        let base = options
            .entry
            .parent()
            .filter(|_| file_entry)
            .unwrap_or(&options.entry);
        let common = base.to_path_buf();
        let destination = absolute(&options.output.clone().unwrap_or_else(|| {
            env::current_dir()
                .unwrap_or_default()
                .join(".thor-rust-build")
                .join(&frontend.project_name)
        }))?;
        let mut memory = crate::memory::Memory::select(
            &options.command,
            &options.flags,
            if options.odin_compatible && options.tracking == "auto" { "off" } else { &options.tracking },
            options.no_sanitize || options.odin_compatible,
        )?;
        memory.bundled_linker_runtime(&options.root, &frontend.odin, &options.flags);
        Ok(Self {
            publish_layout: None,
            native_override: None,
            collected_diagnostics: None,
            memory,
            options,
            frontend,
            sources: vec![],
            destination,
            outputs: BTreeMap::new(),
            emit_certificate: false,
            errors: HashMap::new(),
            editor_info: vec![],
            fn_safety_diagnostics: vec![],
            fn_safety_proofs: None,
            contract_sites: None,
            evaluated: BTreeMap::new(),
            vet_constants: BTreeMap::new(),
            timings: BTreeMap::new(),
            specialized: BTreeMap::new(),
            evaluation_scheduled: false,
            evaluation_skips: BTreeMap::new(),
            evaluation_witnesses: BTreeMap::new(),
            related: HashMap::new(),
            type_sites: HashMap::new(),
            pure_error_sites: HashMap::new(),
            pure_call_paths: BTreeMap::new(),
            native_environment: BTreeMap::new(),
            backend_runtime: PathBuf::new(),
            evaluation: None,
            type_probes: BTreeMap::new(),
            type_probe_imports: BTreeMap::new(),
            source_facts: None,
            resolver_index: std::cell::RefCell::new(None),
            resolver_state: std::cell::RefCell::new(None),
            permission_cache: std::cell::RefCell::default(),
            #[cfg(unix)]
            output_lease: Default::default(),
            parsed_imports: HashMap::new(),
            collections,
            common,
            file_entry,
        })
    }
    fn load_sources(self) -> Result<Self> {
        let mut project = self;
        let entry = project.options.entry.clone();
        project.discover(&entry, &mut HashSet::new())?;
        if project.sources.is_empty() {
            return Err(Error::new(format!(
                "no .thor or .odin sources found: {}",
                entry.display()
            )));
        }
        if project.sources.iter().any(|source| {
            source.path.parent() == Some(project.options.root.join("runtime/app").as_path())
        }) && project.options.flags.iter().any(|flag| {
            flag.starts_with("-define:THOR_APP_SOURCE_ROOT=")
                || flag.starts_with("-define:THOR_APP_LAYOUT=")
        }) {
            return Err(Error::new(
                "THOR_APP_SOURCE_ROOT and THOR_APP_LAYOUT are reserved for thor:app.",
            ));
        }
        for source in &project.sources {
            if source.shared_native {
                continue;
            }
            let parent = source.path.parent().unwrap();
            while !parent.starts_with(&project.common) {
                if !project.common.pop() {
                    return Err(Error::new("source packages have no common directory"));
                }
            }
        }
        let mut support="__thor_runtime".to_string();
        while project.collections.contains_key(&support) {support.push('_');}
        project.collections.insert(support.clone(),project.options.root.join("runtime"));
        for source in &mut project.sources {
            source.collection_roots = project.collections.clone();
            if source.path.starts_with(project.options.root.join("runtime")) {
                source.collection_roots.insert("thor".into(),project.options.root.join("runtime"));
            }
            source.support_collection=support.clone();
        }
        Ok(project)
    }
    fn discover(&mut self, entry: &Path, visited: &mut HashSet<PathBuf>) -> Result<()> {
        let entry = absolute(entry)?;
        if !visited.insert(entry.clone()) {
            return Ok(());
        }
        for ancestor in entry.ancestors() {
            if ancestor.join("thor-manifest.json").is_file() {
                return Err(Error::new(format!(
                    "generated Odin is not a Thor input; use the original source: {}",
                    entry.display()
                )));
            }
        }
        let support_library =
            entry.starts_with(self.options.root.join("runtime")) && entry != self.options.entry;
        // User filenames do not determine test eligibility. The frontend
        // applies Odin's #+test tag. Only installation-owned runtime packages
        // omit their own unit-test sources from the compiler support view.
        let files = package_files(&entry, support_library, &self.options.overlays)?;
        let files = files.into_iter().filter(|path| !self.sources.iter().any(|s| s.path == *path))
            .collect::<Vec<_>>();
        self.parse_imports(files.iter().map(|path| (path.clone(), entry.is_dir())).collect());
        let mut imports = vec![];
        for path in files {
            let mut source = self.parsed_imports.remove(&(path.clone(), entry.is_dir()))
                .expect("requested parse result")?;
            source.shared_native = path.extension().is_some_and(|ext| ext == "odin")
                && path.starts_with(self.options.root.join("runtime"))
                && path != self.options.entry
                && path.parent() != Some(self.options.entry.as_path());
            if source.excluded {
                self.sources.push(source);
                continue;
            }
            for node in &source.nodes {
                if node.kind == "Import" {
                    let import = unquote(&node.op)?;
                    let directory = if let Some((collection, suffix)) = import.split_once(':') {
                        if collection=="thor" && path.starts_with(self.options.root.join("runtime")) {
                            Some(self.options.root.join("runtime").join(suffix))
                        } else {self.collections.get(collection).map(|base|base.join(suffix))}
                    } else {
                        Some(path.parent().unwrap().join(import))
                    };
                    if let Some(directory) = directory {
                        if !directory.exists() {
                            return Err(Error::at(&source,node.span,format!("imported package does not exist: {}",directory.display())));
                        }
                        imports.push(directory);
                    }
                }
            }
            self.sources.push(source);
        }
        let mut frontier = Vec::new();
        // A single import already uses the ordinary per-package batch. Only
        // inspect a frontier early when sibling packages can share workers.
        for import in imports.iter().filter(|_| imports.len() > 1) {
            let Ok(import) = absolute(import) else { continue; };
            if visited.contains(&import) { continue; }
            let support_library = import.starts_with(self.options.root.join("runtime"))
                && import != self.options.entry;
            // Discovery reports directory errors in its original order. A
            // failed speculative parse is likewise retained until consumed.
            if let Ok(files) = package_files(&import, support_library, &self.options.overlays) {
                frontier.extend(files.into_iter().map(|path| (path, import.is_dir())));
            }
        }
        self.parse_imports(frontier);
        for import in imports {
            self.discover(&import, visited)?;
        }
        Ok(())
    }
    fn parse_imports(&mut self, files: Vec<(PathBuf, bool)>) {
        let mut seen = HashSet::new();
        let pending = files.into_iter().filter(|key| seen.insert(key.clone())
            && !self.parsed_imports.contains_key(key)
            && !self.sources.iter().any(|source| source.path == key.0)).collect::<Vec<_>>();
        if pending.is_empty() { return; }
        let mut shared_frontend = self.frontend.clone();
        shared_frontend.normalized_cache = true;
        if shared_frontend.cache_dir.is_some() {
            shared_frontend.cache_dir = Some(crate::diskcache::default_root().unwrap_or_else(||self.options.root.join(".thor-cache")));
        }
        let parsed = crate::parallel::map(&pending, |(path, package)| {
            let frontend = if path.starts_with(self.options.root.join("runtime")) {
                &shared_frontend
            } else { &self.frontend };
            frontend.parse_overlay(path, *package, self.options.overlays.get(path).map(String::as_str))
        });
        self.parsed_imports.extend(pending.into_iter().zip(parsed));
    }
    /// Load the same source/type facts used by lowering, without generating or
    /// compiling output. The differential analysis harness uses this entry.
    // Reject ill-formed retained source before recursive type/effect
    // queries or the native checker try to expand it. Never follow
    // indirections, or assume a selection for a dependent when.
    fn check_formation(&self) -> Result<()> {
        use crate::{ast::NodeId, semantics::Ref};
        // SDK discovery can extend the collection roots. Avoid building a
        // soon-to-be-invalid index when formation needs only syntax.
        let lazy = std::cell::OnceCell::new();
        let resolver = || lazy.get_or_init(|| self.resolver());
        let retained = |at: Ref| {
            let s = &self.sources[at.file];
            s.ancestors(at.node)
                .all(|owner| match s.node(owner).kind.as_str() {
                    "When" => s
                        .role(owner, "cond")
                        .and_then(|node| resolver().condition(Ref { node, ..at }))
                        .and_then(|yes| s.role(owner, if yes { "body" } else { "else" }))
                        .is_some_and(|arm| s.is_descendant(at.node, arm) || at.node == arm),
                    "CompileSwitch" => false,
                    _ => true,
                })
        };
        let mut finished = HashSet::new();
        let mut active = HashSet::new();
        let mut stack = Vec::new();
        for (file, s) in self.sources.iter().enumerate() {
            if s.excluded || !s.thor {
                continue;
            }
            for (i, node) in s.nodes.iter().enumerate() {
                let at = Ref {
                    file,
                    node: NodeId(i),
                };
                if node.kind == "Return"
                    && s.ancestors(at.node)
                        // The parser represents a comprehension's element as a
                        // return from its own implicit body. An outer defer
                        // constrains only exits from the deferred statement.
                        .take_while(|&n| !matches!(s.node(n).kind.as_str(),
                            "Procedure" | "ComprehensionBody" | "Comprehension"))
                        .any(|n| s.node(n).kind == "Defer")
                    && retained(at)
                {
                    return Err(Error::at(s,node.span,"Cannot return from a deferred statement. Return from the enclosing procedure after the defer instead."));
                }
                if !matches!(node.kind.as_str(), "StructType" | "UnionType") || !retained(at) {
                    continue;
                }
                stack.push((at, false));
                while let Some((here, leaving)) = stack.pop() {
                    if leaving {
                        active.remove(&here);
                        finished.insert(here);
                        continue;
                    }
                    if finished.contains(&here) {
                        continue;
                    }
                    let source = &self.sources[here.file];
                    if source.excluded || !source.thor {
                        continue;
                    }
                    let n = source.node(here.node);
                    if !active.insert(here) {
                        return Err(Error::at(source,n.span,"Recursive value layout has no finite size. Use a pointer or slice for the recursive field."));
                    }
                    stack.push((here, true));
                    let child = |node| (Ref { node, ..here }, false);
                    match n.kind.as_str() {
                        "StructType" => {
                            if let Some(fields) = source.role(here.node, "fields") {
                                for &field in source.node(fields).children.iter().rev() {
                                    if let Some(ty) = source.role(field, "type") {
                                        stack.push(child(ty));
                                    }
                                }
                            }
                        }
                        "UnionType" => stack.extend(
                            source
                                .group(here.node, "variants")
                                .iter()
                                .copied()
                                .map(child),
                        ),
                        "ArrayType" if source.role(here.node, "len").is_some() => {
                            stack.extend(source.role(here.node, "elem").map(child))
                        }
                        "DynamicArrayType" if source.role(here.node, "capacity").is_some() => {
                            stack.extend(source.role(here.node, "elem").map(child))
                        }
                        "Paren" => stack.extend(source.role(here.node, "expr").map(child)),
                        "DistinctType" => stack.extend(source.role(here.node, "type").map(child)),
                        "Ident" | "Selector" => {
                            let r = resolver();
                            let Some(sym) = r.symbol(here).map(|id| &r.symbols[id]) else {
                                continue;
                            };
                            if !sym.constant || sym.parameter || sym.projection.is_some() {
                                continue;
                            }
                            let Some(node) = sym.value else { continue };
                            let target = Ref {
                                node,
                                ..sym.reference
                            };
                            if !retained(target) {
                                continue;
                            }
                            if active.contains(&target) {
                                return Err(Error::at(source,n.span,"Recursive value layout has no finite size. Use a pointer or slice for the recursive field."));
                            }
                            stack.push((target, false));
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some(r) = lazy.into_inner() {
            self.retain_resolver(r);
        }
        Ok(())
    }
    pub fn inspect_sources(&mut self) -> Result<()> {
        let _phase = crate::profile::span("analysis.inspect_sources");
        self.check_formation()?;
        self.discover_type_facts()?;
        self.discover_result_facts()?;
        self.discover_expression_facts()?;
        self.discover_call_facts()?;
        self.source_facts = Some(SourceFacts {
            sources: self.sources.clone(), flags: self.options.flags.clone(), test: self.frontend.test,
        });
        Ok(())
    }
    /// Detached replay needs the declarations acquired while following
    /// no-alloc call edges, as well as the ordinary type-query sources.
    pub fn inspect_record_inputs(&mut self) -> Result<()> {
        self.inspect_sources()?;
        self.check_no_alloc()
    }
    pub(crate) fn resolver(&self) -> Resolver<'_> {
        Self::resolver_for(&self.sources, &self.options.flags, &self.resolver_index, &self.resolver_state)
    }
    pub(crate) fn retain_resolver(&self, resolver: Resolver<'_>) {
        if resolver.can_freeze() {
            *self.resolver_state.borrow_mut() = Some(resolver.freeze());
        }
    }
    fn resolver_for<'a>(sources: &'a [Source], flags: &[String], index: &std::cell::RefCell<Option<IndexedSources>>,
        state: &std::cell::RefCell<Option<crate::semantics::ResolverSeed>>) -> Resolver<'a> {
        if let Some(resolver) = state.borrow_mut().take().and_then(|saved| saved.try_resume(sources, flags)) {
            return resolver;
        }
        let cached = index.borrow_mut().take();
        if let Some(cached) = cached {
            if cached.sources.len() == sources.len() && cached.prefix_matches(sources) {
                let resolver = Resolver::with_index(sources, flags, Some(&cached.index));
                *index.borrow_mut() = Some(cached);
                return resolver;
            }
            if cached.can_extend(sources) {
                let resolver = Resolver::extend_index(sources, flags, cached.index, cached.sources.len());
                *index.borrow_mut() = Some(IndexedSources {
                    sources: sources.to_vec(), index: resolver.syntax_index(),
                });
                return resolver;
            }
        }
        let resolver = Resolver::with_flags(sources, flags);
        *index.borrow_mut() = Some(IndexedSources {
            sources:sources.to_vec(), index:resolver.syntax_index(),
        });
        resolver
    }
    pub fn lower(&mut self) -> Result<PathBuf> {
        let _phase = crate::profile::span("lowering.total");
        let ready = self.source_facts.as_ref().is_some_and(|facts| {
            facts.same_flags(&self.options.flags, self.frontend.test) && facts.sources.len() == self.sources.len()
                && facts.sources.iter().zip(&self.sources).all(|(old, current)| {
                    crate::semantics::resolver_policy::same_source(old, current)
                })
        });
        if !ready {
            self.inspect_sources()?;
        } else {
            crate::profile::count("analysis.inherited_source_facts", 1);
        }
        if crate::unused_attributes::present(&self.sources) {
            let mut resolver = self.resolver();
            resolver.prepare_contexts();
            resolver.set_evaluations(self.evaluated.clone());
            if let Some(plan) = &self.evaluation {
                crate::specialization::Specializations::apply_bindings(&plan.bindings, &mut resolver);
            }
            crate::unused_attributes::validate(&mut resolver, false)?;
            self.retain_resolver(resolver);
        }
        if self.sources.iter().any(|s| s.thor && !s.excluded && (s.raw.contains("vet_ignore") || s.info["auto_parameters"].as_array().is_some_and(|p| !p.is_empty()))) {
            let mut resolver=self.resolver();
            resolver.prepare_contexts();
            crate::vet_attributes::validate(&resolver)?;
            crate::caller_metadata::validate(&mut resolver)?;
            self.retain_resolver(resolver);
        }
        if crate::scoped::present(&self.sources) {
            let mut resolver=self.resolver();
            resolver.prepare_contexts();
            resolver.set_evaluations(self.evaluated.clone());
            if let Some(plan)=&self.evaluation {crate::specialization::Specializations::apply_bindings(&plan.bindings,&mut resolver);}
            crate::scoped::validate(&mut resolver)?;
            self.retain_resolver(resolver);
        }
        let (callbacks_deferred, callback_instances) = if crate::purecallbacks::present(&self.sources) {
            let mut resolver = self.resolver();
            resolver.prepare_contexts();
            resolver.set_evaluations(self.evaluated.clone());
            if let Some(plan)=&self.evaluation {crate::specialization::Specializations::apply_bindings(&plan.bindings,&mut resolver);}
            let deferred=crate::purecallbacks::validate(&mut resolver,false)?;
            let instances = std::mem::take(&mut resolver.callback_instances);
            self.retain_resolver(resolver);
            (deferred, instances)
        } else {(false, Default::default())};
        let mut fn_safety_failure=None;
        { // Named-owner obligations also apply to unchecked builds.
            let mut resolver = self.resolver();
            resolver.prepare_contexts();
            resolver.set_evaluations(self.evaluated.clone());
            if let Some(plan) = &self.evaluation { crate::specialization::Specializations::apply_bindings(&plan.bindings, &mut resolver); }
            resolver.callback_instances = callback_instances.clone();
            let analysis = crate::fnsafety::analyze(&mut resolver, self.options.fn_safety, self.evaluation.as_ref());
            let contract_sites = if crate::memory_verdict::claim::present(&self.sources) {
                let collect = self.options.command != "vet"
                    && self.options.vet.as_ref().is_some_and(|checks| checks.iter().any(|s| matches!(s.as_str(), "lifetime" | "leak")))
                    && !self.options.flags.iter().any(|f| f == "-no-bounds-check");
                let checked = analysis.as_ref().ok().filter(|a| a.diagnostics.is_empty()).map(|a| &a.proofs);
                crate::memory_verdict::claim::validate(&mut resolver, collect, checked, self.evaluation.as_ref())
                    .map_err(|mut contract| {
                        // The caller may fail because its callee has no
                        // completed proof. Keep the callee's source diagnostic
                        // visible alongside the contract site in that case.
                        if let Err(failure) = &analysis {
                            contract.diagnostics.extend_from_slice(&failure.diagnostics);
                        }
                        contract
                    })?
            } else { None };
            self.retain_resolver(resolver);
            self.contract_sites = contract_sites;
            match analysis {
                Ok(analysis)=>{
                    self.fn_safety_diagnostics=analysis.diagnostics;
                    self.fn_safety_proofs=(self.options.fn_safety==crate::fnsafety::Mode::Strict).then_some(analysis.proofs);
                }
                Err(error)=>fn_safety_failure=Some(error),
            }
        }
        // Known permission/ownership violations retain their specific messages.
        // Never execute automatic or explicit evaluation after a failed proof.
        if fn_safety_failure.is_none() {self.schedule_evaluations()?;}
        self.check_no_alloc()?;
        self.backend_runtime = runtimeview::prepare(&self.options.root,self.options.native_policy_probe
            &&self.options.flags.iter().any(|flag|flag=="-vet-tabs"))?;
        let mut resolver = Self::resolver_for(&self.sources, &self.options.flags, &self.resolver_index, &self.resolver_state);
        resolver.set_evaluations(self.evaluated.clone());
        resolver.prepare_contexts();
        if let Some(plan) = &self.evaluation {
            crate::specialization::Specializations::apply_bindings(&plan.bindings, &mut resolver);
        }
        // A helper retains only part of these original files. Its caller checks
        // the full source contract after installing the condition results.
        if self.evaluation.is_none() && crate::unused_attributes::present(&self.sources) {
            crate::unused_attributes::validate(&mut resolver, true)?;
        }
        resolver.callback_instances = callback_instances;
        if callbacks_deferred || !self.evaluated.is_empty() {crate::purecallbacks::validate(&mut resolver,true)?;}
        crate::lower::prime_logical_constants(&mut resolver);
        if self.options.command == "vet" {
            self.vet_constants = crate::memory_verdict::numeric_facts(&resolver);
        }
        resolver.begin_symbol_queries();
        let mut privileges = self.permission_cache.borrow_mut().analyze(
            &mut resolver,
            &self.options.flags,
            self.options.editor_info,
            self.evaluation.as_ref(),
        );
        if privileges.validation_exhausted {
            return Err(Error::new(crate::vet::VALIDATION_BUDGET_EXHAUSTED));
        }
        crate::caller_metadata::validate_with_permissions(&mut resolver,Some(&privileges))?;
        self.editor_info = privileges.editor_info.clone();
        let mut purity = if let Some(plan) = &self.evaluation {
            if plan.requests.is_empty() {
                crate::purity::Purity::analyze_entries(&mut resolver, &plan.roots, &plan.entries)
            } else {
                crate::purity::Purity::analyze_calls(&mut resolver, &plan.requests)
            }
        } else {
            crate::purity::Purity::analyze(&mut resolver)
        };
        if let Some(plan) = &self.evaluation {
            // A fn value passed to a checked call is an entry even when its
            // invocation is indirect. Retained literals still need their body
            // proofs and owned-result lowering in the compile-time helper.
            let checked=&purity.checked;
            let callbacks = self.sources.iter().enumerate().flat_map(|(file, source)| {
                source.nodes.iter().enumerate().filter_map(move |(index, node)| {
                    let id=crate::ast::NodeId(index);
                    (node.kind=="Procedure" && node.data["pure"]==true && !checked.contains(&crate::semantics::Ref{file,node:id})
                        && plan.files.get(&source.path).is_some_and(|view| view.retains(source,id)
                            && source.role(id,"body").is_some_and(|body|view.retains(source,body))))
                        .then_some(crate::semantics::Ref{file,node:id})
                })
            }).collect::<Vec<_>>();
            let extra=crate::purity::Purity::analyze_from(&mut resolver,&callbacks);
            purity.checked.extend(extra.checked);
            purity.faults.extend(extra.faults);
            purity.gaps.extend(extra.gaps);
            for (call, targets) in extra.targets {purity.targets.entry(call).or_default().extend(targets);}
            purity.defaults.extend(extra.defaults);
            purity.call_paths.extend(extra.call_paths);
            purity.conditional.extend(extra.conditional);
            purity.parallel_callbacks.extend(extra.parallel_callbacks);
            purity.entry_roots.extend(extra.entry_roots);
        }
        if fn_safety_failure.is_some() {
            for root in purity.faults.keys() {purity.validate(&resolver,*root)?;}
            if let Some(error)=fn_safety_failure.as_ref() {
                if error.diagnostics.iter().any(|d|d["code"]=="thor/fn-safety"
                    && d["msgs"][0].as_str().is_some_and(|message|message.ends_with("because it performs I/O"))) {
                    return Err(fn_safety_failure.take().unwrap());
                }
            }
        }
        if let Some(plan) = &self.evaluation {
            for request in &plan.requests {
                purity.validate(&resolver, *request)?;
            }
        }
        if let Some(plan) = &self.evaluation {
            privileges
                .pure_faults
                .retain(|root, _| purity.checked.contains(root));
            privileges.unresolved.retain(|site, _| {
                plan.files
                    .get(&self.sources[site.file].path)
                    .is_none_or(|view| view.retains(&self.sources[site.file], site.node))
            });
        }
        let mut local_borrowing = crate::borrowlocals::Facts::analyze(&mut resolver, &purity);
        let borrowing = crate::borrowprogram::Model::prepare(&mut resolver, &purity)
            .emission(&mut resolver, &purity);
        local_borrowing
            .checks
            .retain(|site, _| !borrowing.covers(&resolver, *site));
        // In the ported domain, native checked variants enforce the reference
        // symbolic guards at the selected call. The earlier concrete summary
        // must not reject a generic/inactive path before those guards run.
        privileges
            .pure_faults
            .retain(|root, _| !borrowing.procedures.contains(root));
        privileges.unresolved.retain(|site, _| {
            !local_borrowing.covers(&resolver, *site) && !borrowing.covers(&resolver, *site)
        });
        self.pure_call_paths = purity.call_paths.clone();
        for (site, fault) in &purity.conditional {
            let source = &self.sources[site.file];
            let token = format!(
                "{}conditional_pure_error_{}_end",
                source.prefix,
                source.node(site.node).span.start
            );
            let notes=fault.related.iter().map(|reference|{
                let source=&self.sources[reference.file];let span=source.node(reference.node).span;
                let (line,column)=source.position(span.start);
                json!({"pos":{"file":source.path,"offset":span.start,"end_offset":span.end,"line":line,"column":column},
                    "msgs":["Required by this pure call; the selected implementation must obey pure function rules."]})
            }).collect();
            self.pure_error_sites.insert(token.clone(), *site);
            self.related.insert(
                token,
                LoweringNotes { operation: None, related: notes },
            );
        }
        for (root, faults) in &privileges.pure_faults {
            if let Some(fault) = faults.first() {
                let source = &self.sources[fault.operation.file];
                let mut error = Error::at(
                    source,
                    source.node(fault.operation.node).span,
                    &fault.message,
                );
                error.diagnostics[0]["related"]=json!(fault.related.iter().chain(std::iter::once(root)).map(|r|{
                    let s=&self.sources[r.file];let span=s.node(r.node).span;let (line,column)=s.position(span.start);
                    json!({"pos":{"file":s.path,"offset":span.start,"end_offset":span.end,"line":line,"column":column},"msgs":["Required by this pure call."]})
                }).collect::<Vec<_>>());
                return Err(error);
            }
        }
        if let Some((&site, &seed)) = privileges.borrowed_results.iter().next() {
            let source = &self.sources[site.file];
            let origin = &self.sources[seed.file];
            let span = origin.node(seed.node).span;
            let (line, column) = origin.position(span.start);
            let mut error = Error::at(source, source.node(site.node).span,
                "This fn cannot return borrowed storage. Explicitly clone the view or return an independently allocated result.");
            error.diagnostics[0]["related"] = json!([{"pos":{"file":origin.path,"offset":span.start,"end_offset":span.end,"line":line,"column":column},"msgs":["The returned value refers to this storage."]}]);
            return Err(error);
        }
        if let Some((site, _)) = privileges.unresolved.iter().next() {
            let source = &self.sources[site.file];
            return Err(Error::unsupported(
                source,
                source.node(site.node).span,
                "unresolved native generic slice branch specialization",
            ));
        }
        let mut diagnostic_workspace = None;
        if let Some(error) = fn_safety_failure.as_mut() {
            // A stack escape discovered by both analyses should retain the
            // same original call-chain diagnostic as the native purity guard.
            let mut explained_calls = Vec::new();
            for (site, message) in &borrowing.escapes {
                let position = crate::purediagnostics::position(&self.sources, *site);
                for diagnostic in &mut error.diagnostics {
                    if diagnostic["pos"] == position {
                        diagnostic["msgs"] = json!([message]);
                        self.pure_type_context(diagnostic, *site, false);
                        explained_calls.push(diagnostic["pos"].clone());
                    }
                }
            }
            error.diagnostics.retain(|d| !(d["code"] == "thor/fn-safety-unverified"
                && explained_calls.contains(&d["pos"])
                && d["msgs"][0].as_str().is_some_and(|msg| msg.starts_with("fn safety: cannot prove callee has unresolved safety obligations."))));
            // With an ill-typed program, missing type and ownership facts are
            // often consequences of a more specific native diagnostic. Generate
            // only a disposable check input. Evaluation was suppressed above.
            // A compile-time helper must always keep the original proof error.
            if self.evaluation.is_some() || (!error.diagnostics.iter().any(|d|d["code"]=="thor/fn-safety-unverified"
                    || d["code"]=="thor/fn-owner-cleanup" && !borrowing.checks.is_empty()) && purity.conditional.is_empty()) ||
                self.sources.iter().any(|s|s.thor && !s.excluded && s.info["features"].as_array().into_iter().flatten().any(|f|f["kind"]=="Run")) {
                return Err(fn_safety_failure.take().unwrap());
            }
            let scratch=nativechecks::Scratch::new()?;
            self.destination=canonicalize(&scratch.0)?.join("source");
            diagnostic_workspace=Some(scratch);
        }
        let standalone = self.options.command == "transpile" && self.evaluation.is_none()
            && self.options.overlays.is_empty() && fn_safety_failure.is_none();
        if standalone {
            sdkmirror::standalone_calls(&mut resolver, &mut purity)?;
        }
        let mut sdk = sdkmirror::SdkMirror::plan(
            &resolver,
            &purity,
            &mut self.collections,
            &self.destination,
            &self.options.overlays,
            (&self.options.root.join("runtime"), &self.backend_runtime),
            self.evaluation.as_ref(),
        )?;
        let first = self
            .sources
            .iter()
            .position(|source| {
                if self.file_entry {
                    source.path == self.options.entry
                } else {
                    source.path.parent() == Some(self.options.entry.as_path())
                }
            })
            .unwrap_or(0);
        let memory_map = format!("{}memory_map", self.sources[first].prefix);
        let mut memory_collection = "__thor_memory".to_string();
        while self.collections.contains_key(&memory_collection) {
            memory_collection.push('_');
        }
        if self.memory.enabled() {
            self.collections
                .insert(memory_collection.clone(), self.options.root.join("runtime"));
        }
        let mut paths = BTreeSet::new();
        let mut planned = vec![];
        let mut project_collection = "__thor_project".to_string();
        while self.collections.contains_key(&project_collection) {
            project_collection.push('_');
        }
        self.collections
            .insert(project_collection.clone(), self.destination.clone());
        let mut jobs=Vec::new();
        // Ordinary static callbacks also introduce a direct scheduler import,
        // including when the public call came through basic or another re-export.
        let parallel_source=self.options.root.join("runtime/parallel/pmap.thor");
        let lowering_imports=if purity.parallel_callbacks.is_empty() && !self.sources.iter().any(|s|s.path==parallel_source){vec![]}else{vec!["thor:parallel".to_string()]};
        let mut planning_error=None;
        for (file,source) in self.sources.iter().enumerate() {
            if source.shared_native && !sdk.adapts(&source.path) { continue; }
            match filelowering::Job::prepare(self,file,&sdk,&project_collection,&mut paths,&lowering_imports) {
                Ok(job)=>jobs.push(job),
                Err(error)=>{planning_error=Some(error);break;}
            }
        }
        let inputs=filelowering::Inputs::new(self,&privileges,&purity,&local_borrowing,
            &borrowing,&memory_collection,&memory_map);
        let results=if jobs.len()>1 && crate::parallel::workers()>1 && resolver.can_freeze() {
            let seed=crate::profile::Owned::new("analysis.resolver_teardown", resolver.freeze());
            crate::profile::count("emit.parallel_files",jobs.len() as u64);
            crate::parallel::map_with_local(&jobs,||seed.fork(),|worker,job|inputs.emit(worker,job))
        } else {
            let results = jobs.iter().map(|job|inputs.emit(&mut resolver,job)).collect();
            crate::profile::destroy("analysis.resolver_teardown", resolver);
            results
        };
        // Fold in source order, including any planning failure after this prefix.
        // No successful later worker can mask the first source's error.
        for (job,result) in jobs.into_iter().zip(results) {
            let output=result?;
            self.related.extend(output.related);
            self.type_sites.extend(output.type_sites);
            self.pure_error_sites.extend(output.pure_error_sites);
            self.errors.extend(output.errors);
            planned.push((self.destination.join(job.relative),(job.file,output.emitted)));
        }
        if let Some(error)=planning_error {return Err(error);}
        if self
            .sources
            .iter()
            .any(|source| source.path.starts_with(&self.destination))
        {
            return Err(Error::new(
                "output directory cannot contain original source files",
            ));
        }
        let old = self.previous_outputs()?;
        self.outputs = planned.into_iter().collect();
        self.memory.finish(
            &mut self.outputs,
            &self.sources,
            first,
            &memory_collection,
            &self.options.root,
            &memory_map,
        )?;
        if standalone {
            sdk.expose_packages(&self.destination, &project_collection,
                &self.sources[first].support_collection, &mut self.outputs)?;
        }
        self.native_environment = sdk.environment.clone();
        let _publish = crate::profile::span("emit.publish");
        let raw_sources: Vec<_> = self
            .sources
            .iter()
            .map(|source| {
                (
                    source.path.to_string_lossy().into_owned(),
                    source.raw.clone(),
                )
            })
            .collect();
        let mut files: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
        files.extend(sdk.replacements);
        let maps = self.options.maps || self.options.command == "transpile"
            || self.options.flags.iter().any(|flag| flag == "-debug");
        let outputs = self.outputs.iter().collect::<Vec<_>>();
        let artifacts = crate::parallel::map(&outputs, |(path, (_, emitted))| -> Result<_> {
            let _phase = crate::profile::span("emit.serialize");
            let mut artifacts = vec![((*path).clone(), emitted.text.as_bytes().to_vec())];
            if maps {
                let mut map = emitted.map_json(path, &raw_sources);
                map["generated_sha256"] = json!(sha256(emitted.text.as_bytes()));
                artifacts.push((
                    PathBuf::from(format!("{}.map.json", path.display())),
                    serde_json::to_vec(&map)?,
                ));
            }
            Ok(artifacts)
        });
        for artifacts in artifacts {
            files.extend(artifacts?);
        }
        if self.emit_certificate {
            files.insert(self.destination.join("thor-certificate.json"), self.translation_certificate()?);
        }
        let target = if self.file_entry {
            self.outputs
                .iter()
                .find(|(_, (file, _))| self.sources[*file].path == self.options.entry)
                .map(|(path, _)| path.clone())
                .ok_or_else(|| Error::new("entry file excluded by target"))
        } else {
            self.outputs
                .iter()
                .find(|(_, (file, _))| {
                    self.sources[*file].path.parent() == Some(self.options.entry.as_path())
                })
                .map(|(path, _)| path.parent().unwrap().to_path_buf())
                .ok_or_else(|| Error::new("entry package excluded by target"))
        }?;
        self.publish_files(old, files, &sdk.links, self.file_entry.then_some(target.as_path()))?;
        if let Some(mut failure)=fn_safety_failure {
            let mut command=Command::new(&self.frontend.odin);
            command.envs(&self.native_environment).arg("check").arg(&target);
            if self.file_entry {command.arg("-file");}
            let flags=self.native_flags();
            // This is an Odin check even when the user requested a build.
            // Build-only flags (including -o and -build-mode) otherwise
            // stop Odin before it reports the underlying source error.
            command.args(flags.iter().filter(|flag| {
                let name = flag.trim_start_matches('-').split(':').next().unwrap_or_default();
                crate::cli::catalog().native_flags.iter().find(|info| info.name == name)
                    .is_none_or(|info| info.commands.iter().any(|action| action == "check"))
            }));
            if !flags.iter().any(|f| f == "-no-entry-point") {
                // This auxiliary check diagnoses source expressions. Requiring
                // a main would hide the original error in library fragments.
                command.arg("-no-entry-point");
            }
            command.arg("-json-errors");
            if let Ok(output)=command.output() {
                if !output.status.success() && output.status.code().is_some() {
                    let packet=crate::compiler_output::decode(&output.stderr,false,crate::compiler_output::reporting(&flags));
                    if let Some(errors)=packet["errors"].as_array() {
                        let translated=self.translate(errors);
                        let definite:Vec<_>=translated.into_iter().filter(|d|d["type"]=="error" &&
                            d["pos"]["file"].as_str().is_some_and(|f|self.sources.iter().any(|s|s.thor && s.path==Path::new(f)))).collect();
                        if !definite.is_empty() {
                            // A more specific native type error can explain a proof
                            // gap. Keep independently established lifetime defects.
                            failure.diagnostics.retain(|d|d["code"]=="thor/fn-safety" || d["code"]=="thor/fn-owner-cleanup");
                            failure.diagnostics.extend(definite);
                        }
                    }
                }
            }
            drop(diagnostic_workspace);
            return Err(failure);
        }
        Ok(target)
    }
    pub fn set_evaluation(&mut self, plan: crate::evaluation::Plan) {
        self.evaluation = Some(plan);
    }
    fn discover_type_facts(&mut self) -> Result<()> {
        self.discover_type_facts_from(BTreeSet::new())
    }
    fn check_no_alloc(&mut self) -> Result<()> {
        if self.evaluation.is_some() || !crate::noalloc::present(&self.sources) {return Ok(());}
        let _phase=crate::profile::span("analysis.no_alloc");
        // Ordinary native-only syntax may not have requested SDK type facts.
        // Install directory identities without parsing any SDK package yet.
        for source in &mut self.sources {
            if ["base","core","vendor"].iter().all(|name|source.collection_roots.contains_key(*name)) {continue;}
            if let Some(root)=source.info["odin_root"].as_str().map(PathBuf::from) {
                for name in ["base","core","vendor"] {
                    source.collection_roots.entry(name.into()).or_insert_with(||root.join(name));
                }
            }
        }
        let mut inspected=BTreeSet::new();
        let mut discovery=noallocdiscovery::Discovery::default();
        let sdk_verified=std::rc::Rc::new(std::cell::Cell::new(false));
        loop {
            let mut resolver=self.resolver();
            resolver.prepare_contexts();
            resolver.set_evaluations(self.evaluated.clone());
            resolver.begin_symbol_queries();
            resolver.track_import_demands(true);
            let result=crate::noalloc::Check::analyze(&mut resolver,&inspected,sdk_verified.clone(),&self.options.overlays);
            let packages=resolver.demanded_packages().into_iter().filter(|p|
                !inspected.contains(p) && !self.sources.iter().any(|s|s.path.parent()==Some(p)))
                .collect::<BTreeSet<_>>();
            let demands=resolver.demanded_symbols();
            if packages.is_empty() && demands.is_empty() {self.retain_resolver(resolver);return result;}
            inspected.extend(packages.iter().cloned());
            self.retain_resolver(resolver);
            let before=self.sources.len();
            if !packages.is_empty() {self.discover_type_facts_from(packages)?;}
            discovery.load(self,&demands)?;
            if before==self.sources.len() {return result;}
        }
    }
    fn discover_type_facts_from(&mut self, packages: BTreeSet<PathBuf>) -> Result<()> {
        self.discover_type_facts_selected(packages, true)
    }
    fn discover_type_facts_selected(&mut self, mut packages: BTreeSet<PathBuf>, include_general: bool) -> Result<()> {
        let _phase = crate::profile::span("analysis.discover_types");
        let general = include_general && (self.options.comptime.aggressive() || self.sources.iter().any(|s| {
            s.nodes.iter().any(|n| {
                n.immutable
                    || n.data["pure"] == true
                    || matches!(n.kind.as_str(), "Run" | "Interpolation" | "OrPanic")
            }) || s.selections.iter().any(|selection| selection.wildcard)
                || s.info["ro_parameters"].as_array().is_some_and(|x| !x.is_empty())
                || s.info["scoped"].as_array().is_some_and(|x| !x.is_empty())
                || s.info["mut_parameters"]
                    .as_array()
                    .is_some_and(|rows| !rows.is_empty())
        }));
        // Even a plain selective import needs to distinguish live globals
        // from constants. Load only the selected SDK packages on that path.
        let selective = include_general && !general
            && self.sources.iter().any(|s| !s.selections.is_empty());
        if packages.is_empty() && !general && !selective {
            return Ok(());
        }
        let Some(odin_root) = self
            .sources
            .iter()
            .find_map(|s| s.info["odin_root"].as_str())
            .map(PathBuf::from)
        else {
            return Ok(());
        };
        let mut roots = self.collections.clone();
        let mut frontend = self.frontend.clone();
        frontend.normalized_cache = true;
        if frontend.cache_dir.is_some() {
            frontend.cache_dir = Some(crate::diskcache::default_root().unwrap_or_else(||self.options.root.join(".thor-cache")));
        }
        for name in ["base", "core", "vendor"] {
            roots
                .entry(name.into())
                .or_insert_with(|| odin_root.join(name));
        }
        if let Some(base) = roots.get("base").filter(|_| general) {
            let runtime = base.join("runtime");
            if runtime.join("core.odin").is_file() {
                packages.insert(runtime);
            }
        }
        for source in &self.sources {
            if (!general && (!selective || source.selections.is_empty()))
                || source.shared_native || source.path.starts_with(self.options.root.join("runtime")) {
                continue;
            }
            for node in &source.nodes {
                if node.kind != "Import"
                    || (!general && !source.selections.iter().any(|s| s.path == node.op)) {
                    continue;
                }
                let import = unquote(&node.op)?;
                if ["base:builtin", "base:intrinsics"].contains(&import.as_str()) {
                    continue;
                }
                if let Some((collection, suffix)) = import.split_once(':') {
                    if ["base", "core", "vendor"].contains(&collection) {
                        if let Some(root) = roots.get(collection) {
                            packages.insert(root.join(suffix));
                        }
                    }
                }
            }
        }
        let mut pending = Vec::new();
        let mut seen = self.sources.iter().map(|source| source.path.clone()).collect::<HashSet<_>>();
        for package in packages {
            if !package.is_dir() {
                continue;
            }
            let files = if roots
                .get("base")
                .is_some_and(|base| package == base.join("runtime"))
            {
                ["core.odin", "core_builtin.odin"].into_iter()
                    .map(|name| package.join(name)).filter(|path| path.is_file()).collect()
            } else {
                // Match native tag filtering, including ordinary APIs whose
                // filenames happen to end in _test.odin.
                package_files(&package, false, &self.options.overlays)?
            };
            pending.extend(files.into_iter().filter(|path| seen.insert(path.clone())));
        }
        let parsed = crate::parallel::map(&pending, |path| {
            frontend.parse_overlay(path, true, self.options.overlays.get(path).map(String::as_str))
        });
        for source in parsed {
            let mut source = source?;
            if source.excluded {
                continue;
            }
            // Dependencies of unused SDK bodies are discovered when selected.
            source.shared_native = true;
            source.collection_roots = roots.clone();
            self.sources.push(source);
        }
        for source in &mut self.sources {
            source.collection_roots = roots.clone();
        }
        Ok(())
    }
    fn previous_outputs(&self) -> Result<Value> {
        if sdkmirror::is_link(&self.destination) {
            return Err(Error::new("output directory must not be a symlink"));
        }
        #[cfg(unix)]
        delivery::reserve(self)?;
        let manifest_path = self.destination.join("thor-manifest.json");
        let old = if manifest_path.is_file() {
            serde_json::from_slice::<Value>(&fs::read(&manifest_path)?).map_err(|_| {
                Error::new(format!(
                    "invalid generated-output manifest: {}",
                    manifest_path.display()
                ))
            })?
        } else if self.destination.is_dir() && fs::read_dir(&self.destination)?.next().is_some() {
            return Err(Error::new(format!(
                "output directory is not empty and is not managed by Thor: {}",
                self.destination.display()
            )));
        } else {
            json!({})
        };
        Ok(old)
    }

    /// Both lowerers use the same ownership record, atomic publication,
    /// obsolete-file cleanup and native flags.
    fn publish_files(&self, old: Value, files: BTreeMap<PathBuf, Vec<u8>>,
                     links: &BTreeMap<PathBuf, PathBuf>, single: Option<&Path>) -> Result<()> {
        let manifest_path = self.destination.join("thor-manifest.json");
        let generated: Vec<_> = files
            .keys()
            .chain(links.keys())
            .map(|path| {
                path.strip_prefix(&self.destination)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();
        let mut manifest = json!({"thor_version":VERSION,"engine":"rust","migration_complete":false,"entry":self.options.entry,"source_map_version":1,"debug_map_version":1,
            "generated":generated,"odin_flags":self.native_flags(),"odin_environment":self.native_environment,"debug_roots":[],"shared_maps":[]});
        if self.options.flags.iter().any(|flag| flag == "-debug") {
            let mut roots = vec![self.options.root.join("runtime")];
            if let Some(root) = self
                .sources
                .iter()
                .find_map(|source| source.info["odin_root"].as_str())
            {
                roots.extend(["base", "core", "vendor"].map(|name| Path::new(root).join(name)));
            }
            manifest["debug_roots"] = json!(roots);
            manifest["debug_aliases"] = json!(runtimeview::debug_aliases(&self.options.root,&self.backend_runtime)?);
        }
        if self.memory.enabled() {
            manifest["memory_debug"] = json!({"tracking":self.memory.tracking,"address_sanitizer":self.memory.address,"source_map_version":1,"llvm_symbolizer":self.memory.symbolizer});
        }
        // Lower every source before publishing any of them. Ownership is
        // recorded first so an interrupted first write stays recoverable.
        fs::create_dir_all(&self.destination)?;
        for path in files.keys().chain(links.keys()) {
            self.validate_output(path)?;
        }
        // Keep ownership of obsolete outputs until their removal completes.
        // Otherwise a failed write followed by a retry can leave a retired
        // .odin file in the directory passed to the backend.
        let obsolete: Vec<_> = old["generated"].as_array().into_iter().flatten()
            .filter_map(Value::as_str)
            .filter_map(|relative| {
                let path = self.destination.join(relative);
                if path == manifest_path || files.contains_key(&path)
                    || links.contains_key(&path) || self.validate_output(&path).is_err() {
                    return None;
                }
                Some((relative, path))
            }).collect();
        let complete = serde_json::to_vec_pretty(&manifest)?;
        if obsolete.is_empty() {
            atomic_write(&manifest_path, &complete)?;
        } else {
            let owned = manifest["generated"].as_array_mut().expect("generated path list");
            owned.extend(obsolete.iter().map(|(relative, _)| Value::from(*relative)));
            atomic_write(&manifest_path, &serde_json::to_vec_pretty(&manifest)?)?;
        }
        for (path, data) in &files {
            atomic_write(path, data)?;
        }
        for (path, target) in links {
            sdkmirror::write_link(path, target)?;
        }
        if !obsolete.is_empty() {
            // A case-only rename on a folding volume leaves the old
            // spelling pointing at the new file. Never retire that file.
            let live = files.keys().chain(links.keys()).chain([&manifest_path])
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
            atomic_write(&manifest_path, &complete)?;
        }
        // Odin opens the entry directly with -file. Sibling sources cannot
        // participate. Imported packages remain directory inputs.
        if let Some(path) = single {
            if !files.contains_key(path) || !path.is_file() {
                return Err(Error::new(format!("Missing generated Odin file: {}", path.display())));
            }
        }
        delivery::packages(files.keys().chain(links.keys())
            .filter(|path| Some(path.as_path()) != single))
    }

    fn scalar_file(&mut self) -> Result<Option<PathBuf>> {
        let o = &self.options;
        if !self.file_entry || o.command != "build" || o.entry.extension().is_none_or(|s| s != "thor")
            || o.odin_compatible || o.native_policy_probe || o.native_policy_only || o.maps
            || o.editor_info || o.vet.is_some() || !o.overlays.is_empty() || self.memory.enabled()
            || o.cache_report || o.clear_cache || o.entry.starts_with(o.root.join("runtime"))
            || o.entry.ancestors().any(|p| p.join("thor-manifest.json").is_file())
            || !o.flags.iter().all(|s| s.starts_with("-out:") || matches!(s.as_str(),
                "-build-mode:obj" | "-no-entry-point" | "-use-single-module" |
                "-o:speed" | "-o:size" | "-o:none" | "-disable-assert" |
                "-no-bounds-check" | "-no-type-assert"))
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

    fn validate_output(&self, path: &Path) -> Result<()> {
        let relative = path
            .strip_prefix(&self.destination)
            .map_err(|_| Error::new("generated output escapes destination"))?;
        if relative
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
        {
            return Err(Error::new("invalid generated output path"));
        }
        let mut parent = path.parent();
        while let Some(directory) = parent {
            if directory == self.destination {
                break;
            }
            if sdkmirror::is_link(&directory) {
                return Err(Error::new("generated output parent must not be a symlink"));
            }
            parent = directory.parent();
        }
        Ok(())
    }
    pub(crate) fn native_flags(&self) -> Vec<String> {
        let mut result = vec![];
        result.extend(self.memory.extra.iter().cloned());
        let merged_linker = self.memory.extra.iter().any(|f| f.starts_with("-extra-linker-flags:"));
        for flag in &self.options.flags {
            if !(flag.starts_with("-collection:")
                || merged_linker && flag.starts_with("-extra-linker-flags:")
                || matches!(flag.as_str(), "-json-errors" | "-keep-executable")
                || self.options.command == "strip-semicolon" && flag == "-keep-temp-files")
            {
                result.push(flag.clone());
            }
        }
        let support=self.sources.first().and_then(|source|self.collections.get(&source.support_collection));
        for (name, base) in &self.collections {
            // SDK adaptation can replace the support root. Shared libraries
            // and synthetic imports must use that same view of nominal types.
            let base=if name=="thor" {support.unwrap_or(base)}else{base};
            let base = if *base == self.options.root.join("runtime") {
                &self.backend_runtime
            } else {
                base
            };
            result.push(format!("-collection:{name}={}", base.display()));
        }
        for source in &self.sources{for (name,directory) in crate::lower::foreign_assets(source).0 {result.push(format!("-collection:{name}={}",directory.display()));}}
        if self.sources.iter().any(|source| {
            source.path.parent() == Some(self.options.root.join("runtime/app").as_path())
        }) {
            if let Some(layout) = &self.publish_layout {
                result.push(format!("-define:THOR_APP_LAYOUT={layout}"));
            } else {
                let root = if self.file_entry {
                    self.options.entry.parent().unwrap()
                } else {
                    &self.options.entry
                };
                result.push(format!("-define:THOR_APP_SOURCE_ROOT={}", root.display()));
            }
        }
        if nativechecks::active(self) {
            result.retain(|flag| !nativechecks::checking_flag(flag));
        }
        result
    }
    /// The native package basename is observable through Odin builtins and tags.
    /// Keep that basename even when --output-dir chooses an unrelated directory.
    fn generated_relative(&self, path: &Path) -> Result<PathBuf> {
        let relative=path.strip_prefix(&self.common).map_err(|_|Error::new("source outside project root"))?;
        let directory = if self.destination.file_name()!=self.common.file_name() {
            PathBuf::from(self.common.file_name().unwrap_or_default()).join(relative)
        } else {relative.to_path_buf()};
        // A native collection root can contain characters that Odin rejects
        // inside a quoted import. Moving that root under the project collection
        // must give both its sources and their importers the same legal path.
        // Escape the prefix too, so a real sibling cannot impersonate an alias.
        let mut result = PathBuf::new();
        for part in &directory {
            let text = part.to_str().ok_or_else(|| Error::new("non-UTF-8 package directory"))?;
            if text.starts_with("__thor_dir_") || text.contains(|ch: char|
                ch.is_control() || "\"'\x60\\!$%^&*()=[]{};:#|,<>?\u{feff}".contains(ch)) {
                result.push(format!("__thor_dir_{}", sha256(text.as_bytes())));
            } else {
                result.push(part);
            }
        }
        Ok(result)
    }
    fn generated_file(&self, path: &Path) -> Result<PathBuf> {
        let parent = path.parent().ok_or_else(|| Error::new("source has no directory"))?;
        Ok(self.generated_relative(parent)?.join(path.file_name().ok_or_else(||
            Error::new("source has no filename"))?).with_extension("odin"))
    }
    pub fn compile(&mut self, target: &Path) -> Result<i32> {
        let _phase = crate::profile::span("backend.final");
        let (policy_status, policy_diagnostics) = nativechecks::validate(self)?;
        if policy_status != 0 || self.options.native_policy_only {
            self.report_details(&policy_diagnostics, "");
            return Ok(policy_status);
        }
        let action = self.options.command.clone();
        let action = action.as_str();
        let mut command = Command::new(&self.frontend.odin);
        command.envs(&self.native_environment);
        if let Some(path)=crate::memory::bundled_debug_path(&self.options.root,&self.frontend.odin,&self.options.flags,env::var_os("PATH").as_deref())? {
            command.env("PATH",path);
        }
        command.arg(delivery_plan::verb(action, self.frontend.test)).arg(target);
        if self.file_entry {
            command.arg("-file");
        }
        let effective_flags = self
            .native_override
            .clone()
            .unwrap_or_else(|| self.native_flags());
        command.args(&effective_flags);
        if !self.options.raw_diagnostics {
            command.arg("-json-errors");
        }
        let explicit = effective_flags
            .iter()
            .find_map(|flag| flag.strip_prefix("-out:"));
        let binary = if let Some(path) = explicit {
            absolute(Path::new(path))?
        } else if action == "build" && effective_flags.iter().any(|flag| matches!(flag.as_str(), "-build-mode:llvm" | "-build-mode:llvm-ir")) {
            env::current_dir()?
        } else if self.options.odin_compatible && matches!(action, "build" | "run" | "test") {
            crate::native_compat::default_output(&self.options.entry, self.file_entry, &effective_flags)?
        } else if action == "build" {
            let cwd = env::current_dir()?;
            let name = cwd.file_name().unwrap_or_default().to_string_lossy();
            cwd.join(format!("{name}{}", env::consts::EXE_SUFFIX))
        } else {
            // The source tree preserves package basenames. In particular,
            // "program" can already be the directory holding the emitted Odin.
            // Keep the usual executable name unless a directory occupies it.
            let mut path = self.destination.join(format!("program{}", env::consts::EXE_SUFFIX));
            let mut index = 0;
            while path.is_dir() {
                index += 1;
                path = self.destination.join(format!("program-{index}{}", env::consts::EXE_SUFFIX));
            }
            path
        };
        if action == "build"
            && explicit.is_none()
            && [
                self.options.root.join("thor"),
                self.options.root.join("thor-rust"),
            ]
            .iter().any(|launcher| crate::cli::same_file(&binary, launcher))
        {
            return Err(Error::new("The default output would overwrite a Thor launcher; choose another name with -out:name."));
        }
        if delivery_plan::needs_output(action, self.frontend.test) && explicit.is_none() {
            command.arg(format!("-out:{}", binary.display()));
        }
        if action == "test" {
            command.arg("-build-mode:test");
        }
        if !self.options.raw_diagnostics
            && !self
                .options
                .flags
                .iter()
                .any(|flag| flag.starts_with("-max-error-count:"))
        {
            command.arg("-max-error-count:10000");
        }
        let started = std::time::Instant::now();
        let output = if self.options.raw_diagnostics {
            let status = command
                .stdout(Stdio::inherit())
                .stderr(Stdio::inherit())
                .status()?;
            evaluationexec::Captured {
                status,
                stdout: vec![],
                stderr: vec![],
                timed_out: false,
                oversized: false,
            }
        } else {
            let check = scalar_directory::prepare(self)?;
            let mut retry = false;
            self.run_backend(&mut command, |command| {
                evaluationexec::compile_odin(command, std::time::Duration::ZERO, |command, _| {
                    if let Some(boundary) = &check {
                        boundary.verify(command, retry)?;
                        retry = true;
                    }
                    let output = command.output()?;
                    Ok(evaluationexec::Captured {
                        status: output.status,
                        stdout: output.stdout,
                        stderr: output.stderr,
                        timed_out: false,
                        oversized: false,
                    })
                })
            })?
        };
        self.timings.insert("native", started.elapsed().as_secs_f64());
        let packet = crate::compiler_output::decode(&output.stderr, output.status.success(), crate::compiler_output::reporting(&self.options.flags));
        if action == "vet" && self.frontend.test {
            let _ = fs::remove_file(&binary);
        }
        let mut information = if output.status.code().is_none() { String::new() }
            else { packet["information"].as_str().unwrap_or_default().to_string() };
        if self.options.flags.iter().any(|flag| matches!(flag.as_str(), "-show-timings" | "-show-more-timings")) {
            let mut summary = String::from("Thor compilation timings\n");
            for (phase, seconds) in &self.timings { summary.push_str(&format!("  {phase:20} {:10.3} ms\n", seconds * 1000.0)); }
            summary.push_str(&format!("  {:20} {:10.3} ms\n\n", "total", self.timings.values().sum::<f64>() * 1000.0));
            information = summary + &information;
        }
        if !output.stdout.is_empty() && action != "doc" {
            use std::io::Write;
            std::io::stdout().write_all(self.remap_text(&String::from_utf8_lossy(&output.stdout)).as_bytes())?;
        }
        let mut backend_status = output.status.code().unwrap_or(1);
        let mut errors = if output.status.code().is_none() {
            #[cfg(unix)]
            let number = {
                use std::os::unix::process::ExitStatusExt;
                output.status.signal().unwrap_or(0)
            };
            #[cfg(not(unix))]
            let number = 0;
            backend_status = 128 + number;
            let display = output.status.to_string();
            let fallback = number.to_string();
            let name = display
                .rsplit_once('(')
                .and_then(|(_, suffix)| suffix.strip_suffix(')'))
                .unwrap_or(&fallback);
            let located = crate::compiler_output::has_source_errors(&packet);
            let suffix = if located { "" } else { "; no source location was provided" };
            let mut messages=vec![format!("Odin compiler terminated by {name} (signal {number}). This is a backend compiler failure{suffix}.")];
            let detail = if located {
                packet["information"].as_str().unwrap_or_default().trim().to_string()
            } else {
                String::from_utf8_lossy(&output.stderr).trim().to_string()
            };
            if !detail.is_empty() { messages.push(detail); }
            let mut errors = if located {
                packet["errors"].as_array().cloned().unwrap_or_default()
            } else { vec![] };
            errors.push(json!({"type":"error","stage":"toolchain","pos":null,"msgs":messages}));
            errors
        } else {
            packet["errors"].as_array().cloned().unwrap_or_default()
        };
        errors.extend(policy_diagnostics);
        errors.extend(self.fn_safety_diagnostics.iter().cloned());
        for source in &self.sources {
            errors.extend(
                source.info["diagnostics"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .cloned(),
            );
        }
        let invalid_source = errors.iter().any(|error| error["type"] == "error" || error["type"] == "warning" && self.options.flags.iter().any(|flag| flag == "-warnings-as-errors"));
        if output.status.success() && !invalid_source {
            crate::source_tools::remap_exports(self)?;
            if action == "strip-semicolon" { information.push_str(&crate::source_tools::strip_semicolons(self)?); }
            if action == "doc" && !self.options.flags.iter().any(|flag| flag == "-doc-format") {
                print!("{}", crate::source_tools::documentation(self, &String::from_utf8_lossy(&output.stdout)));
            } else if action == "doc" {
                crate::source_tools::remap_document(self, &String::from_utf8_lossy(&output.stdout))?;
                print!("{}", String::from_utf8_lossy(&output.stdout));
            }
        }
        // Odin reports generated-file offsets. Convert them to the original
        // Thor source before an apply can move that source's declarations.
        let source_positions = output.status.success() && action == "vet"
            && (self.options.vet_apply || self.options.vet_ask);
        if source_positions {
            errors = self.translate(&errors);
        }
        let mut safety = None;
        if output.status.success() && (action == "vet" || self.options.vet.is_some()) {
            let checks = self
                .options
                .vet
                .clone()
                .unwrap_or_else(|| crate::vet::CHECKS.iter().map(|check| (*check).into()).collect());
            if checks.iter().any(|check| check == "unused") {
                self.discover_vet_type_facts()?;
            }
            // A leak-only request still needs the entry proof. It can both
            // establish cleanup and discover owners missed by local analysis.
            // Compute the same evidence once, but keep the selected diagnostics
            // and exit policy. An edit can invalidate the checked snapshot.
            let mut memory_findings = if action == "vet" && !source_positions && !invalid_source
                && checks.iter().any(|rule| rule == "leak")
            {
                let mut findings = self.lifetime_findings(&["lifetime".into(), "leak".into()])?;
                let report = crate::memory_verdict::analyze(self, &mut findings);
                if checks.iter().any(|rule| rule == "lifetime") {
                    safety = Some(report);
                } else {
                    findings.retain(|f| matches!(f["code"].as_str(),
                        Some("thor/leak" | "thor/leak-unknown" | "thor/cleanup-incomplete")));
                }
                findings
            } else {
                self.lifetime_findings(&checks)?
            };
            // Filter after reading the lint cache so the proof itself never
            // crosses a revision, overlay or build configuration.
            if !invalid_source && action != "vet" {
                if let Some(sites) = &self.contract_sites { sites.refine(self, &mut memory_findings); }
            }
            for finding in &mut memory_findings {
                if let Some(obj) = finding.as_object_mut() { obj.remove("_proof_sites"); }
            }
            let mut findings = crate::vet::run(
                self,
                &checks,
                self.options.vet_apply,
                self.options.vet_ask,
                &mut errors,
                memory_findings,
            )?;
            if action == "build" {
                for finding in &mut findings {
                    if !crate::unverified::is_unverified(finding) {
                        finding["type"] = json!("error");
                    }
                }
            }
            // Prefer the source-level vet code when Odin also reports the
            // default single-declaration warning at the same original location.
            findings.extend(errors);
            errors = findings;
        }
        let reported_errors = if self.options.raw_diagnostics && errors.is_empty() {
            false
        } else if source_positions {
            self.report_translated(errors, &information, None)
        } else {
            self.report_translated(self.translate(&errors), &information, safety.as_ref())
        };
        if !output.status.success() || reported_errors {
            return Ok(if backend_status == 0 {
                1
            } else {
                backend_status
            });
        }
        if let Some(report) = safety { return Ok(report.exit_code()); }
        if matches!(action, "build" | "run" | "test")
            && self.options.flags.iter().any(|flag| flag == "-debug")
            && binary.is_file()
        {
            let path = self.destination.join("thor-manifest.json");
            let mut manifest: Value = serde_json::from_slice(&fs::read(&path)?)?;
            manifest["debug_program"] = json!({"path":binary,"sha256":sha256(&fs::read(&binary)?)});
            atomic_write(&path, &serde_json::to_vec_pretty(&manifest)?)?;
        }
        if action == "run" || action == "test" {
            let status = Command::new(&binary)
                .args(&self.options.args)
                .stdin(Stdio::inherit())
                .stdout(Stdio::inherit())
                .stderr(Stdio::inherit())
                .status();
            if !self
                .options
                .flags
                .iter()
                .any(|flag| flag == "-keep-executable")
            {
                let _ = fs::remove_file(&binary);
            }
            let status = status?;
            if let Some(code) = status.code() {
                return Ok(code);
            }
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                if let Some(signal) = status.signal() {
                    return Ok(128 + signal);
                }
            }
            return Ok(1);
        }
        Ok(0)
    }
    /// Odin can report an older directory-entry spelling after a case-only
    /// rename. Resolve misses by file identity, never by folding two names
    /// that could designate different files on a case-sensitive volume.
    pub(crate) fn emitted_at(&self, path: &Path) -> Option<(&PathBuf, &(usize, Emitted))> {
        self.outputs.get_key_value(path).or_else(|| {
            let id = published_id(path).ok()?;
            self.outputs.iter().find(|(p, _)| published_id(p).is_ok_and(|actual| actual == id))
        })
    }
    pub fn translate(&self, errors: &[Value]) -> Vec<Value> {
        // Vet diagnostics already use original source coordinates/messages.
        // Avoid rescanning emitted helpers and rebuilding a resolver for them.
        if errors.iter().all(|error| error["stage"] == "vet") {
            crate::profile::count("diagnostics.vet_passthrough", errors.len() as u64);
            return errors.to_vec();
        }
        let translated=errors.iter().map(|error|{
            let mut error=error.clone();
            if error["stage"] == "vet" { return (error, None, None); }
            let mut purity_cause = None;
            let fn_safety_guard = error["msgs"].as_array().into_iter().flatten()
                .filter_map(Value::as_str).any(|message| message.contains("fn_safety_instance_"));
            let pure_site=error["msgs"].as_array().into_iter().flatten().filter_map(Value::as_str)
                .find_map(|message|self.pure_error_sites.iter().find(|(token,_)|message.contains(token.as_str())).map(|(_,site)|*site));
            let mut messages = error["msgs"].as_array().into_iter().flatten().filter_map(Value::as_str);
            let lowering_notes = |message: &str| {
                self.related.iter().find(|(token, _)| message.contains(token.as_str()))
            };
            let primary = messages.next().and_then(lowering_notes);
            let permission_site = primary.and_then(|(token, notes)| notes.operation.map(|site| (token, site)));
            if let Some((_, notes)) = primary.or_else(|| messages.find_map(lowering_notes)) {
                error["related"] = json!(notes.related);
            }
            let mut mapped = None;
            let mut expression_texts=vec![];
            let file=error["pos"]["file"].as_str().map(PathBuf::from);
            if let Some((_,(index,emitted)))=file.as_ref().and_then(|file|self.emitted_at(file)){
                let offset=error["pos"]["offset"].as_u64().unwrap_or(0) as usize;
                let count=error["pos"]["end_column"].as_u64().unwrap_or(0).saturating_sub(error["pos"]["column"].as_u64().unwrap_or(0)) as usize;
                let length=emitted.text.get(offset..).map(|rest|rest.chars().take(count.max(1)).map(char::len_utf8).sum()).unwrap_or(1);
                if let Some(mut origin)=emitted.lookup(offset,length){
                    if origin.exact && self.sources[*index].path == Path::new(&origin.file) {
                        origin.span = crate::diagnostic::whole_word_span(&self.sources[*index].raw, origin.span);
                    }
                    let source=&self.sources[*index];
                    if error["msgs"][0].as_str().is_some_and(|message|message.contains("'where' clause")) {
                        // Odin locates a failed predicate by its first generated token.
                        // Keep comma-separated predicates distinct, including nested expansions.
                        if let Some((first,last,clause)) = emitted.regions.iter()
                            .filter(|(a,b,o)| o.kind == "where-clause" && *a <= offset && offset < *b
                                && source.path == Path::new(&o.file))
                            .min_by_key(|(a,b,_)| b - a) {
                            origin = clause.clone();
                            expression_texts.push((emitted.text[*first..*last].to_string(),source.slice(origin.span).to_string()));
                        }
                        for (first,last,expression) in &emitted.expansions {
                            if expression.span==origin.span&&expression.file==origin.file {
                                expression_texts.push((emitted.text[*first..*last].to_string(),source.slice(origin.span).to_string()));
                            }
                        }
                    }
                    let (line,column)=source.position(origin.span.start);let (end_line,end_column)=source.position(origin.span.end);
                    error["pos"]=json!({"file":origin.file,"offset":origin.span.start,"end_offset":origin.span.end,"line":line,"column":column,"end_line":end_line,"end_column":end_column});
                    mapped = Some(origin);
                }
            }
            if let Some(messages)=error["msgs"].as_array_mut(){for message in messages{
                if let Some(text) = message.as_str() {
                    let mut text = self.remap_references(text);
                    // Odin pretty-prints the failed predicate, including spaces
                    // around operators. Only compare complete expansions mapped
                    // to this exact source span. Preserve quoted text verbatim.
                    let tokens = crate::diagnosticcleanup::tokens;
                    for (generated, original) in &expression_texts {
                        if !text.trim().is_empty() && (text.trim() == generated.trim()
                            || tokens(&text) == tokens(generated))
                        {
                            let indent = &text[..text.len() - text.trim_start().len()];
                            text = format!("{indent}{original}");
                            break;
                        }
                    }
                    for (token, replacement) in &self.errors {
                        if text.contains(token) {
                            text = replacement.clone();
                            break;
                        }
                    }
                    *message = json!(text);
                }
            }}
            if fn_safety_guard {
                error["code"] = json!("thor/fn-safety-unverified");
                error["stage"] = json!("thor");
            }
            if let Some((token, site)) = permission_site {
                // Odin can report the same guard from the emitted expression and its
                // type witness. Both refer to the source operation that emitted it.
                error["pos"] = crate::purediagnostics::position(&self.sources, site);
                // Guard diagnostics have already been remapped above. Preserve
                // the instantiation trace for a generic immutable binding.
                if self.related[token].related.is_empty() {
                    error["msgs"] = json!([self.errors[token]]);
                }
                error["stage"] = json!("checker");
            }
            if let Some((token,(site,description)))=error["msgs"].as_array().into_iter().flatten().filter_map(Value::as_str)
                .find_map(|message|self.type_sites.iter().find(|(token,_)|message.contains(token.as_str()))) {
                let source=&self.sources[site.file];let span=crate::purediagnostics::diagnostic_span(source,site.node);
                let (line,column)=source.position(span.start);let (end_line,end_column)=source.position(span.end);
                let primary=error["msgs"][0].as_str().unwrap_or("Invalid pure value type")
                    .trim_start_matches("Compile time panic: ").replace(token,"");
                error["pos"]=json!({"file":source.path,"offset":span.start,"end_offset":span.end,"line":line,"column":column,"end_line":end_line,"end_column":end_column});
                error["stage"]=json!("thor");
                error["msgs"]=json!([primary,format!("While checking {description}")]);
                purity_cause = Some(*site);
                self.pure_type_context(&mut error,*site,false);
            }
            if let Some(site)=pure_site {
                purity_cause = Some(site);
                self.pure_type_context(&mut error,site,true);
                if let Some(messages) = error["msgs"].as_array_mut() {
                    messages.retain(|message| !message.as_str().is_some_and(|text| {
                        let text = text.trim_start();
                        text.starts_with("Called within") || text.contains("instantiated as")
                    }));
                }
            }
            self.optional_diagnostic(&mut error);
            (error, mapped, purity_cause)
        }).collect();
        let mut translated=crate::diagnosticcleanup::clean(self,translated);
        for error in &mut translated {
            if error["stage"] == "vet" { continue; }
            if let Some(messages)=error["msgs"].as_array_mut(){crate::parallelcompile::visible_diagnostics(messages);}
            if let Some(messages)=error["msgs"].as_array_mut(){for message in messages {
                if let Some(text)=message.as_str(){*message=json!(self.hide_generated_names(text));}
            }}
        }
        translated
    }
    pub(crate) fn support_source_path(&self, path: &Path) -> PathBuf {
        support_file(&self.options.root, &self.backend_runtime, path)
    }
    fn optional_diagnostic(&self,error:&mut Value) {
        if error["pos"]["file"].as_str().is_some_and(|file|self.support_source_path(Path::new(file))==self.options.root.join("runtime/optional/optional.odin")) {
            if let Some((file,offset))=self.instantiation_locations(error).into_iter().find(|(file,_)|!self.sources[*file].path.starts_with(self.options.root.join("runtime"))) {
                let source=&self.sources[file];
                let span=source.nodes.iter().filter(|node|node.kind=="OrPanic"&&node.span.start<=offset&&offset<node.span.end)
                    .min_by_key(|node|node.span.len()).map(|node|node.span).unwrap_or(Span::new(offset,offset));
                let pos=Error::at(source,span,"");error["pos"]=pos.diagnostics[0]["pos"].clone();
            }
        }
        let source=error["pos"]["file"].as_str().and_then(|file|self.sources.iter().find(|source|source.path==Path::new(file)));
        if let Some(source)=source {
            let start=error["pos"]["offset"].as_u64().unwrap_or(0) as usize;
            let end=error["pos"]["end_offset"].as_u64().unwrap_or(start as u64) as usize;
            let inside=|kind:&str|source.nodes.iter().any(|node|node.kind==kind&&node.span.start<=start&&end<=node.span.end);
            if inside("OrPanic")&&!inside("OrElse") {
                if let Some(messages)=error["msgs"].as_array_mut() {
                    for message in messages {
                        if let Some(text)=message.as_str() {*message=json!(text.replace("'or_else'","'or_panic'"));}
                    }
                }
            }
        }
    }
    fn hide_generated_names(&self,text:&str)->String {
        let mut text=text.to_string();
        for source in &self.sources {
            let mut cursor=0;
            while let Some(found)=text[cursor..].find(&source.prefix) {
                let start=cursor+found;
                let end=start+text[start..].bytes().take_while(|ch|ch.is_ascii_alphanumeric()||*ch==b'_').count();
                text.replace_range(start..end,"Thor expression");cursor=start+"Thor expression".len();
            }
        }
        text
    }
    fn pure_type_context(
        &self,
        error: &mut Value,
        site: crate::semantics::Ref,
        select_active: bool,
    ) {
        use crate::{purediagnostics, semantics::Ref};
        let Some(procedure) = purediagnostics::procedure_owner(&self.sources, site) else {
            return;
        };
        if purediagnostics::function_owner(&self.sources, site).is_some() {
            return;
        }
        let Some(paths) = self.pure_call_paths.get(&procedure) else {
            return;
        };
        let mut paths = paths
            .iter()
            .filter_map(|(_, via)| purediagnostics::function_context(&self.sources, via))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        if paths.is_empty() {
            return;
        }
        if select_active {
            // Follow the reference call_contexts decision order: an outer fn
            // call in native instantiation notes wins; otherwise retain the
            // best matching inner paths, including ties when evidence is absent.
            let hints = self.instantiation_locations(error);
            let covered = |call: Ref| {
                let source = &self.sources[call.file];
                let span = source.node(call.node).span;
                hints.iter().any(|(file, offset)| {
                    *file == call.file && span.start <= *offset && *offset < span.end
                })
            };
            let active = paths
                .iter()
                .filter(|(_, via)| covered(via[0]))
                .copied()
                .collect::<Vec<_>>();
            if !active.is_empty() {
                paths = active;
            } else {
                let scores = paths
                    .iter()
                    .map(|(_, via)| via.iter().filter(|call| covered(**call)).count())
                    .collect::<Vec<_>>();
                let best = scores.iter().copied().max().unwrap_or(0);
                paths = paths
                    .into_iter()
                    .zip(scores)
                    .filter_map(|(path, score)| (score == best).then_some(path))
                    .collect();
            }
        }
        purediagnostics::contextualize(&self.sources, error, site, &paths);
    }
    pub(crate) fn instantiation_locations(&self, error: &Value) -> Vec<(usize, usize)> {
        self.source_locations(error,true)
    }
    pub(crate) fn source_locations(&self,error:&Value,instantiations_only:bool)->Vec<(usize,usize)> {
        let mut result = vec![];
        for text in error["msgs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .filter(|message| !instantiations_only||message.contains("instantiated as"))
        {
            for (file, source) in self.sources.iter().enumerate() {
                for path in diagnostic_paths(&source.path, cfg!(windows)) {
                    for (offset, _) in text.match_indices(path.as_ref()) {
                        let suffix = &text[offset + path.len()..];
                        let Some((line, column, _)) = reference_coordinates(suffix) else {
                            continue;
                        };
                        let Some(row) = source.raw.split_inclusive('\n').nth(line - 1) else {
                            continue;
                        };
                        let base = source
                            .raw
                            .split_inclusive('\n')
                            .take(line - 1)
                            .map(str::len)
                            .sum::<usize>();
                        let mut units = 0;
                        for (offset, ch) in row.char_indices() {
                            if units == column - 1 {
                                result.push((file, base + offset));
                                break;
                            }
                            units += ch.len_utf16();
                            if ch == '\n' || units >= column {
                                break;
                            }
                        }
                    }
                }
            }
        }
        result
    }
    pub(crate) fn remap_text(&self, text: &str) -> String {
        let mut text = self.remap_references(text);
        let mut paths = BTreeMap::new();
        for (path, (file, _)) in &self.outputs {
            for generated in diagnostic_paths(path, cfg!(windows)) {
                paths.insert(generated.into_owned(), self.sources[*file].path.to_string_lossy().into_owned());
            }
            if let (Some(generated), Some(original)) = (path.parent(), self.sources[*file].path.parent()) {
                for generated in diagnostic_paths(generated, cfg!(windows)) {
                    paths.insert(generated.into_owned(), original.to_string_lossy().into_owned());
                }
            }
        }
        let mut paths = paths.into_iter().collect::<Vec<_>>();
        paths.sort_by_key(|(path, _)| std::cmp::Reverse(path.len()));
        for (generated, original) in paths {
            text = text.replace(&generated.replace(' ', "\\ "), &original.replace(' ', "\\ "));
            text = text.replace(&generated, &original);
        }
        text
    }
    fn remap_references(&self, text: &str) -> String {
        let mut text = text.to_string();
        for (path, (file, emitted)) in &self.outputs {
            for pattern in diagnostic_paths(path, cfg!(windows)) {
                let mut cursor = 0;
                while let Some(found) = text[cursor..].find(pattern.as_ref()) {
                    let start = cursor + found;
                    let coordinates = start + pattern.len();
                    let suffix = &text[coordinates..];
                    let Some((line, column, length)) = reference_coordinates(suffix) else {
                        cursor = coordinates;
                        continue;
                    };
                    let end = coordinates + length;
                    // Odin's textual instantiation notes count Unicode scalars;
                    // source-map spans use UTF-8 bytes. Primary JSON positions
                    // already include their byte offset and take another path.
                    let row = emitted
                        .text
                        .split_inclusive('\n')
                        .nth(line.saturating_sub(1));
                    let Some(row) = row else {
                        cursor = end;
                        continue;
                    };
                    let offset = emitted
                        .text
                        .split_inclusive('\n')
                        .take(line.saturating_sub(1))
                        .map(str::len)
                        .sum::<usize>()
                        + row
                            .chars()
                            .take(column.saturating_sub(1))
                            .map(char::len_utf8)
                            .sum::<usize>();
                    if let Some(origin) = emitted.lookup(offset, 1) {
                        let (line, column) = self.sources[*file].position(origin.span.start);
                        let replacement = if suffix.starts_with(':') {
                            let delimiter = if suffix[..length].ends_with(':') { ":" } else { "" };
                            format!("{}:{line}:{column}{delimiter}", origin.file)
                        } else {
                            format!("{}({line}:{column})", origin.file)
                        };
                        text.replace_range(start..end, &replacement);
                        cursor = start + replacement.len();
                    } else {
                        cursor = end;
                    }
                }
            }
        }
        text
    }
    fn report_details(&self, errors: &[Value], information: &str) -> bool {
        self.report_translated(self.translate(errors), information, None)
    }
    fn report_translated(&self, errors: Vec<Value>, information: &str, safety: Option<&crate::memory_verdict::Report>) -> bool {
        let _phase = crate::profile::span("diagnostics.report");
        let mut summary = crate::unverified::Summary::default();
        let mut seen = HashSet::new();
        let errors = errors.into_iter()
            .filter_map(|mut error| {
                let unverified = crate::unverified::is_unverified(&error);
                if unverified {
                    if self.options.unverified == crate::unverified::Mode::Summary
                        && !self.options.json && self.collected_diagnostics.is_none() {
                        // Text summaries need counts, not a fully materialized
                        // explanation for every hidden notice. JSON retains all.
                        error["type"] = json!("info");
                    } else { crate::unverified::prepare(&mut error, self.options.unverified); }
                }
                if !unverified && error["type"] == "warning"
                    && self
                        .options
                        .flags
                        .iter()
                        .any(|flag| flag == "-ignore-warnings")
                {
                    return None;
                }
                if let Some(messages) = error["msgs"].as_array_mut() {
                    for message in messages {
                        if let Some(text) = message
                            .as_str()
                            .and_then(|text| text.strip_prefix("Syntax Warning: "))
                        {
                            *message = json!(text);
                        }
                    }
                }
                if !unverified && error["type"] == "warning"
                    && self
                        .options
                        .flags
                        .iter()
                        .any(|flag| flag == "-warnings-as-errors")
                {
                    error["type"] = json!("error");
                }
                let key = (error["type"].as_str().map(str::to_owned),
                    error["pos"]["file"].as_str().map(str::to_owned),
                    error["pos"]["offset"].as_u64(),
                    error["msgs"].as_array().into_iter().flatten()
                        .filter_map(Value::as_str).map(str::to_owned).collect::<Vec<_>>());
                if !seen.insert(key) { return None; }
                summary.add(&error);
                Some(error)
            })
            .collect::<Vec<_>>();
        let failed = errors.iter().any(|error| error["type"] == "error");
        if let Some(collected) = &self.collected_diagnostics {
            collected.borrow_mut().extend(errors);
            if !information.is_empty() {
                if self.options.json { collected.borrow_mut().push(json!({"type":"info","stage":"compiler-information","text":information})); }
                else { eprint!("{information}"); }
            }
        } else if self.options.json {
            let mut packet = json!({"error_count":errors.iter().filter(|error|error["type"]=="error").count(),"errors":errors});
            if let Some(report) = safety { packet["memory_safety"] = report.json(self.options.unverified); }
            if summary.count > 0 { packet["unverified"] = summary.json(self.options.unverified); }
            if !information.is_empty() { packet["information"] = json!(information); }
            if self.options.editor_info {
                packet["slice_access"] = json!(self.editor_info);
            }
            eprintln!("{packet}");
        } else {
            if !information.is_empty() { eprint!("{information}"); }
            for error in errors {
                if self.options.unverified == crate::unverified::Mode::Summary
                    && crate::unverified::is_unverified(&error) { continue; }
                // Vet corrections can replace the source before these remaining
                // warnings are printed. Their positions already follow the edits.
                let corrected = self.options.command == "vet" && (self.options.vet_apply || self.options.vet_ask);
                let raw=error["pos"]["file"].as_str().filter(|_|!corrected).and_then(|file|self.sources.iter().find(|source|source.path==Path::new(file))).map(|source|source.raw.as_str());
                eprintln!("{}",crate::diagnostic::text(&error,raw,self.options.flags.iter().any(|flag|flag=="-terse-errors"),self.options.flags.iter().any(|flag|flag=="-error-pos-style:unix")));
            }
            if let Some(report) = safety { eprint!("{}", report.text(self)); }
            let notice = summary.text(self.options.unverified, &self.options.command);
            if !notice.is_empty() { eprintln!("{notice}"); }
        }
        failed
    }
}
pub fn print_diagnostic(error: &Value) {
    eprintln!("{}",crate::diagnostic::text(error,None,false,false));
}

#[cfg(test)]
mod incremental_index_tests {
    use super::*;
    use crate::{ast::NodeId, semantics::Ref};

    #[test]
    fn diagnostic_path_spellings_handle_windows_without_rewriting_posix_literals() {
        let path=Path::new(r"C:\project folder\é\main.odin");
        let native=diagnostic_paths(path,false).map(|p|p.into_owned()).collect::<Vec<_>>();
        let windows=diagnostic_paths(path,true).map(|p|p.into_owned()).collect::<Vec<_>>();
        let forward=diagnostic_paths(Path::new("C:/project/main.odin"),true).count();
        if native!=vec![r"C:\project folder\é\main.odin".to_string()]
            || windows!=vec![r"C:\project folder\é\main.odin".to_string(),"C:/project folder/é/main.odin".into()]
            || forward!=1 {panic!("diagnostic path spellings changed their source or duplicated matches");}
        for suffix in ["(3:4)","(3, 4)",":3:4:"] {
            let coordinates=reference_coordinates(suffix);
            if coordinates!=Some((3,4,suffix.len())) {panic!("native coordinates were lost: {suffix}");}
        }
    }

    #[test]
    fn support_view_identity_is_bounded_by_its_recorded_root() {
        let root=std::env::temp_dir().join("thor-install");
        let view=root.join("lib/runtime-view");
        let file=view.join("format/render.odin");
        let original=support_file(&root,&view,&file);
        let unrelated=root.join("lib/other/render.odin");
        let retained=support_file(&root,&view,&unrelated);
        let empty=support_file(&root,Path::new(""),&file);
        if original!=root.join("runtime/format/render.odin")||retained!=unrelated||empty!=file {
            panic!("diagnostic support-view identity escaped its recorded root");
        }
    }

    #[test]
    fn output_flags_preserve_source_facts_and_semantic_flags_invalidate_them() {
        let mut facts = SourceFacts { sources: vec![], flags: vec!["-define:MODE=1".into(), "-out:first".into(), "-keep-executable".into()], test: false };
        if !facts.same_flags(&["-define:MODE=1".into(), "-out:second".into(), "-ignore-unused-defineables".into()], false) {
            panic!("output selection invalidated source facts");
        }
        for changed in ["-define:MODE=2", "-target:windows_amd64", "-debug", "-build-mode:test"] {
            if facts.same_flags(&[changed.into()], false) { panic!("semantic flag reused source facts"); }
        }
        facts.test = true;
        if !facts.same_flags(&["-define:MODE=1".into(), "-build-mode:test".into(), "-all-packages".into()], true)
            || facts.same_flags(&["-define:MODE=1".into()], false) {
            panic!("effective test mode changed during source-fact reuse");
        }
    }

    #[cfg(windows)]
    #[test]
    fn native_paths_preserve_drive_unc_unicode_and_ordinary_spelling() {
        for (input, expected) in [
            (r"\\?\C:\project folder\é\main.thor", r"C:\project folder\é\main.thor"),
            (r"\\?\UNC\server\share\project\main.thor", r"\\server\share\project\main.thor"),
            (r"C:\project\main.thor", r"C:\project\main.thor"),
            (r"\\server\share\main.thor", r"\\server\share\main.thor"),
        ] {
            let actual = native_path(PathBuf::from(input));
            if actual != PathBuf::from(expected) { panic!("native path changed its target: {actual:?}"); }
        }
    }

    fn source(path: &str, name: &str) -> Source {
        let raw = format!("{name}::7");
        let length = name.len();
        Source::from_frontend(path.into(), raw.clone(), json!({
            "nodes":[
                {"kind":"File","start":0,"end":raw.len(),"parent":-1},
                {"kind":"Declaration","start":0,"end":raw.len(),"parent":0,
                 "lists":{"names":[[0,length]],"values":[[length+2,raw.len()]]}},
                {"kind":"Ident","name":name,"start":0,"end":length,"parent":1},
                {"kind":"Literal","op":"integer","start":length+2,"end":raw.len(),"parent":1}
            ],"features":[],"edits":[],"selections":[]
        }), path.ends_with(".thor")).unwrap()
    }

    #[test]
    fn extended_indexes_match_fresh_lookup_types_and_symbol_order() {
        let old = vec![source("/project/main.thor", "old")];
        let initial = Resolver::new(&old).syntax_index();
        let mut sources = old.clone();
        sources.push(source("/sdk/new/a.odin", "first"));
        sources.push(source("/sdk/new/b.odin", "second"));
        let saved = IndexedSources { sources: old.clone(), index: initial };
        if !saved.can_extend(&sources) {
            panic!("new namespace could not extend its index");
        }
        let mut extended = Resolver::extend_index(&sources, &[], saved.index, old.len());
        let mut fresh = Resolver::new(&sources);
        for (file, source) in sources.iter().enumerate() {
            for node in 0..source.nodes.len() {
                let at = Ref { file, node: NodeId(node) };
                for name in ["old", "first", "second"] {
                    if extended.lookup(at, name) != fresh.lookup(at, name) {
                        panic!("extended lookup changed symbol identity");
                    }
                }
                if extended.type_of(at) != fresh.type_of(at) {
                    panic!("extended lookup changed inferred types");
                }
            }
        }
    }

    #[test]
    fn extension_rejects_reparsed_sources_changed_views_and_existing_namespaces() {
        let old = vec![source("/project/main.thor", "value")];
        let saved = IndexedSources { index: Resolver::new(&old).syntax_index(), sources: old.clone() };
        let added = source("/other/lib.odin", "new_value");
        let mut changed = vec![source("/project/main.thor", "value"), added.clone()];
        if saved.can_extend(&changed) { panic!("reparsed source reused an index"); }
        changed = vec![old[0].clone(), source("/project/more.odin", "more")];
        if saved.can_extend(&changed) { panic!("existing namespace reused an index"); }
        changed = vec![old[0].clone(), added];
        changed[0].shared_native = true;
        if saved.can_extend(&changed) { panic!("source view change reused an index"); }
        changed[0] = old[0].clone();
        changed[0].collection_roots.insert("core".into(), "/other".into());
        if saved.can_extend(&changed) { panic!("collection change reused an index"); }
    }
}
