// Independent observation at the shared directory boundary. Never replace
// general frontend diagnostics, edits or the published files with the model.
use super::{scalar, sha256, Command, Error, Project, Result};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
};

const OBJECT: &[&str] = &["-build-mode:obj", "-no-entry-point", "-use-single-module"];

pub(super) struct Check {
    odin: PathBuf,
    sdk_root: Option<PathBuf>,
    args: Vec<OsString>,
    file: PathBuf,
    expected: Vec<u8>,
}

fn mode(flags: &[String]) -> Option<bool> {
    let library = flags
        .iter()
        .map(String::as_str)
        .take(OBJECT.len())
        .eq(OBJECT.iter().copied());
    let extra = if library {
        &flags[OBJECT.len()..]
    } else {
        flags
    };
    extra
        .iter()
        .all(|flag| {
            matches!(
                flag.as_str(),
                "-o:speed"
                    | "-o:size"
                    | "-o:none"
                    | "-disable-assert"
                    | "-no-bounds-check"
                    | "-no-type-assert"
            )
        })
        .then_some(library)
}

fn mismatch(part: &str, path: &Path) -> Error {
    Error::new(format!("internal compiler error: scalar directory {part} disagrees with the verified translation of '{}'; stopping before Odin", path.display()))
}

pub(super) fn prepare(p: &Project) -> Result<Option<Check>> {
    let o = &p.options;
    if p.file_entry
        || o.command != "build"
        || o.odin_compatible
        || o.native_policy_probe
        || o.native_policy_only
        || o.maps
        || o.editor_info
        || o.vet.is_some()
        || o.raw_diagnostics
        || o.output.is_some()
        || !o.overlays.is_empty()
        || p.memory.enabled()
        || p.native_override.is_some()
        || o.entry.starts_with(o.root.join("runtime"))
    {
        return Ok(None);
    }
    let Some(library) = mode(&o.flags) else {
        return Ok(None);
    };
    let cwd = env::current_dir()?;
    if cwd != o.entry {
        return Ok(None);
    }
    // Discover the source independently of the cache and the selected AST.
    let mut only = None;
    for item in fs::read_dir(&cwd)? {
        let entry = item?;
        let path = entry.path();
        if path.extension().is_some_and(|s| s == "thor" || s == "odin")
            && entry.file_type()?.is_file()
        {
            if only.is_some()
                || path.extension().is_none_or(|s| s != "thor")
                || entry.metadata()?.len() > 65536
            {
                return Ok(None);
            }
            only = Some(path);
        }
    }
    let Some(path) = only else { return Ok(None) };
    let raw = crate::platform_io::read(&path)?;
    if !raw.starts_with(b"package ") {
        return Ok(None);
    }
    let digest = sha256(path.to_string_lossy().as_bytes());
    let Some(expected) = scalar::handoff::directory_expected(&raw, library, &digest) else {
        return Ok(None);
    };
    // The resolver also loads shared SDK declarations for immutable
    // bindings. Only the project source belongs to the input snapshot.
    let mut inputs = p.sources.iter().filter(|s| !s.shared_native);
    let input = inputs.next();
    if !matches!(input, Some(s) if s.path == path && s.raw.as_bytes() == raw && s.thor && !s.excluded)
        || inputs.next().is_some()
    {
        return Err(mismatch("parser input", &path));
    }
    let name = cwd.file_name().unwrap_or_default().to_string_lossy();
    let out = cwd.join(".thor-rust-build").join(name.as_ref());
    let bin = cwd.join(format!("{name}{}", env::consts::EXE_SUFFIX));
    let runtime = p.backend_runtime.display();
    let file = out
        .join(path.file_name().unwrap_or_default())
        .with_extension("odin");
    let mut args = vec![OsString::from("build"), out.as_os_str().to_owned()];
    args.extend(o.flags.iter().map(OsString::from));
    args.push(format!("-collection:__thor_project={}", out.display()).into());
    args.push(format!("-collection:__thor_runtime={runtime}").into());
    args.push(format!("-collection:thor={runtime}").into());
    args.push("-json-errors".into());
    args.push(format!("-out:{}", bin.display()).into());
    args.push("-max-error-count:10000".into());
    Ok(Some(Check {
        odin: p.frontend.odin.clone(),
        sdk_root: p.native_environment.get("ODIN_ROOT").cloned(),
        args,
        file,
        expected,
    }))
}

impl Check {
    pub(super) fn verify(&self, command: &Command, retry: bool) -> Result<()> {
        // compile_odin can retry serially. run_backend can append the module
        // switch after a failed attempt. Neither may change an earlier argument.
        let mut args = command.get_args();
        let exact = args.by_ref().take(self.args.len()).eq(&self.args);
        let tail: Vec<_> = args.map(|a| a.to_str()).collect();
        let recovery = retry
            && matches!(
                &tail[..],
                [Some("-thread-count:1")]
                    | [Some("-use-single-module")]
                    | [Some("-thread-count:1"), Some("-use-single-module")]
                    | [Some("-use-single-module"), Some("-thread-count:1")]
            );
        // The normalized environment has no overrides beyond a configured
        // SDK mirror. Compare the explicit delta, including removals.
        let environment = self
            .sdk_root
            .iter()
            .map(|root| (OsStr::new("ODIN_ROOT"), Some(root.as_os_str())));
        if command.get_program() != self.odin
            || !command.get_envs().eq(environment)
            || command.get_current_dir().is_some()
            || !exact
            || (!tail.is_empty() && !recovery)
        {
            return Err(mismatch("command", &self.file));
        }
        let mut found = false;
        for item in fs::read_dir(self.file.parent().unwrap())? {
            let entry = item?;
            let path = entry.path();
            if path.extension().is_some_and(|ext| ext == "odin") {
                if found || path != self.file || !entry.file_type()?.is_file() {
                    return Err(mismatch("output inventory", &path));
                }
                found = true;
            }
        }
        if !found
            || fs::metadata(&self.file)?.len() != self.expected.len() as u64
            || crate::platform_io::read(&self.file)? != self.expected
        {
            return Err(mismatch("output bytes", &self.file));
        }
        crate::profile::count("verify.scalar_directories", 1);
        Ok(())
    }
}
