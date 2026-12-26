import ThorHandoffNative

/- Freeze the remaining Rust I/O adapters as reviewed primitives. The
   project hook is read independently by the audit. The directory module
   is read here, including selection, SDK projection and retry handling. -/
namespace ThorHandoffInstalled
open ThorHandoffNative
open ThorHandoffAgreement (candidate)
open ThorHandoffPrefix (salt fresh)
open ThorSharedRoute (present scope command request)
open ThorScalar (text admissible)
open ThorSharedOutput (full)
open ThorIndexPublish (Tracked)
set_option maxRecDepth 128000
set_option maxHeartbeats 3000000

def shipped := include_str "../rust/src/scalar_handoff.rs"

set_option maxRecDepth 256000 in
set_option maxHeartbeats 8000000 in
open ThorHandoffRust in
theorem emitter : shipped.toList = source.toList := by
  simp only [source,String.toList_append,String.join,List.map_cons,ThorHandoffProgram.after,List.map_nil,List.foldl_cons,List.foldl_nil,emit,table,String.toList_ofList]
  rfl

def hook := r###"            let check = scalar_directory::prepare(self)?;
            let mut retry = false;
            self.run_backend(&mut command, |command| {
                evaluationexec::compile_odin(command, std::time::Duration::ZERO, |command, _| {
                    if let Some(boundary) = &check {
                        boundary.verify(command, retry)?;
                        retry = true;
                    }
                    let output = command.output()?;
"###

def adapter := r###"// Independent observation at the shared directory boundary. Never replace
// general frontend diagnostics, edits or the published files with the model.
use super::{scalar, sha256, Command, Error, Project, Result};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
};

const OBJECT: &[&str] = &["### ++ String.intercalate ", " (object.map (fun x => "\"" ++ x ++ "\"")) ++ r###"];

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
"###

def installed := include_str "../rust/src/scalar_directory.rs"

theorem linked : installed.toList = adapter.toList := by
  simp only [adapter,String.toList_append]
  rfl

-- Native surface ends here.
-- No successful observation, chosen salt, correct command, recovered
-- syntax or mandatory review is supplied. The model produces a unique
-- permissible candidate, irrespective of the upstream producer.
theorem unique {lib f w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (digest es slot) (W : Type) (h) :
    let s := text .thor lib f
    ∃ out,
      ThorHandoffAgreement.delivered lib digest s w d es slot (candidate lib s out) ∧
      (∀ actual result, submit lib digest s false actual = some result ↔
        actual = candidate lib s out ∧ result = actual) ∧
      ThorBoundary.Refines (ThorScalarDelivery.source 64 W)
        (ThorSharedOutput.targetFile 64 W (salt digest s) (ThorSharedOutput.shadowed f))
        (request lib h) s out := by
  let s := text .thor lib f
  let out := full (salt digest s) lib f
  have ready : submit lib digest s false (candidate lib s out) = some (candidate lib s out) := by
    rw [first,ThorHandoffAgreement.handoff,ThorHandoffAgreement.active ok size]
    simp [out,s]
  refine ⟨out, ((production ok size files managed digest es slot _ _).mp ready).2,?_,
    ThorSharedOutput.preserves (by decide) W _ (fresh ..).1 ok⟩
  intro actual result
  rw [first,ThorHandoffAgreement.handoff,ThorHandoffAgreement.active ok size]
  by_cases cmp : actual = candidate lib s out
  · subst actual
    simp [out,s,eq_comm]
  · unfold out s at cmp
    simp [out,s,cmp]

-- Require the checked-in checker and reader to be exactly the reviewed
-- programs. This source equality is separate from their Rust semantics.
theorem installedPrograms :
    ThorScalarRust.shipped.toList = ThorScalarRust.moduleText.toList ∧
    shipped.toList = ThorHandoffRust.source.toList ∧
    installed.toList = adapter.toList :=
  ⟨ThorScalarRust.installed,emitter,linked⟩

end ThorHandoffInstalled
