//! Isolated native helpers. No Python process, user callbacks or project entry
//! points are used to evaluate a request.
use super::*;
#[path = "evaluationidentity.rs"]
mod identity;
use crate::{
    ast::{Edit, NodeId, Span},
    semantics::Ref,
};
use std::{
    io::Read,
    thread,
    time::{Duration, Instant},
};

// Native runtime reports use forward slashes even when a Windows source/map
// key uses backslashes. Match only known source paths, preserving component
// case and POSIX literal backslashes. This runs only after helper failure.
fn runtime_path_suffix<'a>(line:&'a str,path:&Path)->Option<&'a str> {
    let native=path.to_string_lossy();
    if let Some(start)=line.find(native.as_ref()) {return line.get(start+native.len()..);}
    let bytes=native.as_bytes();
    if !cfg!(windows) && !(bytes.len()>2 && bytes[0].is_ascii_alphabetic() && bytes[1]==b':') {return None;}
    let forward=native.replace('\\',"/");
    for mut spelling in [forward.clone(),forward.replace('/',"\\")] {
        if let Some(start)=line.find(&spelling) {return line.get(start+spelling.len()..);}
        if spelling.as_bytes().get(1)==Some(&b':') {
            let drive=spelling.as_bytes()[0];
            let alternate=if drive.is_ascii_lowercase(){drive.to_ascii_uppercase()}else{drive.to_ascii_lowercase()};
            spelling.replace_range(..1,&char::from(alternate).to_string());
            if let Some(start)=line.find(&spelling) {return line.get(start+spelling.len()..);}
        }
    }
    None
}

#[cfg(test)]
mod runtime_path_tests {
    use super::*;
    #[cfg(windows)]
    #[test]
    fn executable_start_waits_for_a_temporary_writer() {
        use std::os::windows::{fs::OpenOptionsExt,process::CommandExt};
        let root=env::temp_dir().join(format!("thor-locked-image-{}-{}",std::process::id(),std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        fs::create_dir(&root).unwrap();let program=root.join("test-image.exe");
        fs::copy(env::current_exe().unwrap(),&program).unwrap();
        let held=fs::OpenOptions::new().write(true).share_mode(1).open(&program).unwrap();
        let (sender,receiver)=std::sync::mpsc::channel();
        let worker=thread::spawn(move||{
            let mut command=Command::new(program);
            command.arg("--list").stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).creation_flags(0x08000000);
            sender.send(()).unwrap();let mut child=HelperProcess::spawn(&mut command)?;
            let status=child.child.wait()?;child.stop();Ok::<_,std::io::Error>(status)
        });
        receiver.recv().unwrap();thread::sleep(Duration::from_millis(40));drop(held);
        let result=worker.join().unwrap();fs::remove_dir_all(root).unwrap();
        if !result.is_ok_and(|status|status.success()) {panic!("native image could not start after its writer closed");}
    }

    #[test]
    fn windows_runtime_paths_keep_unicode_and_drive_aliases() {
        let path=Path::new(r"C:\héllo\Main.thor");
        assert_eq!(runtime_path_suffix("c:/héllo/Main.thor(3:17) panic: failed",path),Some("(3:17) panic: failed"));
        assert_eq!(runtime_path_suffix("C:/héllo/main.thor(3:17)",path),None);
        assert_eq!(runtime_path_suffix("other.thor(3:17)",path),None);
    }
}

#[cfg(unix)]
use std::sync::atomic::{AtomicUsize, Ordering};

// The low bit records SIGTERM. The remaining bits count live evaluation
// directories so the CLI can defer exit until their children and files are gone.
#[cfg(unix)]
static EVALUATION_STATE: AtomicUsize = AtomicUsize::new(0);

#[cfg(unix)]
pub fn cancel_active_evaluation() -> bool {
    EVALUATION_STATE.fetch_or(1, Ordering::Relaxed) >= 2
}

#[cfg(unix)]
pub fn evaluation_cancelled() -> bool {
    EVALUATION_STATE.load(Ordering::Relaxed) & 1 != 0
}

#[cfg(not(unix))]
fn evaluation_cancelled() -> bool {
    false
}

pub(super) fn check_cancellation() -> Result<()> {
    if evaluation_cancelled() {
        return Err(Error::new("Compile-time evaluation cancelled."));
    }
    Ok(())
}

struct ActiveEvaluation;
impl ActiveEvaluation {
    fn enter() -> Result<Self> {
        #[cfg(unix)]
        EVALUATION_STATE.fetch_add(2, Ordering::Relaxed);
        let active = Self;
        check_cancellation()?;
        Ok(active)
    }
}
impl Drop for ActiveEvaluation {
    fn drop(&mut self) {
        #[cfg(unix)]
        EVALUATION_STATE.fetch_sub(2, Ordering::Relaxed);
    }
}

struct Temporary {
    path: PathBuf,
    _active: ActiveEvaluation,
}
impl Temporary {
    fn new() -> Result<Self> {
        let active = ActiveEvaluation::enter()?;
        for sequence in 0..100 {
            let clock = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos();
            let path = env::temp_dir().join(format!(
                "thor-rust-run-{}-{clock}-{sequence}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => {
                    let mut work = Self { path, _active: active };
                    work.path = crate::project::canonicalize(&work.path)?;
                    return Ok(work);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error.into()),
            }
        }
        Err(Error::new(
            "could not create an isolated compile-time helper directory",
        ))
    }
}
impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
pub(crate) struct Captured {
    pub(crate) status: std::process::ExitStatus,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
    pub(crate) timed_out: bool,
    pub(crate) oversized: bool,
}
pub(crate) struct Executed {
    pub(crate) value: Value,
    pub(crate) target: Option<String>,
}

struct HelperProcess {
    child: std::process::Child,
    stopped: bool,
}
impl HelperProcess {
    fn spawn(command: &mut Command) -> std::io::Result<Self> {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let child=crate::platform_io::retry_sharing(||command.spawn())?;
        Ok(Self {child,stopped:false})
    }
    fn stop(&mut self) {
        if self.stopped {
            return;
        }
        self.stopped = true;
        #[cfg(unix)]
        {
            // Compiler descendants inherit the helper's isolated group and pipes.
            // Terminate them before joining the output readers, including when
            // the group leader has already exited. Keep the library safe Rust.
            use rustix::process::{kill_process_group, Pid, Signal};
            let _ = kill_process_group(Pid::from_child(&self.child), Signal::KILL);
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Drop for HelperProcess {
    fn drop(&mut self) {
        self.stop();
    }
}

fn drain(mut pipe: impl Read, limit: usize) -> std::io::Result<(Vec<u8>, bool)> {
    let mut bytes = vec![];
    let mut chunk = [0; 8192];
    let mut oversized = false;
    loop {
        let count = pipe.read(&mut chunk)?;
        if count == 0 {
            break;
        }
        let available = limit.saturating_sub(bytes.len());
        oversized |= count > available;
        bytes.extend_from_slice(&chunk[..count.min(available)]);
    }
    Ok((bytes, oversized))
}

#[cfg(all(test, unix))]
mod process_tests {
    use super::*;

    #[test]
    fn only_a_silent_compiler_fault_gets_one_serial_retry() {
        use std::os::unix::process::ExitStatusExt;
        for (action, signal, detail, explicit, expected) in [
            ("build", libc::SIGSEGV, "", false, 2),
            ("check", libc::SIGSEGV, "", false, 2),
            ("run", libc::SIGSEGV, "", false, 1),
            ("test", libc::SIGSEGV, "", false, 1),
            ("build", libc::SIGSEGV, "checker diagnostic", false, 1),
            ("build", libc::SIGSEGV, "", true, 1),
            ("build", libc::SIGTERM, "", false, 1),
            ("build", 0, "", false, 1),
        ] {
            let mut compiler = Command::new("odin");
            compiler.arg(action);
            if explicit {
                compiler.arg("-thread-count:4");
            }
            let mut attempts = 0;
            let limit = Duration::from_secs(30);
            let result = compile_observed(&mut compiler, limit, |command, timeout| {
                attempts += 1;
                let serial = command.get_args().any(|arg| arg == "-thread-count:1");
                assert_eq!(serial, attempts == 2);
                assert!(!timeout.is_zero() && timeout <= limit);
                Ok(Captured {
                    status: std::process::ExitStatus::from_raw(signal),
                    stdout: vec![],
                    stderr: detail.as_bytes().to_vec(),
                    timed_out: false,
                    oversized: false,
                })
            }, "native", || None).expect("simulated compilation");
            assert_eq!(attempts, expected);
            assert_eq!(result.stderr, detail.as_bytes());
            assert_eq!(result.status.success(), signal == 0);
        }
    }

    #[test]
    fn journal_keeps_first_attempt_even_if_recovery_succeeds() {
        use std::os::unix::process::ExitStatusExt;
        let tmp = Temporary::new().unwrap();
        let dir = tmp.path.join("journal");
        for (signal, message, next, retry) in [
            (libc::SIGSEGV, "", 0, true),
            (libc::SIGSEGV, "", 1, true),
            (libc::SIGSEGV, "diagnostic", 0, false),
            (libc::SIGTRAP, "compiler assertion", 0, false),
        ] {
            let mut compiler = Command::new("odin");
            compiler.args(["build", "fixture", "-debug", "-define:NAME=private_setting"]);
            let mut calls = 0;
            let result = compile_observed(&mut compiler, Duration::ZERO, |_, _| {
                calls += 1;
                if calls == 2 {
                    let first = fs::read_dir(&dir)?.next().unwrap()?.path();
                    let text = fs::read_to_string(first)?;
                    assert_eq!(text.lines().count(), 1);
                }
                Ok(Captured {
                    status: std::process::ExitStatus::from_raw(if calls == 1 { signal } else { next << 8 }),
                    stdout: vec![], stderr: message.as_bytes().to_vec(),
                    timed_out: false, oversized: false,
                })
            }, "helper", || Some(dir.clone())).unwrap();
            let path = fs::read_dir(&dir).unwrap().next().unwrap().unwrap().path();
            let raw = fs::read_to_string(&path).unwrap();
            let events: Vec<Value> = raw.lines().map(|s| serde_json::from_str(s).unwrap()).collect();
            assert_eq!(events.len(), if retry { 2 } else { 1 });
            assert_eq!(events.len(), calls);
            assert_eq!(events[0]["phase"], "helper");
            assert_eq!(events[0]["signal"], signal);
            assert_eq!(events[0]["stderr"], message);
            assert_eq!(events[0]["retry_planned"], retry);
            assert_eq!(events[0]["flags"][0], "-debug");
            assert!(!raw.contains("private_setting"));
            if retry {
                assert_eq!(events[1]["recovered"], next == 0);
            }
            assert_eq!(result.status.success(), retry && next == 0);
            fs::remove_file(path).unwrap();
        }
    }

    #[test]
    fn ordinary_errors_and_runner_limits_do_not_enter_the_fault_log() {
        use std::os::unix::process::ExitStatusExt;
        for (status, timed_out, oversized) in [
            (0, false, false), (1 << 8, false, false),
            (libc::SIGKILL, true, false), (libc::SIGSEGV, false, true),
        ] {
            let mut command = Command::new("odin");
            command.arg("check");
            let result = compile_observed(&mut command, Duration::ZERO, |_, _| Ok(Captured {
                status: std::process::ExitStatus::from_raw(status),
                stdout: vec![], stderr: vec![], timed_out, oversized,
            }), "native", || panic!("not a backend fault")).unwrap();
            assert_eq!(result.status.into_raw(), status);
        }
    }

    #[test]
    fn compiler_retry_can_recover_without_a_deadline() {
        use std::os::unix::process::ExitStatusExt;
        let mut compiler = Command::new("odin");
        compiler.arg("build");
        let mut attempts = 0;
        let result = compile_observed(&mut compiler, Duration::ZERO, |command, timeout| {
            attempts += 1;
            let serial = command.get_args().any(|arg| arg == "-thread-count:1");
            assert!(timeout.is_zero());
            Ok(Captured {
                status: std::process::ExitStatus::from_raw(if serial { 0 } else { libc::SIGSEGV }),
                stdout: vec![],
                stderr: vec![],
                timed_out: false,
                oversized: false,
            })
        }, "native", || None).expect("simulated serial recovery");
        assert_eq!(attempts, 2);
        assert!(result.status.success());
    }

    #[test]
    fn zero_timeout_waits_for_successful_helper_output() {
        let result = capture(
            Command::new("/bin/sh").args(["-c", "sleep 0.05; printf done"]),
            Duration::ZERO,
        ).expect("capture unlimited helper process");
        if !result.status.success() || result.timed_out || result.stdout != b"done" {
            panic!("unlimited helper did not complete successfully");
        }
    }

    #[test]
    fn inherited_pipes_do_not_extend_a_helper_deadline_or_keep_children_alive() {
        for script in ["sleep 2 & wait", "sleep 2 & exit 0"] {
            let started = Instant::now();
            let result = capture(
                Command::new("/bin/sh").args(["-c", script]),
                Duration::from_millis(100),
            )
            .expect("capture helper process");
            let elapsed = started.elapsed();
            if elapsed >= Duration::from_millis(900) {
                panic!("inherited helper pipes delayed cleanup for {elapsed:?}: {script}");
            }
            if script.ends_with("wait") != result.timed_out {
                panic!("helper deadline changed its result: {script}");
            }
        }
    }
}

/// Capture a helper with an optional deadline. A zero duration is unlimited.
pub(crate) fn capture(command: &mut Command, timeout: Duration) -> Result<Captured> {
    // Toolchain identity queries can run before a helper directory is created.
    // Their children need the same signal-driven cleanup as evaluation itself.
    let _active = ActiveEvaluation::enter()?;
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut process = HelperProcess::spawn(command).map_err(|error|Error::new(format!("Cannot start {}: {error}",command.get_program().to_string_lossy())))?;
    let child = &mut process.child;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| Error::new("helper stdout unavailable"))?;
    let stderr = child
        .stderr
        .take()
        .ok_or_else(|| Error::new("helper stderr unavailable"))?;
    let waiter = thread::current();
    let wake = waiter.clone();
    let output = thread::spawn(move || {
        let result = drain(stdout, 16 * 1024 * 1024);
        wake.unpark();
        result
    });
    let errors = thread::spawn(move || {
        let result = drain(stderr, 16 * 1024 * 1024);
        waiter.unpark();
        result
    });
    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        let cancelled = evaluation_cancelled();
        if cancelled || (!timeout.is_zero() && start.elapsed() >= timeout) {
            timed_out = !cancelled;
            let _ = child.kill();
            break child.wait()?;
        }
        // EOF usually coincides with exit. Children can also close their pipes
        // early or pass them to descendants, so still check the process deadline.
        let interval = if output.is_finished() && errors.is_finished() { 1 } else { 10 };
        thread::park_timeout(Duration::from_millis(interval));
    };
    process.stop();
    let (stdout, large_out) = output
        .join()
        .map_err(|_| Error::new("helper stdout reader failed"))??;
    let (stderr, large_err) = errors
        .join()
        .map_err(|_| Error::new("helper stderr reader failed"))??;
    check_cancellation()?;
    Ok(Captured {
        status,
        stdout,
        stderr,
        timed_out,
        oversized: large_out || large_err,
    })
}
// The optional journal is written only for abnormal process exits. Keep the
// first attempt before starting a retry, even if the retry is interrupted.
// Do not copy program arguments, environment values or -define contents.
fn append_attempt(log: &mut fs::File, event: Value) -> Result<()> {
    use std::io::Write;
    let mut bytes = serde_json::to_vec(&event)?;
    bytes.push(b'\n');
    log.write_all(&bytes)?;
    Ok(())
}

fn journal_dir() -> Option<PathBuf> {
    env::var_os("THOR_ODIN_FAILURE_DIR").filter(|s| !s.is_empty()).map(PathBuf::from)
}

fn record_fault(folder: PathBuf, command: &Command, first: &Captured, phase: &str, signal: i32, retry: bool)
    -> Result<fs::File>
{
    use std::sync::atomic::{AtomicU64, Ordering};
    static ID: AtomicU64 = AtomicU64::new(0);
    fs::create_dir_all(&folder)?;
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default().as_nanos();
    let file = folder.join(format!("odin-{stamp}-{}-{}.jsonl", std::process::id(),
                                   ID.fetch_add(1, Ordering::Relaxed)));
    let mut log = fs::OpenOptions::new().create_new(true).write(true).open(file)?;
    let flags: Vec<_> = command.get_args().filter_map(|s| s.to_str()).filter(|s| {
        matches!(*s, "-use-single-module" | "-use-separate-modules" | "-debug")
            || s.starts_with("-thread-count:") || s.starts_with("-o:")
    }).collect();
    let diagnostics = &first.stderr[..first.stderr.len().min(4096)];
    append_attempt(&mut log, json!({
        "attempt": 1, "phase": phase, "signal": signal, "retry_planned": retry,
        "compiler": command.get_program().to_string_lossy(),
        "action": command.get_args().next().and_then(|x| x.to_str()),
        "flags": flags, "test": env::var("THOR_TEST_CASE").ok(),
        "stderr": String::from_utf8_lossy(diagnostics),
        "stderr_bytes": first.stderr.len(), "stdout_bytes": first.stdout.len(),
    }))?;
    Ok(log)
}

// Odin can terminate without a diagnostic while compiling in parallel.
// Retry only a compiler invocation, within the same deadline.
// A user program or an already-started #run expression must never be replayed.
pub(super) fn compile_odin(
    command: &mut Command,
    timeout: Duration,
    run: impl FnMut(&mut Command, Duration) -> Result<Captured>,
) -> Result<Captured> {
    compile_observed(command, timeout, run, "native", journal_dir)
}

fn compile_observed(
    command: &mut Command,
    timeout: Duration,
    mut run: impl FnMut(&mut Command, Duration) -> Result<Captured>,
    phase: &str,
    journal: impl FnOnce() -> Option<PathBuf>,
) -> Result<Captured> {
    let start = Instant::now();
    let first = run(command, timeout)?;
    #[cfg(unix)]
    let (signal, can_retry) = {
        use std::os::unix::process::ExitStatusExt;
        let signal = first.status.signal();
        (signal, signal == Some(libc::SIGSEGV))
    };
    #[cfg(not(unix))]
    let (signal, can_retry): (Option<i32>, bool) = (None, false);
    let Some(signal) = signal.filter(|_| !first.timed_out && !first.oversized) else {
        return Ok(first);
    };
    let retry = can_retry && first.stdout.is_empty() && first.stderr.is_empty()
        && matches!(command.get_args().next().and_then(|s| s.to_str()), Some("build" | "check"))
        && !command.get_args().any(|a| a.to_string_lossy().starts_with("-thread-count:"))
        && (timeout.is_zero() || start.elapsed() < timeout);
    crate::profile::event("backend.fault", || json!({"signal":signal, "retry_planned":retry, "phase":phase}));
    let log = journal().map(|dir| record_fault(dir, command, &first, phase, signal, retry)).transpose()?;
    let remaining = timeout.saturating_sub(start.elapsed());
    if !retry || (!timeout.is_zero() && remaining.is_zero()) {
        return Ok(first);
    }
    check_cancellation()?;
    crate::profile::count("backend.serial_retries", 1);
    command.arg("-thread-count:1");
    let second = run(command, remaining);
    let recovered = second.as_ref().is_ok_and(|c| c.status.success() && !c.timed_out && !c.oversized);
    crate::profile::event("backend.retry", || json!({"recovered": recovered, "phase":phase}));
    if let Some(mut log) = log {
        append_attempt(&mut log, json!({
            "attempt": 2, "recovered": recovered,
            "status": second.as_ref().ok().map(|c| c.status.to_string()),
        }))?;
    }
    second
}

impl Project {
    /// Construct a helper from the already selected source snapshot. In
    /// particular, a file-entry request never rediscovers unrelated files.
    pub fn evaluation_helper(&self, expression: Ref, destination: PathBuf) -> Result<Self> {
        self.evaluation_helper_with_context(
            expression,
            destination,
            &crate::evaluation::Context::default(),
            crate::evaluation::Mode::Value,
        )
    }
    pub(crate) fn evaluation_helper_with_context(
        &self,
        expression: Ref,
        destination: PathBuf,
        context: &crate::evaluation::Context<'_>,
        mode: crate::evaluation::Mode,
    ) -> Result<Self> {
        let mut resolver = self.resolver();
        resolver.set_evaluations(context.results.clone());
        resolver.prepare_contexts();
        crate::specialization::Specializations::apply_bindings(context.bindings, &mut resolver);
        let mut plan =
            crate::evaluation::Plan::with_context(&mut resolver, expression, context, mode)?;
        let entry = self.sources[plan.entry_file]
            .path
            .parent()
            .ok_or_else(|| Error::new("evaluation source has no package"))?
            .to_path_buf();
        let mut flags: Vec<_> = self
            .options
            .flags
            .iter()
            .filter(|flag| {
                !["-out:", "-build-mode:", "-vet", "-target:"]
                    .iter()
                    .any(|prefix| flag.starts_with(prefix))
                    && !matches!(flag.as_str(), "-keep-executable" | "-no-entry-point")
                    && crate::cli::helper_flag(flag)
            })
            .cloned()
            .collect();
        if flags.iter().any(|flag| flag.starts_with("-define:"))
            && !flags.iter().any(|flag| flag == "-ignore-unused-defineables")
        {
            flags.push("-ignore-unused-defineables".into());
        }
        let mut sources = self.sources.clone();
        let mode = self
            .options
            .flags
            .iter()
            .find_map(|flag| flag.strip_prefix("-build-mode:"))
            .unwrap_or("exe");
        let mode = match mode {
            "dll" | "shared" | "dynamic" => "Dynamic",
            "static" | "lib" => "Static",
            "obj" | "object" => "Object",
            "asm" | "assembly" | "assembler" => "Assembly",
            "llvm" | "llvm-ir" => "LLVM_IR",
            _ => "Executable",
        };
        for (file, source) in sources.iter_mut().enumerate() {
            if source.shared_native
                && !source.path.starts_with(self.options.root.join("runtime"))
                && !crate::evaluation::compiler_support(source)
            {
                if let Some(span) = source.node(NodeId(0)).spans.get("package").copied() {
                    let name = format!(
                        "thor_eval_{}",
                        &sha256(source.path.parent().unwrap().to_string_lossy().as_bytes())[..12]
                    );
                    source.edits.push(Edit { span, text: name });
                }
            }
            if source.path.parent() == Some(entry.as_path()) {
                if let Some(span) = source.node(NodeId(0)).spans.get("package").copied() {
                    source.edits.push(Edit {
                        span,
                        text: "main".into(),
                    });
                }
            }
            let selection_edits =
                source.info["selection_tags"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Span::from_wire)
                    .map(|span| Edit {
                        span,
                        text: String::new(),
                    }).collect::<Vec<_>>();
            source.edits.extend(selection_edits);
            // Both spellings must occur literally in the source for an Ident
            // or Selector to denote these builtins. Resolve shadowing as usual.
            if !source.raw.contains("ODIN_TEST") && !source.raw.contains("ODIN_BUILD_MODE") {
                continue;
            }
            let view = plan.files.get_mut(&source.path).unwrap();
            for (index, node) in source.nodes.iter().enumerate() {
                let id = Ref {
                    file,
                    node: NodeId(index),
                };
                let name = if node.kind == "Ident" {
                    let name = source.text(id.node);
                    if !matches!(name, "ODIN_TEST" | "ODIN_BUILD_MODE") {
                        continue;
                    }
                    let binding = node.parent.is_some_and(|parent| {
                        let kind = source.node(parent).kind.as_str();
                        matches!(kind, "PolyType" | "EnumType" | "ImplicitSelector")
                            || matches!(kind, "Declaration" | "Field" | "Range" | "TypeSwitch")
                                && source.group(parent, "names").contains(&id.node)
                            || matches!(kind, "Selector" | "FieldValue")
                                && source.role(parent, "field") == Some(id.node)
                    });
                    (!binding && resolver.native_builtin(id, name)).then(|| name.to_owned())
                } else if node.kind == "Selector" {
                    if !source.role(id.node, "field").is_some_and(|field| {
                        matches!(source.text(field), "ODIN_TEST" | "ODIN_BUILD_MODE")
                    }) {
                        continue;
                    }
                    crate::evaluation::library_member(&resolver, id, "base:builtin")
                } else {
                    None
                };
                // A shadowing declaration always wins over builtin context.
                let value = match name.as_deref() {
                    Some("ODIN_TEST") => Some(self.frontend.test.to_string()),
                    Some("ODIN_BUILD_MODE") => Some(format!("type_of(ODIN_BUILD_MODE).{mode}")),
                    _ => None,
                };
                if let Some(value) = value {
                    view.values.insert(id.node, value);
                }
            }
        }
        Ok(Self {
            timings: BTreeMap::new(),
            publish_layout: None,
            native_override: None,
            collected_diagnostics: None,
            options: Options {
                odin_compatible: self.options.odin_compatible,
                native_policy_probe: false,
                native_policy_only: false,
                command: "build".into(),
                entry,
                output: None,
                cache: None,
                odin: self.options.odin.clone(),
                flags,
                args: vec![],
                no_cache: self.options.no_cache,
                json: true,
                root: self.options.root.clone(),
                maps: false,
                tracking: "off".into(),
                no_sanitize: true,
                overlays: self.options.overlays.clone(),
                editor_info: false,
                run_timeout: self.options.run_timeout,
                comptime: self.options.comptime,
                fn_safety: self.options.fn_safety,
                clear_cache: false,
                cache_report: false,
                raw_diagnostics: false,
                vet: None,
                vet_apply: false,
                vet_ask: false,
                unverified: Default::default(),
            },
            frontend: self.frontend.clone(),
            sources,
            destination,
            outputs: BTreeMap::new(),
            emit_certificate: false,
            errors: HashMap::new(),
            editor_info: vec![],
            fn_safety_diagnostics: vec![],
            fn_safety_proofs: None,
            contract_sites: None,
            vet_constants: Default::default(),
            evaluated: context.results.clone(),
            specialized: context.cases.clone(),
            evaluation_scheduled: true,
            evaluation_skips: context.skips.clone(),
            evaluation_witnesses: self.evaluation_witnesses.clone(),
            related: HashMap::new(),
            type_sites: HashMap::new(),
            pure_error_sites: HashMap::new(),
            pure_call_paths: BTreeMap::new(),
            collections: self.collections.clone(),
            common: self.common.clone(),
            file_entry: false,
            memory: crate::memory::Memory::select("build", &[], "off", true)?,
            native_environment: BTreeMap::new(),
            backend_runtime: PathBuf::new(),
            evaluation: Some(plan),
            type_probes: BTreeMap::new(),
            type_probe_imports: BTreeMap::new(),
            source_facts: self.source_facts.clone(),
            resolver_index: self.resolver_index.clone(),
            resolver_state: std::cell::RefCell::new(None),
            permission_cache: std::cell::RefCell::default(),
            #[cfg(unix)]
            output_lease: Default::default(),
            parsed_imports: HashMap::new(),
        })
    }
    pub fn execute_evaluation(&self, expression: Ref, timeout: Duration) -> Result<Value> {
        self.execute_evaluation_with_context(
            expression,
            timeout,
            &crate::evaluation::Context::default(),
            crate::evaluation::Mode::Value,
        )
        .map(|executed| executed.value)
    }
    pub(crate) fn execute_evaluation_with_context(
        &self,
        expression: Ref,
        timeout: Duration,
        context: &crate::evaluation::Context<'_>,
        mode: crate::evaluation::Mode,
    ) -> Result<Executed> {
        let _phase = crate::profile::span("evaluation.native_helper");
        check_cancellation()?;
        let source = &self.sources[expression.file];
        let site = source
            .node(expression.node)
            .parent
            .filter(|id| source.node(*id).kind == "Run")
            .unwrap_or(expression.node);
        let label = if source.node(site).kind == "Run" {
            "#run"
        } else {
            "Compile-time"
        };
        let fail = |message: String| Error::at(source, source.node(site).span, message);
        if let Some((os, arch)) = &self.frontend.target {
            let host_os = if env::consts::OS == "macos" {
                "darwin"
            } else {
                env::consts::OS
            };
            let host_arch = match env::consts::ARCH {
                "x86_64" => "amd64",
                "aarch64" => "arm64",
                arch => arch,
            };
            if os != host_os || arch != host_arch {
                return Err(fail("Compile-time execution supports native targets only; host execution cannot evaluate a cross-target program.".into()));
            }
        }
        let request_key = self.evaluation_request_key(expression, context, mode);
        if let Some(cache) = context.cache {
            let record = cache.borrow().read_record("request-v1", request_key.as_deref());
            if let Some(record) = record {
                if let Some(target) = record["target"].as_str().filter(|target| !context.cache_misses.contains(*target)) {
                    if record.get("inputs").is_some_and(|inputs|
                        crate::evaluationinputs::Inputs::new(Some(inputs.clone())).valid()) {
                        let value = cache.borrow_mut().get(Some(target));
                        if let Some(value) = value {
                            check_cancellation()?;
                            cache.borrow_mut().prepared_hits += 1;
                            crate::profile::count("evaluation.request_hits", 1);
                            return Ok(Executed { value, target: Some(target.into()) });
                        }
                    }
                }
            }
        }
        crate::profile::count("evaluation.helper_preparations", 1);
        let work = Temporary::new()?;
        let mut helper =
            self.evaluation_helper_with_context(expression, work.path.join("source"), context, mode).map_err(|mut error| {
                error.evaluation_ineligible = !error.diagnostics.is_empty(); error
            })?;
        if let Some(plan) = &helper.evaluation {
            helper.specialized.retain(|node, cases| {
                if !plan.emits(&helper.sources[node.file], node.node) {
                    return false;
                }
                cases.retain(|_, case| {
                    case.bindings
                        .values()
                        .all(|binding| plan.emits_type(&binding.typ, &helper.sources))
                });
                !cases.is_empty()
            });
        }
        // Nominal scope positions belong to this generated helper, rather
        // than an earlier helper or the eventual user executable.
        let mut cases = std::mem::take(&mut helper.specialized);
        helper.resolve_evaluation_identities(
            &helper.evaluated,
            &helper.evaluation_skips,
            &mut cases,
        )?;
        helper.specialized = cases;
        let target = helper.lower().map_err(|mut error| {
            error.evaluation_ineligible = !error.diagnostics.is_empty(); error
        })?;
        let flags = helper.native_flags();
        let mut cache = context.cache.map(|cache| cache.borrow_mut());
        let generated = if cache.as_ref().is_some_and(|cache| cache.enabled) {
            helper
                .outputs
                .iter()
                .map(|(path, (_, emitted))| (path.clone(), emitted.text.as_bytes().to_vec()))
                .collect()
        } else {
            BTreeMap::new()
        };
        let key = cache.as_mut().and_then(|cache| {
            cache.key(
                &self.sources,
                crate::evaluationcache::HelperCode {
                    destination: &helper.destination,
                    flags: &flags,
                    target: &target,
                    generated: &generated,
                },
                &helper.frontend.odin,
                &self.options.root,
            )
        });
        let request_inputs = request_key.as_ref().map(|_| self.evaluation_request_inputs(&helper));
        if let Some(value) = cache.as_mut().and_then(|cache| {
            cache.get(
                key.as_deref()
                    .filter(|key| !context.cache_misses.contains(*key)),
            )
        }) {
            if let (Some(cache), Some(inputs)) = (&cache, &request_inputs) {
                Self::remember_evaluation_request(cache, request_key.as_deref(), key.as_deref(), inputs);
            }
            return Ok(Executed { value, target: key });
        }
        let executable = work.path.join(format!("helper{}", env::consts::EXE_SUFFIX));
        let mut command = Command::new(&helper.frontend.odin);
        command
            .envs(&helper.native_environment)
            .arg("build")
            .arg(&target)
            .args(&flags)
            .arg(format!("-out:{}", executable.display()))
            .arg("-json-errors");
        if !flags
            .iter()
            .any(|flag| flag.starts_with("-max-error-count:"))
        {
            command.arg("-max-error-count:10000");
        }
        crate::profile::count("evaluation.helper_compilations", 1);
        let _backend = crate::profile::span("evaluation.helper_backend");
        let compile_timeout = if timeout.is_zero() {
            Duration::ZERO
        } else {
            timeout.max(Duration::from_secs(30))
        };
        let built = helper
            .run_backend(&mut command, |command| {
                compile_observed(command, compile_timeout, capture, "helper", journal_dir)
            })
            .map_err(|error| {
                fail(format!(
                    "{label} could not start the helper compiler: {error}"
                ))
            })?;
        drop(_backend);
        if built.timed_out {
            return Err(fail(format!("{label} helper compilation timed out.")));
        }
        if !built.status.success() {
            let errors = serde_json::from_slice::<Value>(&built.stderr)
                .ok()
                .and_then(|packet| packet["errors"].as_array().cloned())
                .unwrap_or_default();
            let mut diagnostics = helper.translate(&errors);
            let package_names = helper.sources.iter().filter_map(|source| {
                let span = *source.node(NodeId(0)).spans.get("package")?;
                let name = source.edits.iter().find(|edit| edit.span == span && edit.text.starts_with("thor_eval_"))?;
                Some((format!("{}.", name.text), format!("{}.", source.slice(span))))
            }).collect::<BTreeMap<_, _>>();
            for diagnostic in &mut diagnostics {
                if let Some(messages) = diagnostic["msgs"].as_array_mut() {
                    for message in messages {
                        if let Some(text) = message.as_str() {
                            let restored = package_names.iter().fold(text.to_owned(), |text, (internal, original)| {
                                text.replace(internal, original)
                            });
                            *message = json!(restored);
                        }
                    }
                }
                if diagnostic["pos"].is_null() {
                    diagnostic["pos"] = fail(String::new()).diagnostics[0]["pos"].clone();
                }
                if diagnostic["pos"]["file"].as_str().is_some_and(|file| {
                    helper
                        .sources
                        .iter()
                        .any(|unit| unit.shared_native && unit.path == Path::new(file))
                }) {
                    let note = json!({"pos":diagnostic["pos"],"msgs":["Purity violation in standard-library source."]});
                    diagnostic["pos"] = fail(String::new()).diagnostics[0]["pos"].clone();
                    diagnostic["related"]
                        .as_array_mut()
                        .map(|notes| notes.push(note.clone()))
                        .unwrap_or_else(|| {
                            diagnostic["related"] = json!([note]);
                        });
                }
            }
            if !diagnostics.is_empty() {
                return Err(Error {
                    message: "Compile-time helper compilation failed.".into(),
                    diagnostics,
                    unsupported: false,
                    exit_status: 1,
                    evaluation_ineligible: true,
                });
            }
            let detail = String::from_utf8_lossy(if built.stderr.is_empty() {
                &built.stdout
            } else {
                &built.stderr
            })
            .chars()
            .take(1000)
            .collect::<String>();
            return Err(fail(format!(
                "{label} helper compilation failed ({}). {detail}",
                built.status
            )));
        }
        let execution = crate::profile::span("evaluation.helper_execution");
        let result = capture(&mut Command::new(executable), timeout).map_err(|error| {
            fail(format!(
                "{label} could not start the evaluation helper: {error}"
            ))
        })?;
        drop(execution);
        if result.timed_out {
            return Err(fail(format!(
                "{label} execution exceeded the {} second timeout.",
                timeout.as_secs_f64()
            )));
        }
        if !result.status.success() {
            let stderr = String::from_utf8_lossy(&result.stderr);
            let detail = stderr
                .lines()
                .find(|line| {
                    [
                        "panic",
                        "assertion",
                        "runtime error",
                        "out of range",
                        "division by zero",
                    ]
                    .iter()
                    .any(|word| line.to_lowercase().contains(word))
                })
                .unwrap_or("");
            let detail = helper.remap_references(detail);
            let detail = detail.find("panic:").or_else(||detail.find("assertion failure:"))
                .map(|start| &detail[start..]).unwrap_or(&detail);
            let mut error = fail(format!(
                "{label} execution failed ({}). {}",
                result.status,
                if detail.is_empty() {
                    "The helper terminated without a runtime error message; run this call in a debug build to investigate.".into()
                } else {
                    detail.chars().take(300).collect::<String>()
                }
            ));
            if detail.contains("panic: unexpected failure") && stderr.lines().any(|line|line.starts_with("  expression: ")) {
                if let Some(messages)=error.diagnostics[0]["msgs"].as_array_mut() {
                    messages.extend(stderr.lines().filter(|line|["  expression: ","  procedure: ","  error: "].iter().any(|prefix|line.starts_with(prefix)))
                        .map(|line|json!(line.trim().chars().take(2000).collect::<String>())));
                }
                if let Some(origin)=self.original_optional_failure_origin(&stderr) {
                    let unit=self.sources.iter().find(|unit|unit.path==Path::new(&origin.file)).unwrap();
                    let (line,column)=unit.position(origin.span.start);
                    error.diagnostics[0]["related"]=json!([{"pos":{"file":origin.file,"offset":origin.span.start,"end_offset":origin.span.end,"line":line,"column":column},"message":"or_panic failed here."}]);
                }
            }
            let origin=error.diagnostics[0]["related"].is_null().then(||helper.evaluation_failure_origin(&stderr)).flatten();
            if let Some(origin) = origin {
                let unit = helper
                    .sources
                    .iter()
                    .find(|unit| unit.path == Path::new(&origin.file))
                    .unwrap();
                let (line, column) = unit.position(origin.span.start);
                let (end_line, end_column) = unit.position(origin.span.end);
                error.diagnostics[0]["related"] = json!([{"pos":{"file":origin.file,"offset":origin.span.start,"end_offset":origin.span.end,"line":line,"column":column,"end_line":end_line,"end_column":end_column},
                    "msgs":["Compile-time execution failed here."]}]);
            }
            error.diagnostics[0]["stage"] = json!("evaluation");
            return Err(error);
        }
        if result.oversized {
            return Err(fail("Compile-time result exceeds 16 MiB.".into()));
        }
        let value =
            crate::values::decode(&result.stdout).map_err(|error| fail(error.to_string()))?;
        crate::values::validate(&value).map_err(|error| fail(error.to_string()))?;
        if let Some(cache) = &mut cache {
            if key.is_some() {
                let current = cache.key(
                    &self.sources,
                    crate::evaluationcache::HelperCode {
                        destination: &helper.destination,
                        flags: &flags,
                        target: &target,
                        generated: &generated,
                    },
                    &helper.frontend.odin,
                    &self.options.root,
                );
                if current != key {
                    return Err(fail("#run resource inputs changed during evaluation; compile again with stable inputs.".into()));
                }
            }
            cache.put(key.as_deref(), &value);
            if let Some(inputs) = &request_inputs {
                Self::remember_evaluation_request(cache, request_key.as_deref(), key.as_deref(), inputs);
            }
        }
        Ok(Executed { value, target: key })
    }
    fn original_optional_failure_origin(&self, stderr: &str) -> Option<crate::emit::Origin> {
        for line in stderr.lines().filter(|line|line.contains("panic: unexpected failure")) {
            for source in &self.sources {
                let path=source.path.to_string_lossy();
                let Some(tail)=runtime_path_suffix(line,&source.path) else {continue;};
                let coordinates=tail.strip_prefix('(').and_then(|tail|tail.split(')').next())
                    .or_else(||tail.strip_prefix(':').map(|tail|tail.split(": ").next().unwrap_or(tail)));
                let Some((row,column))=coordinates.and_then(|pair|pair.split_once(':')) else {continue;};
                let (Ok(row),Ok(column))=(row.parse::<usize>(),column.parse::<usize>()) else {continue;};
                if row==0||column==0 {continue;}
                let Some(line)=source.raw.split_inclusive('\n').nth(row-1) else {continue;};
                let base=source.raw.split_inclusive('\n').take(row-1).map(str::len).sum::<usize>();
                let offset=base+line.chars().take(column-1).map(char::len_utf8).sum::<usize>();
                let end=source.nodes.iter().find(|node|node.kind=="OrPanic"&&node.span.start==offset)
                    .map(|node|node.span.end).unwrap_or((offset+1).min(source.raw.len()));
                return Some(crate::emit::Origin{file:path.into_owned(),span:Span::new(offset,end),kind:"or-panic".into(),exact:false});
            }
        }
        None
    }
    fn evaluation_failure_origin(&self, stderr: &str) -> Option<crate::emit::Origin> {
        for line in stderr.lines() {
            for source in &self.sources {
                let Some(tail) = runtime_path_suffix(line,&source.path).and_then(|tail|tail.strip_prefix('(')) else {
                    continue;
                };
                let Some(pair) = tail
                    .split(')')
                    .next()
                    .and_then(|value| value.split_once(':').or_else(|| value.split_once(',')))
                else {
                    continue;
                };
                let (Ok(row), Ok(column)) = (
                    pair.0.trim().parse::<usize>(),
                    pair.1.trim().parse::<usize>(),
                ) else {
                    continue;
                };
                if row == 0 || column == 0 {
                    continue;
                }
                let base = source
                    .raw
                    .split_inclusive('\n')
                    .take(row - 1)
                    .map(str::len)
                    .sum::<usize>();
                let Some((relative, ch)) = source.raw[base..].lines().next()
                    .and_then(|text| text.char_indices().nth(column - 1)) else {
                    continue;
                };
                let offset = base + relative;
                if !source.path.starts_with(self.options.root.join("runtime")) {
                    // A sequence helper receives the original bound's first
                    // rune. Recover the expression, including compound bounds,
                    // without widening unrelated panics at the same position.
                    let mut span = Span::new(offset, offset + ch.len_utf8());
                    if line.contains("panic: Bounds check failed:") {
                        if let Some(bound) = source.nodes.iter().enumerate()
                            .filter(|(_, node)| matches!(node.kind.as_str(), "Index" | "Slice"))
                            .flat_map(|(i, _)| ["index", "low", "high"].into_iter()
                                .filter_map(move |role| source.role(NodeId(i), role)))
                            .map(|id| source.node(id).span)
                            .filter(|s| s.start == offset)
                            .min_by_key(|s| s.len())
                        {
                            span = bound;
                        }
                    }
                    return Some(crate::emit::Origin {
                        file: source.path.to_string_lossy().into_owned(),
                        span,
                        kind: "evaluation".into(),
                        exact: false,
                    });
                }
            }
            for (path, (_, emitted)) in &self.outputs {
                let Some(tail) = runtime_path_suffix(line,path).and_then(|tail|tail.strip_prefix('(')) else {
                    continue;
                };
                let pair = tail
                    .split(')')
                    .next()?
                    .split_once(':')?;
                let (Ok(row), Ok(column)) = (pair.0.parse::<usize>(), pair.1.parse::<usize>())
                else {
                    continue;
                };
                if row == 0 || column == 0 {
                    continue;
                }
                let base = emitted
                    .text
                    .split_inclusive('\n')
                    .take(row - 1)
                    .map(str::len)
                    .sum::<usize>();
                let offset = emitted
                    .text
                    .get(base..)?
                    .chars()
                    .take(column - 1)
                    .map(char::len_utf8)
                    .sum::<usize>();
                if let Some(origin) = emitted.lookup(base + offset, 1) {
                    if !Path::new(&origin.file).starts_with(self.options.root.join("runtime")) {
                        return Some(origin);
                    }
                }
            }
        }
        None
    }
}
