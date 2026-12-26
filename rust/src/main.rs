mod help;

use serde_json::json;
use std::{env, path::PathBuf};
use thor_compiler::{
    cli::{self, driver::{self, Route}},
    diagnostic::{Error, Result},
    project::{absolute, Options, Project},
    VERSION,
};

#[cfg(unix)]
extern "C" fn terminate(_: libc::c_int) {
    if !thor_compiler::project::cancel_active_evaluation() {
        // Outside an isolated evaluation, preserve immediate termination.
        // SAFETY: _exit is async-signal-safe and never returns.
        unsafe { libc::_exit(128 + libc::SIGTERM) }
    }
}

fn main() {
    std::process::exit(entry());
}
fn entry() -> i32 {
    let _profile = thor_compiler::profile::Session::from_env();
    let _command = thor_compiler::profile::span("command");
    #[cfg(unix)]
    // SAFETY: terminate has the C signal-handler ABI and only touches a
    // lock-free atomic or calls _exit.
    unsafe {
        libc::signal(libc::SIGTERM, terminate as *const () as libc::sighandler_t);
    }
    let args: Vec<String> = env::args().skip(1).collect();
    let json_output = cli::heads(&args).any(|(i, arg)| {
        matches!(arg, "-json-errors" | "--diagnostic-format=json")
            || arg == "--diagnostic-format"
                && args.get(i + 1).is_some_and(|value| value == "json")
    });
    // Retain only actual overlay paths for rendering diagnostics. A path
    // passed as another option's value or a program argument is opaque.
    let overlays: Vec<_> = cli::heads(&args).filter_map(|(i, arg)| {
        if arg == "--overlay" {
            args.get(i + 1).filter(|v| v.as_str() != "--").cloned()
        } else {
            arg.strip_prefix("--overlay=").map(str::to_string)
        }
    }).collect();
    let terse = cli::heads(&args).any(|(_, arg)| arg == "-terse-errors");
    let unix_positions = cli::heads(&args).any(|(_, arg)| arg == "-error-pos-style:unix");
    let result = run(args);
    #[cfg(unix)]
    if thor_compiler::project::evaluation_cancelled() {
        return 128 + libc::SIGTERM;
    }
    match result {
        Ok(status) => status,
        Err(error) => {
            if error.exit_status == 2 {
                eprintln!("{}\nthor: error: {}\nRun thor help for help.", help::USAGE, error.message);
                return 2;
            }
            let exit_status = if error.unsupported {
                3
            } else {
                error.exit_status
            };
            let errors = if error.diagnostics.is_empty() {
                vec![json!({"type":"error","stage":"thor-rust","pos":null,"msgs":[error.message]})]
            } else {
                error.diagnostics
            };
            if json_output {
                eprintln!(
                    "{}",
                    json!({"error_count":errors.iter().filter(|error|error["type"]=="error").count(),"errors":errors})
                );
            } else {
                for error in errors {
                    let raw = overlays.iter().rev().find_map(|path|
                        thor_compiler::diagnostic::overlay_source(&error, std::path::Path::new(path)));
                    eprintln!("{}", thor_compiler::diagnostic::text(&error, raw.as_deref(), terse, unix_positions));
                }
            }
            i32::from(exit_status)
        }
    }
}
fn parse_run_timeout(value: &str) -> Result<std::time::Duration> {
    let seconds = value
        .parse::<f64>()
        .ok()
        .filter(|seconds| seconds.is_finite() && *seconds >= 0.0)
        .ok_or_else(|| Error::usage("--run-timeout requires a finite, nonnegative number of seconds; 0 means unlimited"))?;
    if seconds == 0.0 {
        return Ok(std::time::Duration::ZERO);
    }
    let duration = std::time::Duration::try_from_secs_f64(seconds)
        .map_err(|_| Error::usage("--run-timeout is too large to represent as a duration"))?;
    // A positive sub-nanosecond limit must stay finite after conversion.
    Ok(duration.max(std::time::Duration::from_nanos(1)))
}

fn run(mut args: Vec<String>) -> Result<i32> {
    let setup = thor_compiler::profile::span("command.setup");
    if cli::heads(&args).any(|(_, arg)| arg == "--version") {
        println!("Thor {VERSION}");
        return Ok(0);
    }
    if args.first().is_some_and(|arg| arg == "--capabilities") {
        println!(
            "{}",
            json!({
                "engine": "rust",
                "status": "maintained",
                "complete": false,
                "python_fallback": false,
                "reference_status": "archived",
                "reference_tag": "python-reference-2026-11-21",
                "parallel_lowering": false,
                "parallel_work": {
                    "source_parsing": true,
                    "source_map_serialization": true,
                    "semantic_lowering": false,
                    "default_worker_limit": 4,
                    "maximum_workers": 32,
                    "worker_environment": "THOR_JOBS"
                },
                "supported": [
                    "shared Odin parser and arena AST",
                    "lexical symbols, native type facts, overloads and generic bindings",
                    "structured source maps, original diagnostics and live debugger metadata",
                    "native Odin passthrough and selective/wildcard imports",
                    "contextual bracket arrays, membership and type-list constraints",
                    "constant array concatenation and string repetition",
                    "numeric power, sequence bounds and typed loop bindings",
                    "multiple-result switches, compile switches and nonreturning arms",
                    "Set operations and temporary ownership",
                    "automatic using feature and generic inline defaults",
                    "f-string formatting, dynamic widths and expression-scoped ownership",
                    "optional results and multiple-value or_panic",
                    "runtime and compile-time collection comprehensions and expanded extrema",
                    "slice privileges, contextual mutation summaries and TLS metadata",
                    "Integer/Rational constants, runtime ownership and compile-time results",
                    "pure functions, checked ordinary callees and owned results",
                    "native project creation and verified vet corrections",
                    "application publishing, icons and native dependency relocation",
                    "macOS allocation tracking, ASan locations and source overlays"
                ],
                "evaluation": {
                    "isolated_native_helpers": true,
                    "generic_frames": true,
                    "scalar_and_aggregate_results": true,
                    "contents_cache": true,
                    "prepared_scalar_cache": true,
                    "verified_scalar_sites": true,
                    "compile_time_comprehensions": true,
                    "big_number_results": true
                },
                "pending": [
                    "native-host verification on Windows",
                    "guarded specialization and ownership paths outside the acceptance corpus"
                ],
                "optimization_opportunities": [
                    "further permission-analysis and type-discovery optimization",
                    "parallel semantic lowering where dependencies permit"
                ]
            })
        );
        return Ok(0);
    }
    if args.is_empty() {
        print!("{}", help::overview());
        return Ok(0);
    }
    if let Some(status) = help::dispatch(&args)? { return Ok(status); }
    if args[0] == "verify-translation" {
        // Optional developer tooling. A source checkout supplies the driver
        // and models. A staged development build can carry them alongside it.
        let root = thor_compiler::cli::root()?;
        let exe = env::current_exe()?;
        let tool_error = |msg: String| {
            let mut error = Error::new(msg);
            error.exit_status = 3;
            error
        };
        let script = "tools/verify_translation.py";
        let driver = [root.join(script), exe.with_file_name("thor-verification").join(script)]
            .into_iter().find(|p| p.is_file())
            .ok_or_else(|| tool_error("Translation proofs require the Thor source checkout, Python 3 and Lean. Run ./thor verify-translation there.".into()))?;
        let python = if cfg!(windows) { "python" } else { "python3" };
        let status = std::process::Command::new(python)
            .arg("-E").arg("-s").arg(driver)
            .arg("--project").arg("--compiler").arg(&exe)
            .args(&args[1..])
            .env("THOR_ROOT", root)
            .status()
            .map_err(|err| tool_error(format!("Cannot start translation verification with {python}: {err}")))?;
        return Ok(status.code().unwrap_or(3));
    }
    if let Some(status) = thor_compiler::cli::early(&args)? { return Ok(status); }
    if args.first().is_some_and(|arg| arg == "migrate") {
        return thor_compiler::migrate::main(&args[1..], &thor_compiler::cli::root()?);
    }
    if args.first().is_some_and(|arg| arg == "new") {
        return thor_compiler::project_template::main(&args[1..], &thor_compiler::cli::root()?);
    }
    let command = args.remove(0);
    let Some(route) = driver::route(&command) else {
        return Err(Error::usage(format!("unknown command '{command}'")));
    };
    let source = cli::heads(&args).find_map(|(i, word)| (!word.starts_with('-')).then_some(i));
    let entry = source.map_or_else(|| PathBuf::from("."), |index| PathBuf::from(args.remove(index)));
    let mut options = Options {
        odin_compatible: false,
        native_policy_probe: false,
        native_policy_only: false,
        command,
        entry,
        output: None,
        cache: None,
        odin: thor_compiler::cli::odin_option(&[]),
        flags: vec![],
        args: vec![],
        no_cache: false,
        json: false,
        root: thor_compiler::cli::root()?,
        maps: false,
        tracking: "auto".into(),
        no_sanitize: false,
        overlays: Default::default(),
        editor_info: false,
        run_timeout: std::time::Duration::ZERO,
        comptime: Default::default(),
        fn_safety: Default::default(),
        clear_cache: false,
        cache_report: false,
        raw_diagnostics: false,
        vet: None,
        vet_apply: false,
        vet_ask: false,
        unverified: Default::default(),
    };
    let mut publishing = thor_compiler::publishing::Options::default();
    let mut packaging_options = false;
    let mut certificate = false;
    let mut record_inputs = false;
    let mut unverified_requested = false;
    if let Some(end) = args.iter().position(|arg| arg == "--") {
        options.args = args.split_off(end + 1);
        args.pop();
    }
    // Expand only heads. A literal operand such as "--app-name=demo"
    // or an equals-form value of "--" must be consumed exactly once.
    let mut expanded = Vec::with_capacity(args.len());
    let mut words = args.into_iter();
    while let Some(word) = words.next() {
        if let Some((flag, value)) = word.split_once('=').filter(|(f,_)| driver::takes_value(f)) {
            expanded.extend([flag.to_owned(), value.to_owned()]);
        } else if driver::takes_value(&word) {
            expanded.push(word);
            expanded.extend(words.next());
        } else {
            expanded.push(word);
        }
    }
    let mut args = expanded.into_iter();
    while let Some(argument) = args.next() {
        match argument.as_str() {
            "--app-name" | "--app-id" | "--app-version" | "--app-icon" | "--app-type"
            | "--app-resource" | "--app-library" | "--publish-dir" => {
                let value = args
                    .next()
                    .ok_or_else(|| Error::usage(format!("{argument} requires a value")))?;
                packaging_options = true;
                match argument.as_str() {
                    "--app-name" => publishing.name = Some(value),
                    "--app-id" => publishing.identifier = Some(value),
                    "--app-version" => publishing.version = Some(value),
                    "--app-icon" => publishing.icon = Some(value),
                    "--app-type" => {
                        if !matches!(value.as_str(), "gui" | "console") {
                            return Err(Error::usage("--app-type: choose gui or console"));
                        }
                        publishing.app_type = Some(value);
                    }
                    "--app-resource" => publishing.resources.push(value),
                    "--app-library" => publishing.libraries.push(value),
                    "--publish-dir" => publishing.directory = Some(PathBuf::from(value)),
                    _ => unreachable!(),
                }
            }
            "--output-dir" => {
                options.output =
                    Some(PathBuf::from(args.next().ok_or_else(|| {
                        Error::usage("--output-dir requires a path")
                    })?))
            }
            "--cache-dir" => {
                options.cache =
                    Some(PathBuf::from(args.next().ok_or_else(|| {
                        Error::usage("--cache-dir requires a path")
                    })?))
            }
            "--odin" => {
                options.odin = args
                    .next()
                    .ok_or_else(|| Error::usage("--odin requires a path"))?
            }
            "--no-cache" => options.no_cache = true,
            "--odin-compatible" => options.odin_compatible = true,
            "--diagnostic-format" => {
                let format = args
                    .next()
                    .ok_or_else(|| Error::usage("--diagnostic-format requires text or json"))?;
                if format != "text" && format != "json" {
                    return Err(Error::usage("invalid diagnostic format"));
                }
                options.json = format == "json";
            }
            "--diagnostic-format=json" | "-json-errors" => options.json = true,
            "--comptime" => {
                let value=args.next().ok_or_else(||Error::usage("--comptime requires required, normal, aggressive, or override"))?;
                options.comptime=thor_compiler::comptime::Mode::parse(&value)?;
            }
            "--fn-safety" => {
                let value=args.next().ok_or_else(||Error::usage("--fn-safety requires off, prototype, or strict"))?;
                options.fn_safety=thor_compiler::fnsafety::Mode::parse(&value)?;
            }
            "--run-timeout" => {
                let value = args.next().ok_or_else(|| Error::usage("--run-timeout requires seconds"))?;
                options.run_timeout = parse_run_timeout(&value)?;
            }
            "--clear-cache" => options.clear_cache = true,
            "--cache-report" => options.cache_report = true,
            "--raw-diagnostics" => options.raw_diagnostics = true,
            "--vet" => options.vet = Some(thor_compiler::vet::CHECKS.iter().map(|check| (*check).into()).collect()),
            "--unverified" => {
                unverified_requested = true;
                options.unverified = thor_compiler::unverified::Mode::Show;
            }
            "--apply" => options.vet_apply = true,
            "--ask" => options.vet_ask = true,
            "--source-maps" => options.maps = true,
            "--certificate" => certificate = true,
            "--record-inputs" => record_inputs = true,
            "--editor-info" => options.editor_info = true,
            "--native-policy-only" => options.native_policy_only = true,
            "--track-allocations" => {
                options.tracking = args
                    .next()
                    .ok_or_else(|| Error::usage("--track-allocations requires a mode"))?
            }
            "--no-sanitize" => options.no_sanitize = true,
            "--overlay" => {
                let path = args
                    .next()
                    .ok_or_else(|| Error::usage("--overlay requires a file"))?;
                let packet: serde_json::Value = serde_json::from_slice(&std::fs::read(&path)?)?;
                let entries = packet["Replace"]
                    .as_object()
                    .ok_or_else(|| Error::new("overlay requires a Replace object"))?;
                for (original, replacement) in entries {
                    let replacement = replacement
                        .as_str()
                        .ok_or_else(|| Error::new("overlay replacement must be a path"))?;
                    let original = absolute(std::path::Path::new(original))?;
                    options
                        .overlays
                        .insert(original, std::fs::read_to_string(replacement)?);
                }
            }
            _ if argument.starts_with("--vet=") => {
                options.vet = Some(argument[6..].split(',').map(str::to_string).collect())
            }
            _ if argument.starts_with("--unverified=") => {
                unverified_requested = true;
                options.unverified = thor_compiler::unverified::Mode::parse(&argument[13..])?;
            }
            _ if argument.starts_with("--run-timeout=") => {
                options.run_timeout = parse_run_timeout(&argument[14..])?;
            }
            _ if argument.starts_with("--track-allocations=") => {
                options.tracking = argument[20..].into()
            }
            _ => options.flags.push(argument),
        }
    }
    if !matches!(
        options.tracking.as_str(),
        "auto" | "off" | "basic" | "trace"
    ) {
        return Err(Error::usage(
            "--track-allocations: choose auto,off,basic,trace",
        ));
    }
    if options.flags.iter().any(|flag| !flag.starts_with('-')) {
        return Err(Error::usage(
            "unexpected argument; runtime arguments must follow --",
        ));
    }
    if !options.args.is_empty() && !matches!(options.command.as_str(), "run" | "test") {
        return Err(Error::usage(
            "arguments after -- are only supported by run and test",
        ));
    }
    if options.vet_apply && options.vet_ask {
        return Err(Error::usage("--apply and --ask are mutually exclusive"));
    }
    if (options.vet_apply || options.vet_ask) && options.command != "vet" {
        return Err(Error::usage(
            "--apply and --ask are only supported by thor vet",
        ));
    }
    if (options.vet_apply || options.vet_ask) && !options.overlays.is_empty() {
        return Err(Error::usage(
            "vet corrections require saved files without --overlay",
        ));
    }
    if let Some(checks) = &options.vet {
        if checks.is_empty()
            || checks
                .iter()
                .any(|check| !thor_compiler::vet::CHECKS.contains(&check.as_str()))
        {
            return Err(Error::usage(
                format!("Thor vet checks must be selected from {}", thor_compiler::vet::CHECKS.join(",")),
            ));
        }
        if options.command == "transpile" {
            return Err(Error::usage(
                "--vet requires native checking. Run thor vet.",
            ));
        }
    }
    if options.raw_diagnostics && (options.command == "vet" || options.vet.is_some()) {
        return Err(Error::usage(
            "Thor vet requires mapped diagnostics without --raw-diagnostics",
        ));
    }
    if unverified_requested && (!matches!(options.command.as_str(), "check"|"build"|"run"|"test"|"vet"|"publish")
        || options.command != "vet" && options.vet.is_none()) {
        return Err(Error::usage("--unverified requires Thor vet checks: use thor vet, or add --vet to check/build/run/test/publish. Native -vet alone does not enable Thor analysis."));
    }
    if packaging_options && options.command != "publish" {
        return Err(Error::usage(
            "application packaging options are only supported by thor publish",
        ));
    }
    if options.native_policy_only && !matches!(options.command.as_str(),"check"|"build") {
        return Err(Error::usage("The internal native policy request requires check or build."));
    }
    thor_compiler::cli::normalize(&mut options)?;
    if record_inputs && route != Route::Ast {
        return Err(Error::usage("--record-inputs requires thor ast"));
    }
    if certificate && (route != Route::Transpile || !options.overlays.is_empty()
        || options.odin_compatible || !options.flags.is_empty() || options.tracking != "auto"
        || options.editor_info || options.no_sanitize || !options.args.is_empty()) {
        return Err(Error::usage("--certificate requires thor transpile on saved sources with default host flags"));
    }
    if let Some(status) = thor_compiler::cli::query(&options)? { return Ok(status); }
    thor_compiler::cli::resolve_entry(&mut options)?;
    drop(setup);
    if route == Route::Publish {
        return thor_compiler::publishing::run(options, publishing);
    }
    let preparing = std::time::Instant::now();
    let loaded = match Project::start(options)? {
        thor_compiler::project::Prepared::Built(status) => return Ok(status),
        thor_compiler::project::Prepared::General(project) => project,
    };
    let mut project = thor_compiler::profile::Owned::with_cleanup("project.teardown", loaded, Project::release);
    project.emit_certificate = certificate;
    project.timings.insert("preparation", preparing.elapsed().as_secs_f64());
    if route == Route::Ast {
        if record_inputs {
            // Include the SDK declarations that contribute to generic record
            // operations, without lowering, evaluating or executing the input.
            project.inspect_record_inputs()?;
            println!("{}", record_declarations(&project));
            return Ok(0);
        }
        let sources: Vec<_> = project
            .sources
            .iter()
            .map(|source| json!({"path":source.path,"frontend":source.frontend_info()}))
            .collect();
        println!("{}", json!({"version":1,"sources":sources}));
        return Ok(0);
    }
    let lowering = std::time::Instant::now();
    let target = match project.lower() {
        Ok(target) => target,
        Err(error) if project.options.editor_info && project.options.json => {
            let unsupported = error.unsupported;
            let errors = if error.diagnostics.is_empty() {
                vec![json!({"type":"error","stage":"thor-rust","pos":null,"msgs":[error.message]})]
            } else {
                error.diagnostics
            };
            eprintln!(
                "{}",
                json!({"error_count":errors.iter().filter(|error|error["type"]=="error").count(),"errors":errors,"slice_access":project.editor_info})
            );
            return Ok(if unsupported { 3 } else { 1 });
        }
        Err(error) => return Err(error),
    };
    project.timings.insert("lowering", lowering.elapsed().as_secs_f64());
    if route == Route::Transpile {
        println!("{}", target.display());
        Ok(0)
    } else {
        project.compile(&target)
    }
}

/// Raw record declarations for the detached checker. Supply source facts,
/// never the emitter's computed field set or generated code.
fn record_declarations(project: &Project) -> serde_json::Value {
    use thor_compiler::ast::NodeId;

    let mut units = Vec::new();
    for source in &project.sources {
        let mut records = Vec::new();
        for (i, node) in source.nodes.iter().enumerate() {
            if node.kind != "StructType" {
                continue;
            }
            let Some(fields) = source.role(NodeId(i), "fields") else {
                continue;
            };
            let mut members = Vec::new();
            for &child in source.node(fields).children.iter() {
                let field = source.node(child);
                if field.kind != "Field" {
                    continue;
                }
                for &name in source.group(child, "names") {
                    members.push(json!([
                        source.text(name),
                        field.data["using_field"] == true,
                        field.data["subtype_field"] == true,
                        field.data["field_tag"].as_str().unwrap_or("")
                    ]));
                }
            }
            records.push(json!({
                "union": node.op == "raw_union",
                "flags": node.data["struct_flags"].as_str().unwrap_or(""),
                "members": members,
            }));
        }
        units.push(json!({"path": source.path, "records": records}));
    }
    json!({"version": 1, "sources": units})
}
