//! Native command policies used by translated Odin invocations.
use crate::{cli, diagnostic::Result};
use std::{
    env,
    path::{Path, PathBuf},
};

pub(crate) fn source_policies(flags: &[String]) -> bool {
    flags.iter().any(|flag| {
        let name = flag
            .trim_start_matches('-')
            .split(':')
            .next()
            .unwrap_or_default();
        cli::native_source_check(name)
            || matches!(
                name,
                "bedrock"
                    | "no-rtti"
                    | "disable-init-fini"
                    | "disable-non-constant-globals"
                    | "disallow-do"
            )
    })
}

/// Scratch artifacts must satisfy the same native filename rules as user outputs.
pub(crate) fn artifact_path(directory:&Path,name:&str,flags:&[String])->PathBuf {
    let target=flags.iter().find_map(|flag|flag.strip_prefix("-target:")).unwrap_or(env::consts::OS);
    let mode=flags.iter().find_map(|flag|flag.strip_prefix("-build-mode:")).unwrap_or("exe");
    let windows=target.starts_with("windows");
    let extension=match mode {
        "dll"|"dynamic" if windows=>".dll",
        "obj"|"object" if windows=>".obj",
        "static" if windows=>".lib",
        "llvm"|"llvm-ir"=>".ll",
        "assembly"|"asm"|"assembler"=>".S",
        _ if windows=>".exe",
        _=>"",
    };
    directory.join(format!("{name}{extension}"))
}

pub(crate) fn default_output(entry: &Path, file: bool, flags: &[String]) -> Result<PathBuf> {
    let cwd = env::current_dir()?;
    let name = if file {
        entry.file_stem()
    } else {
        entry.file_name()
    }
    .unwrap_or_default()
    .to_string_lossy();
    let target = flags
        .iter()
        .find_map(|flag| flag.strip_prefix("-target:"))
        .unwrap_or(env::consts::OS);
    let mode = flags
        .iter()
        .find_map(|flag| flag.strip_prefix("-build-mode:"))
        .unwrap_or("exe");
    let windows = target.starts_with("windows");
    let darwin = target.starts_with("darwin") || target == "macos";
    let extension = if target.contains("wasm") {
        "wasm"
    } else {
        match mode {
            "dll" | "dynamic" => {
                if windows {
                    "dll"
                } else if darwin {
                    "dylib"
                } else {
                    "so"
                }
            }
            "static" => {
                if windows {
                    "lib"
                } else {
                    "a"
                }
            }
            "obj" => {
                if windows {
                    "obj"
                } else {
                    "o"
                }
            }
            "assembly" => "S",
            _ if windows => "exe",
            _ if flags.iter().any(|flag| flag == "-subtarget:android") => "so",
            // Odin tests the bare output in the working directory. A directory
            // beside the input file only matters when it occupies that path.
            _ if cwd.join(name.as_ref()).is_dir() => "bin",
            _ => "",
        }
    };
    Ok(cwd.join(if extension.is_empty() {
        name.to_string()
    } else {
        format!("{name}.{extension}")
    }))
}
