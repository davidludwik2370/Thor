//! Source-bound startup and synchronous output contracts. An import contract
//! describes initialization/finalization only. Calls still need a separate proof.
use super::*;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path, sync::OnceLock};

type Directories = BTreeMap<String, String>;
fn profiles() -> &'static BTreeMap<String, Directories> {
    static DATA: OnceLock<BTreeMap<String, Directories>> = OnceLock::new();
    DATA.get_or_init(|| {
        serde_json::from_str(include_str!("../data/memory-startup.json")).expect("valid memory startup source profiles")
    })
}

pub(super) fn output(r: &Resolver<'_>, callee: Ref) -> Option<bool> {
    let s = &r.sources[callee.file];
    // Resolve direct names only. A proc variable or a converted callback must
    // never inherit a contract from the spelling of its last path component.
    let name = s
        .role(callee.node, "field")
        .map(|id| s.text(id))
        .unwrap_or_else(|| s.text(callee.node));
    match name {
        "print" if crate::evaluation::library_member(r, callee, "thor:basic").as_deref() == Some("print") => {
            Some(false)
        }
        "print" | "println" | "eprint" | "eprintln"
            if r.library_member(callee, "core:fmt").as_deref() == Some(name) =>
        {
            Some(true)
        }
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct Startup {
    sdk: Option<Ref>,
    basic: bool,
}

impl Startup {
    pub(super) fn imported(&mut self, r: &Resolver<'_>, at: Ref, import: &str) -> bool {
        if import == "thor:basic" {
            let s = &r.sources[at.file];
            if s.collection_roots.get("thor").and_then(|p| r.canonical_path(p)) != r.canonical_path(r.runtime_root()) {
                return false;
            }
            self.basic = true;
        } else if !matches!(
            import,
            "base:builtin"
                | "base:intrinsics"
                | "base:runtime"
                | "core:fmt"
                | "core:os"
                | "core:math"
                | "core:math/bits"
                | "core:math/rand"
                | "core:mem"
                | "core:strings"
                | "core:slice"
                | "core:strconv"
                | "core:io"
                | "core:time"
                | "core:unicode/utf8"
                | "core:thread"
                | "core:sync"
        ) || !r.standard_library(at, import)
        {
            return false;
        }
        self.sdk.get_or_insert(at);
        true
    }

    pub(super) fn finish(&self, p: &Project, r: &Resolver<'_>, report: &mut Report) {
        let Some(site) = self.sdk else { return };
        // Don't read the SDK for a program that already lacks a complete proof.
        if report.verdict == "undetermined" {
            report.gap(Event::at(r, site, "Standard package source identities are checked once the other entry and execution obligations are resolved."));
            return;
        }
        if let Err(reason) = self.verify(p, r) {
            report.verdict = "undetermined";
            if let Some(point) = report.trace.pop() {
                report.gap(Event {
                    pos: point.pos,
                    message: format!("{} Reachability depends on the unverified startup.", point.message),
                });
            }
            report.trace.clear();
            report.gap(Event::at(r, site, reason));
        }
    }

    fn verify(&self, p: &Project, r: &Resolver<'_>) -> Result<(), String> {
        let _phase = crate::profile::span("vet.memory_startup");
        if !cfg!(all(
            any(target_os = "macos", target_os = "linux"),
            any(target_arch = "aarch64", target_arch = "x86_64")
        )) || p.frontend.target.is_some()
            || p.options
                .flags
                .iter()
                .any(|f| f.starts_with("-define:") || f == "-disable-assert")
        {
            return Err(
                "Standard package initialization has no reviewed profile for this target or configuration.".into(),
            );
        }
        let version = p
            .frontend
            .toolchain_probe
            .as_ref()
            .map(|probe| String::from_utf8_lossy(&probe.version));
        let expected = version
            .as_deref()
            .and_then(|v| v.trim().rsplit(':').next())
            .and_then(|revision| {
                profiles()
                    .iter()
                    .find(|(key, _)| key.as_str() != "thor" && revision.starts_with(key.as_str()))
            })
            .map(|(_, dirs)| dirs)
            .ok_or("The selected Odin version has no reviewed standard package initialization profile.")?;
        let sdk = Path::new(&p.frontend.odin_root);
        let runtime = r.runtime_root();
        if p.options
            .overlays
            .keys()
            .any(|path| path.starts_with(sdk) || path.starts_with(runtime))
            || r.sources.iter().any(|s| {
                ["base", "core", "vendor"]
                    .iter()
                    .any(|k| s.collection_roots.get(*k).is_some_and(|path| path != &sdk.join(k)))
            })
        {
            return Err(
                "An SDK overlay or collection override can replace a startup hook or output implementation.".into(),
            );
        }
        verify_tree(sdk, expected)?;
        if self.basic {
            verify_tree(runtime, &profiles()["thor"])?;
        }
        Ok(())
    }
}

fn verify_tree(root: &Path, expected: &Directories) -> Result<(), String> {
    for (name, hash) in expected {
        let path = root.join(name);
        let got =
            directory_digest(&path).map_err(|e| format!("Cannot verify startup sources in {}: {e}", path.display()))?;
        if &got != hash {
            return Err(format!(
                "Startup or output sources in {} differ from the reviewed package. Its hooks and calls require review.",
                path.display()
            ));
        }
    }
    Ok(())
}

// Include the inventory as well as the bytes: an added source file can
// register an initializer without changing any previously reviewed file.
fn directory_digest(path: &Path) -> std::io::Result<String> {
    let mut files = Vec::new();
    for e in fs::read_dir(path)? {
        let p = e?.path();
        if matches!(
            p.extension()
                .and_then(|s| s.to_str())
                .map(str::to_ascii_lowercase)
                .as_deref(),
            Some("odin" | "thor" | "s" | "asm")
        ) && p.is_file()
        {
            files.push(p);
        }
    }
    files.sort();
    let mut h = Sha256::new();
    for file in files {
        h.update(
            file.file_name()
                .and_then(|s| s.to_str())
                .ok_or(std::io::ErrorKind::InvalidData)?
                .as_bytes(),
        );
        h.update([0]);
        let bytes = fs::read(file)?;
        let digest = if bytes.contains(&b'\r') {
            let mut normalized = Vec::with_capacity(bytes.len());
            normalized.extend(
                bytes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, b)| (*b != b'\r' || bytes.get(i + 1) != Some(&b'\n')).then_some(*b)),
            );
            Sha256::digest(&normalized)
        } else {
            Sha256::digest(bytes)
        };
        h.update(digest);
    }
    Ok(h.finalize().iter().map(|byte| format!("{byte:02x}")).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn source_inventory_binds_bytes_names_and_added_initializers() {
        let dir = std::env::temp_dir().join(format!(
            "thor-startup-review-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        struct Cleanup(std::path::PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(dir.clone());
        let src = dir.join("fmt.odin");
        fs::write(&src, "package fmt\n").unwrap();
        let original = directory_digest(&dir).unwrap();
        fs::write(&src, "package fmt\r\n").unwrap();
        let crlf = directory_digest(&dir).unwrap();
        assert_eq!(original, crlf);
        fs::write(&src, "package alt\n").unwrap();
        let changed = directory_digest(&dir).unwrap();
        assert_ne!(original, changed);
        fs::write(&src, "package fmt\n").unwrap();
        fs::write(
            dir.join("extra.odin"),
            "package fmt\n@init start :: proc \"contextless\"(){}",
        )
        .unwrap();
        let added = directory_digest(&dir).unwrap();
        assert_ne!(original, added);
        fs::remove_file(dir.join("extra.odin")).unwrap();
        fs::rename(&src, dir.join("fmt_linux.odin")).unwrap();
        let renamed = directory_digest(&dir).unwrap();
        assert_ne!(original, renamed);
    }
}
