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
    pub(super) shared: bool,
    workers: bool,
    worker_copy: bool,
    testing: bool,
    endian: bool,
    app: bool,
    info: bool,
    pub(super) numbers: bool,
    pub(super) format: bool,
    pub(super) raylib: bool,
    pub(super) math: bool,
    pub(super) thread: bool,
    pub(super) clock_or_rand: bool,
}

impl Startup {
    pub(super) fn runtime(&mut self, site: Ref) {
        self.sdk.get_or_insert(site);
        self.basic = true;
    }

    pub(super) fn imported(&mut self, r: &Resolver<'_>, at: Ref, import: &str) -> bool {
        if matches!(import, "thor:basic" | "thor:format" | "thor:parallel" | "thor:app" | "thor:big" | "thor:pure" | "thor:sets" | "thor:shared" | "thor:workers" | "thor:worker_copy" | "thor:intrinsics") {
            let s = &r.sources[at.file];
            if s.collection_roots.get("thor").and_then(|p| r.canonical_path(p)) != r.canonical_path(r.runtime_root()) {
                return false;
            }
            self.basic = true;
            self.shared |= import == "thor:shared";
            self.workers |= matches!(import, "thor:workers" | "thor:worker_copy");
            self.worker_copy |= import == "thor:worker_copy";
        } else if import == "vendor:raylib" && r.standard_library(at, import) {
            self.raylib = true;
        } else if !matches!(
            import,
            "base:builtin"
                | "base:intrinsics"
                | "base:runtime"
                | "core:encoding/endian"
                | "core:fmt"
                | "core:testing"
                | "core:os"
                | "core:math"
                | "core:math/bits"
                | "core:math/rand"
                | "core:mem"
                | "core:mem/virtual"
                | "core:strings"
                | "core:slice"
                | "core:strconv"
                | "core:io"
                | "core:time"
                | "core:unicode/utf8"
                | "core:thread"
                | "core:sync"
                | "core:sys/info"
        ) || !r.standard_library(at, import)
        {
            return false;
        }
        self.testing |= import == "core:testing";
        self.format |= import == "thor:format";
        self.info |= import == "core:sys/info";
        self.app |= import == "thor:app";
        self.endian |= import == "core:encoding/endian";
        self.math |= import == "core:math";
        self.thread |= import == "core:thread";
        self.clock_or_rand |= matches!(import, "core:time" | "core:math/rand");
        self.sdk.get_or_insert(at);
        true
    }

    pub(super) fn finish(&self, p: &Project, r: &Resolver<'_>, report: &mut Report, ready: bool) -> bool {
        let Some(site) = self.sdk else { return true };
        // Don't read the SDK for a program that already lacks a complete proof.
        if !ready {
            report.gap(Event::at(r, site, "Standard package source identities are checked once the other entry and execution obligations are resolved."));
            return false;
        }
        if let Err(reason) = self.verify(p, r) {
            if let Some(point) = report.trace.pop() {
                report.gap(Event {
                    message: format!("{} Reachability depends on the unverified startup.", point.message),
                    ..point
                });
            }
            report.trace.clear();
            report.gap(Event::at(r, site, reason));
            return false;
        }
        true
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
                (self.basic
                    && s.collection_roots
                        .get("thor")
                        .is_some_and(|path| r.canonical_path(path) != r.canonical_path(runtime)))
                    || ["base", "core", "vendor"]
                        .iter()
                        .any(|k| s.collection_roots.get(*k).is_some_and(|path| path != &sdk.join(k)))
            })
        {
            return Err(
                "An SDK overlay or collection override can replace a startup hook or output implementation.".into(),
            );
        }
        verify_tree(sdk, expected)?;
        // An ordinary executable may include @(test) declarations. The
        // terminal and logger startup hooks inspect the environment and
        // standard streams. No tests or workers run simply from importing
        // testing. Pin its extra dependencies only when actually imported.
        if self.testing {
            verify_package(sdk, "core/encoding/base64", "9d42bd4a8083b241eb1600cafb157112695e0eeda3d365a538e88a26a045d79a")?;
            verify_package(sdk, "core/encoding/json", "e919f58890a656ab35ec60e060baf4950fc1bbdcbe570616f527ba71358ddfe3")?;
            verify_package(sdk, "core/log", "631b300f3ca1d8b4f102fd8f65ab650cca05e4409a377b04b7a7bf3282201682")?;
            verify_package(sdk, "core/path/filepath", "eaff2cba04b04893b79db5534e665820d5bed83e89f413236c9732b71d82525e")?;
            verify_package(sdk, "core/path/slashpath", "b7f48685bd1de78bf045db4155cf88238c4ae758330ff84d103be6978251b87b")?;
            verify_package(sdk, "core/sync/chan", "2c797b0c7a127b34b468da699a77ddf8459abcc5f06be0c41faceddf4df0f81d")?;
            verify_package(sdk, "core/terminal", "390cd3ee96a18ea1fe8a0877dd329692cfd38eddec8d47b05ba7a6a8f3c52b09")?;
            verify_package(sdk, "core/terminal/ansi", "24d7960d16fb1d50b1f155a857a7a0fbcb7e924c276d9b4a49e4b58504d83ca2")?;
            verify_package(sdk, "core/testing", "df2e4f275ab8dc61de4ac8337a08db4eb2a59d454064352f3c523602b6880302")?;
        }
        if self.endian
            && directory_digest(&sdk.join("core/encoding/endian")).ok().as_deref()
                != Some("af55c2d8f69b14d8eecf54b024e04efcb5e99c735b3a1abd71d1030721b87169")
        {
            return Err("Endian package differs from its reviewed source profile.".into());
        }
        if self.info {
            verify_package(sdk, "core/sys/info", "83f94849a30b8c0760f1ced34bdb73e868ae9fa00e6f2d1a7011dd40345e9f1c")?;
            if cfg!(target_os = "macos") {
                verify_package(sdk, "core/sys/darwin/CoreFoundation", "3201b719da5a6bb79ac2082ab82035cafb8cbf53a9e729cf5fc2de8600abb3f8")?;
                verify_package(sdk, "core/sys/darwin/Foundation", "9c7a8ee7a038b4377650afa37a7aed8b89cc5237e1b7772eb248a50f83c2dd68")?;
            }
        }
        if self.app {
            verify_package(runtime, "app", "4bd0203a59aa881e6811b23ee8049a5894fd66c86b336f4372d9ee006b443806")?;
            verify_package(sdk, "core/path/filepath", "eaff2cba04b04893b79db5534e665820d5bed83e89f413236c9732b71d82525e")?;
        }
        if self.raylib {
            verify_raylib(sdk)?;
        }
        if self.worker_copy {
            verify_package(runtime, "worker_copy", "a2766ac2d50ecc177eb83341765247e50d2f296a8b5968b9aee7aa57eeed6b38")?;
        }
        if self.worker_copy || self.shared {
            verify_package(runtime, "typeinfo", &profiles()["thor"]["typeinfo"])?;
            verify_package(runtime, "graph", "9c826688ad498d1ce90378fed48338d09cdca88e2f5f64f886ddfd0f151f0476")?;
        }
        if self.workers {
            verify_package(runtime, "workers", "5f6acf33f847969b50531e4e18cc3329a38a39c70dc02ddc740721ea594f17c6")?;
        }
        if self.shared {
            verify_package(runtime, "shared", "be542f5bf5bf37a4d0d2ff8316ac7bcae0db2d8548f547f0522d693b661dcee9")?;
        }
        if self.basic {
            verify_tree(runtime, &profiles()["thor"])?;
        }
        Ok(())
    }
}

#[derive(serde::Deserialize)]
struct Archive {
    bytes: u64,
    sha256: String,
}
#[derive(serde::Deserialize)]
struct RaylibProfile {
    sources: Directories,
    archives: BTreeMap<String, Archive>,
}

fn verify_archive(path: &Path, expected: &Archive) -> std::io::Result<bool> {
    use std::io::Read;
    let file = fs::File::open(path)?;
    let info = file.metadata()?;
    if !info.is_file() || info.len() != expected.bytes {
        return Ok(false);
    }
    let mut bytes = Vec::with_capacity(expected.bytes as usize);
    file.take(expected.bytes + 1).read_to_end(&mut bytes)?;
    Ok(bytes.len() as u64 == expected.bytes && crate::digest::sha256(&bytes) == expected.sha256)
}

// Verify only the statically linked archives selected by the reviewed bindings.
fn verify_raylib(sdk: &Path) -> Result<(), String> {
    static DATA: OnceLock<RaylibProfile> = OnceLock::new();
    let profile = DATA.get_or_init(|| {
        serde_json::from_str(include_str!("../data/memory-raylib.json")).expect("valid Raylib profile")
    });
    verify_tree(sdk, &profile.sources)?;
    let files: &[&str] = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => &["macos/libraylib.a", "macos/libraygui-arm64.a"],
        ("macos", "x86_64") => &["macos/libraylib.a", "macos/libraygui.a"],
        ("linux", "aarch64") => &["linux-arm64/libraylib.a"],
        ("linux", "x86_64") => &["linux/libraylib.a"],
        _ => return Err("No reviewed Raylib static library for this host.".into()),
    };
    // December Linux resolves raygui separately through the system.
    // No Gui* call has a Raylib contract.
    for &file in files {
        let path = sdk.join("vendor/raylib").join(file);
        if !verify_archive(&path, &profile.archives[file]).unwrap_or(false) {
            return Err(format!(
                "Raylib archive {file} is missing or differs from the reviewed build."
            ));
        }
    }
    Ok(())
}

fn verify_tree(root: &Path, expected: &Directories) -> Result<(), String> {
    for (name, hash) in expected {
        verify_package(root, name, hash)?;
    }
    Ok(())
}

fn verify_package(root: &Path, name: &str, hash: &str) -> Result<(), String> {
    let path = root.join(name);
    let got = directory_digest(&path).map_err(|e| format!("Cannot verify startup sources in {}: {e}", path.display()))?;
    if got != hash {
        return Err(format!(
            "Startup or output sources in {} differ from the reviewed package. Its hooks and calls require review.",
            path.display()
        ));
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
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    fn temp_dir() -> TempDir {
        let dir = std::env::temp_dir().join(format!(
            "thor-startup-review-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        TempDir(dir)
    }

    #[test]
    fn archive_requires_expected_length_and_bytes() {
        let dir = temp_dir();
        let path = dir.0.join("library.a");
        let expected = Archive {
            bytes: 4,
            sha256: crate::digest::sha256(b"ABCD"),
        };
        for (data, valid) in [(b"ABCD".as_slice(), true), (b"ACBD", false), (b"ABCDE", false)] {
            fs::write(&path, data).unwrap();
            let matched = verify_archive(&path, &expected).unwrap();
            assert_eq!(matched, valid);
        }
    }

    #[test]
    fn source_inventory_binds_bytes_names_and_added_initializers() {
        let temporary = temp_dir();
        let dir = &temporary.0;
        let src = dir.join("fmt.odin");
        fs::write(&src, "package fmt\n").unwrap();
        let original = directory_digest(dir).unwrap();
        fs::write(&src, "package fmt\r\n").unwrap();
        let crlf = directory_digest(dir).unwrap();
        assert_eq!(original, crlf);
        fs::write(&src, "package alt\n").unwrap();
        let changed = directory_digest(dir).unwrap();
        assert_ne!(original, changed);
        fs::write(&src, "package fmt\n").unwrap();
        fs::write(
            dir.join("extra.odin"),
            "package fmt\n@init start :: proc \"contextless\"(){}",
        )
        .unwrap();
        let added = directory_digest(dir).unwrap();
        assert_ne!(original, added);
        fs::remove_file(dir.join("extra.odin")).unwrap();
        fs::rename(&src, dir.join("fmt_linux.odin")).unwrap();
        let renamed = directory_digest(dir).unwrap();
        assert_ne!(original, renamed);
    }
}
