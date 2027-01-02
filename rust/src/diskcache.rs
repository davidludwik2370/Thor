//! Bounded, disposable disk storage. Cache failures and eviction are misses,
//! never compiler errors. Independent buckets bound both space and maintenance
//! work; no whole-cache walk, index database or background process is needed.
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

pub const BUDGET: u64 = 512 * 1024 * 1024;
const BUCKETS: u64 = 16;
const ENTRIES: usize = 256;
const DIRECTORY: &str = "store-v3";
const LEGACY: &str = "store-v2";
#[cfg(test)]
static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static WRITERS: OnceLock<[Mutex<()>; 16]> = OnceLock::new();

pub fn default_root() -> Option<PathBuf> {
    if let Some(path) = env::var_os("THOR_CACHE_DIR").filter(|v| !v.is_empty()) {
        return Some(path.into());
    }
    if cfg!(windows) {
        return env::var_os("LOCALAPPDATA").map(|p| PathBuf::from(p).join("Thor/cache"));
    }
    if cfg!(target_os = "macos") {
        return env::var_os("HOME").map(|p| PathBuf::from(p).join("Library/Caches/Thor"));
    }
    if let Some(path) = env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
    {
        return Some(path.join("thor"));
    }
    env::var_os("HOME").map(|p| PathBuf::from(p).join(".cache/thor"))
}

fn valid_namespace(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 96
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}
fn digest(name: &str) -> bool {
    name.len() == 64
        && name
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn managed(name: &str) -> bool {
    name.strip_suffix(".bin")
        .and_then(|s| s.rsplit_once('-'))
        .is_some_and(|(namespace, key)| valid_namespace(namespace) && digest(key))
}
fn directory(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_dir())
}
fn file(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file())
}
fn location(root: &Path, namespace: &str, key: &str) -> Option<PathBuf> {
    if !valid_namespace(namespace) || !digest(key) {
        return None;
    }
    let hash = crate::digest::sha256(format!("{namespace}:{key}").as_bytes());
    Some(
        root.join(DIRECTORY)
            .join(&hash[..1])
            .join(format!("{namespace}-{key}.bin")),
    )
}
fn safe_bucket(root: &Path, store: &str, bucket: &Path) -> bool {
    directory(root) && directory(&root.join(store)) && directory(bucket)
}

pub fn read(root: &Path, namespace: &str, key: &str) -> Option<Vec<u8>> {
    let current = location(root, namespace, key)?;
    let relative = current.strip_prefix(root.join(DIRECTORY)).ok()?;
    for store in [DIRECTORY, LEGACY] {
        let path = root.join(store).join(relative);
        if safe_bucket(root, store, path.parent()?) && file(&path) {
            if let Some(bytes) = read_file(&path) {
                return Some(bytes);
            }
        }
    }
    None
}

fn read_file(path: &Path) -> Option<Vec<u8>> {
    let mut source = fs::File::open(path).ok()?;
    let metadata = source.metadata().ok()?;
    if metadata.len() > BUDGET / BUCKETS {
        return None;
    }
    let mut bytes = Vec::with_capacity(metadata.len() as usize);
    (&mut source)
        .take(BUDGET / BUCKETS + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    if bytes.len() as u64 > BUDGET / BUCKETS {
        return None;
    }
    // Approximate LRU, without a metadata write for every hot SDK lookup.
    if metadata
        .modified()
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age >= Duration::from_secs(3600))
    {
        let times = fs::FileTimes::new().set_modified(SystemTime::now());
        if source.set_times(times).is_err() {
            // Windows read handles need FILE_WRITE_ATTRIBUTES to refresh mtime.
            // Reopen only an old entry; read-only caches still remain readable.
            if let Ok(writable) = fs::OpenOptions::new().write(true).open(path) {
                let _ = writable.set_times(fs::FileTimes::new().set_modified(SystemTime::now()));
            }
        }
    }
    Some(bytes)
}

// Hold a kernel-owned handle through eviction and publication. Process death
// releases it even when no Rust destructor runs. Never unlink a live lock.
#[cfg(unix)]
pub(crate) struct BucketLock(fs::File);

#[cfg(unix)]
impl Drop for BucketLock {
    fn drop(&mut self) {
        // A concurrently started child can briefly hold a duplicate of our
        // open file description between fork and exec. Release ownership when
        // publication finishes, even if that duplicate has not closed yet.
        let _ = rustix::fs::flock(&self.0, rustix::fs::FlockOperation::Unlock);
    }
}

#[cfg(unix)]
pub(crate) fn lock_bucket(bucket: &Path) -> std::io::Result<BucketLock> {
    use rustix::fs::{flock, FlockOperation};
    use std::os::unix::fs::OpenOptionsExt;
    let handle = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(bucket)?;
    flock(&handle, FlockOperation::NonBlockingLockExclusive)?;
    Ok(BucketLock(handle))
}

#[cfg(windows)]
fn lock_bucket(bucket: &Path) -> std::io::Result<fs::File> {
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    // The share denial applies only to this marker, not to readers of records.
    let handle = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .share_mode(0)
        .custom_flags(0x00200000) // FILE_FLAG_OPEN_REPARSE_POINT
        .open(bucket.join(".writer-lock"))?;
    let metadata = handle.metadata()?;
    if !metadata.is_file() || metadata.file_attributes() & 0x400 != 0 {
        // FILE_ATTRIBUTE_REPARSE_POINT
        return Err(std::io::Error::other("invalid cache lock file"));
    }
    Ok(handle)
}

fn charge(bytes: u64) -> u64 {
    bytes.max(1).div_ceil(4096) * 4096
}

fn helper_record(path: &Path) -> bool {
    matches!(
        path.file_name()
            .and_then(|n| n.to_str())
            .and_then(|n| n.rsplit_once('-'))
            .map(|(namespace, _)| namespace),
        Some("eval-v1" | "prepared-v1" | "request-v1" | "scalar-v1")
    )
}

pub fn write(root: &Path, namespace: &str, key: &str, bytes: &[u8], sync: bool) -> bool {
    write_budget(root, namespace, key, bytes, sync, BUDGET / BUCKETS, ENTRIES)
}
fn write_budget(
    root: &Path,
    namespace: &str,
    key: &str,
    bytes: &[u8],
    sync: bool,
    budget: u64,
    entries: usize,
) -> bool {
    let Some(path) = location(root, namespace, key) else {
        return false;
    };
    if charge(bytes.len() as u64) > budget || entries == 0 {
        return false;
    }
    if fs::create_dir_all(root).is_err() || !directory(root) {
        return false;
    }
    let store = root.join(DIRECTORY);
    if fs::create_dir_all(&store).is_err() || !directory(&store) {
        return false;
    }
    let parent = path.parent().unwrap();
    if fs::create_dir_all(parent).is_err() || !safe_bucket(root, DIRECTORY, parent) {
        return false;
    }
    // Workers within one compiler coordinate rather than discarding useful
    // cold SDK writes. Independent compiler processes still never wait.
    let bucket = parent
        .file_name()
        .and_then(|s| s.to_str())
        .and_then(|s| u8::from_str_radix(s, 16).ok())
        .unwrap() as usize;
    let Ok(_writer) =
        WRITERS.get_or_init(|| std::array::from_fn(|_| Mutex::new(())))[bucket].lock()
    else {
        return false;
    };
    let Ok(_guard) = lock_bucket(parent) else {
        return false;
    };
    // The temporary name is private to this bucket. Only a previous interrupted
    // writer can have left a regular file here once we own the lock.
    let temporary = parent.join(".pending");
    if file(&temporary) && fs::remove_file(&temporary).is_err() {
        return false;
    }
    if fs::symlink_metadata(&path).is_ok() && !file(&path) {
        return false;
    }
    let mut stored = Vec::new();
    let mut used = 0;
    let legacy = root.join(LEGACY).join(parent.file_name().unwrap());
    // Published v2 records stay readable and share the quota. An older binary
    // can only publish in v2, so its directory locks never block a v3 writer.
    for dir in [parent, legacy.as_path()] {
        if dir == legacy && !safe_bucket(root, LEGACY, dir) {
            continue;
        }
        let Ok(children) = fs::read_dir(dir) else {
            return false;
        };
        for entry in children.flatten() {
            if !entry.file_type().is_ok_and(|t| t.is_file()) {
                continue;
            }
            if !entry.file_name().to_str().is_some_and(managed) {
                continue;
            }
            let Ok(metadata) = entry.metadata() else {
                return false;
            };
            let size = charge(metadata.len());
            used += size;
            stored.push((
                metadata.modified().unwrap_or(UNIX_EPOCH),
                entry.path(),
                size,
                false,
            ));
        }
    }
    // Remove the old version before reserving replacement space. A reader that
    // already opened it can finish; any other reader simply recomputes.
    if let Some(index) = stored.iter().position(|(_, p, ..)| p == &path) {
        let (_, _, size, _) = stored.swap_remove(index);
        if fs::remove_file(&path).is_err() {
            return false;
        }
        used -= size;
    }
    if used + charge(bytes.len() as u64) > budget || stored.len() >= entries {
        stored.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        // A single SDK syntax packet can displace dozens of cheap-to-store
        // results and their lookup records. Evict a bounded recent subset
        // last. Both classes still share the original byte and entry limits.
        let (mut slots, mut space) = (entries / 4, budget / 16);
        for (_, path, size, keep) in stored.iter_mut().rev() {
            if slots == 0 || space < 4096 {
                break;
            }
            if *size <= space && helper_record(path) {
                *keep = true;
                slots -= 1;
                space -= *size;
            }
        }
    }
    let mut count = stored.len();
    let evict = stored
        .iter()
        .filter(|s| !s.3)
        .chain(stored.iter().filter(|s| s.3));
    for (_, old, size, _) in evict {
        if used + charge(bytes.len() as u64) <= budget && count < entries {
            break;
        }
        if fs::remove_file(old).is_err() {
            return false;
        }
        used -= size;
        count -= 1;
    }
    let result = (|| -> std::io::Result<()> {
        let mut output = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        output.write_all(bytes)?;
        if sync {
            output.sync_all()?;
        }
        drop(output);
        fs::rename(&temporary, &path)
    })();
    if result.is_err() && file(&temporary) {
        let _ = fs::remove_file(temporary);
    }
    result.is_ok()
}

pub fn clear(root: &Path, accept: impl Fn(&str) -> bool) {
    if !directory(root) {
        return;
    }
    for store in [DIRECTORY, LEGACY] {
        let store = root.join(store);
        if directory(&store) {
            clear_store(&store, &accept);
        }
    }
}

fn clear_store(store: &Path, accept: &impl Fn(&str) -> bool) {
    for bucket in "0123456789abcdef".chars() {
        let directory = store.join(bucket.to_string());
        if !self::directory(&directory) {
            continue;
        }
        let Ok(entries) = fs::read_dir(directory) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                continue;
            };
            if managed(name)
                && name
                    .strip_suffix(".bin")
                    .and_then(|n| n.rsplit_once('-'))
                    .is_some_and(|(namespace, _)| accept(namespace))
                && entry.file_type().is_ok_and(|kind| kind.is_file())
            {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Temp(PathBuf);
    impl Temp {
        fn new() -> Self {
            let p = env::temp_dir().join(format!(
                "thor-storage-{}-{}",
                std::process::id(),
                SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            fs::create_dir(&p).unwrap();
            Self(p)
        }
    }
    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    fn same_bucket(root: &Path, namespace: &str, count: usize) -> Vec<String> {
        let keys = (0..10000)
            .map(|n| crate::digest::sha256(n.to_string().as_bytes()))
            .filter(|key| {
                let path = location(root, namespace, key).unwrap();
                path.parent().unwrap().ends_with("0")
            })
            .take(count)
            .collect::<Vec<_>>();
        if keys.len() != count {
            panic!("insufficient test keys");
        }
        keys
    }

    #[test]
    fn parser_churn_preserves_small_helper_records_within_both_limits() {
        let root = Temp::new();
        let helper_names = ["request-v1", "eval-v1", "prepared-v1", "scalar-v1"];
        let budget = 64 * 4096;
        let entries = 16;
        let mut records = Vec::new();
        for name in helper_names {
            let key = same_bucket(&root.0, name, 1).pop().unwrap();
            let saved = write_budget(&root.0, name, &key, b"helper", false, budget, entries);
            if !saved {
                panic!("could not write helper");
            }
            let path = location(&root.0, name, &key).unwrap();
            let file = fs::OpenOptions::new().write(true).open(path).unwrap();
            file.set_times(fs::FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(1)))
                .unwrap();
            records.push((name, key));
        }
        let keys = same_bucket(&root.0, "syntax-test", 32);
        for (i, key) in keys.iter().enumerate() {
            let bytes = if i < 16 { 1 } else { 8 * 4096 };
            let saved = write_budget(
                &root.0,
                "syntax-test",
                key,
                &vec![0; bytes],
                false,
                budget,
                entries,
            );
            if !saved {
                panic!("parser packet rejected");
            }
            let files = fs::read_dir(root.0.join(DIRECTORY).join("0"))
                .unwrap()
                .flatten()
                .filter(|entry| entry.file_name().to_string_lossy().ends_with(".bin"))
                .collect::<Vec<_>>();
            let used: u64 = files
                .iter()
                .map(|entry| charge(entry.metadata().unwrap().len()))
                .sum();
            if used > budget || files.len() > entries {
                panic!("shared quota exceeded");
            }
        }
        for (name, key) in records {
            let value = read(&root.0, name, &key);
            if value.as_deref() != Some(b"helper".as_slice()) {
                panic!("lost {name}");
            }
        }
        // A full-size entry can still reclaim the entire bucket.
        let saved = write_budget(
            &root.0,
            "syntax-test",
            &keys[0],
            &vec![0; budget as usize],
            false,
            budget,
            entries,
        );
        let slots = fs::read_dir(root.0.join(DIRECTORY).join("0"))
            .unwrap()
            .flatten()
            .filter(|entry| entry.file_name().to_string_lossy().ends_with(".bin"))
            .count();
        if !saved || slots != 1 {
            panic!("soft reserve prevented eviction");
        }
    }

    #[test]
    fn helper_only_pressure_keeps_newest_without_starving_parser() {
        let root = Temp::new();
        let keys = same_bucket(&root.0, "eval-v1", 5);
        for (i, key) in keys.iter().enumerate() {
            let saved = write_budget(&root.0, "eval-v1", key, b"result", false, 65536, 4);
            if !saved {
                panic!("helper write failed");
            }
            let path = location(&root.0, "eval-v1", key).unwrap();
            let file = fs::OpenOptions::new().write(true).open(path).unwrap();
            file.set_times(
                fs::FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(i as u64 + 1)),
            )
            .unwrap();
        }
        let syntax = same_bucket(&root.0, "syntax-test", 4);
        for key in syntax {
            let saved = write_budget(&root.0, "syntax-test", &key, b"syntax", false, 65536, 4);
            if !saved {
                panic!("new parser entry lost");
            }
        }
        let hits = keys
            .iter()
            .map(|key| read(&root.0, "eval-v1", key).is_some())
            .collect::<Vec<_>>();
        if hits != [false, false, false, false, true] {
            panic!("unexpected hits: {hits:?}");
        }
    }

    #[test]
    fn bounded_bucket_evicts_old_records_and_replacement_is_atomic() {
        let root = Temp::new();
        let mut keys = Vec::new();
        for n in 0..1000 {
            let key = crate::digest::sha256(n.to_string().as_bytes());
            if location(&root.0, "test", &key).unwrap().parent()
                == location(&root.0, "test", &"a".repeat(64)).unwrap().parent()
            {
                keys.push(key);
            }
            if keys.len() == 5 {
                break;
            }
        }
        for key in &keys {
            let saved = write_budget(&root.0, "test", key, b"value", false, 8192, 2);
            if !saved {
                panic!("cache write failed");
            }
        }
        let hits = keys
            .iter()
            .filter(|key| read(&root.0, "test", key).is_some())
            .count();
        if hits != 2 {
            panic!("entry/byte budget was not enforced: {hits}");
        }
        let saved = write_budget(&root.0, "test", &keys[4], b"replacement", true, 8192, 2);
        if !saved || read(&root.0, "test", &keys[4]).as_deref() != Some(b"replacement") {
            panic!("replacement failed");
        }
        let saved = write_budget(&root.0, "test", &keys[4], &vec![0; 9000], false, 8192, 2);
        if saved || read(&root.0, "test", &keys[4]).as_deref() != Some(b"replacement") {
            panic!("oversize write damaged existing cache");
        }
    }
    #[test]
    fn namespaces_and_keys_cannot_escape_and_clear_preserves_unknown_files() {
        let root = Temp::new();
        let key = "a".repeat(64);
        for namespace in ["../escape", "", "with/slash"] {
            let saved = write(&root.0, namespace, &key, b"data", false);
            if saved {
                panic!("invalid namespace accepted");
            }
        }
        let saved = write(&root.0, "test", &key, b"data", false);
        if !saved {
            panic!("write failed");
        }
        let path = location(&root.0, "test", &key).unwrap();
        let notes = path.parent().unwrap().join("notes.txt");
        fs::write(&notes, b"keep").unwrap();
        clear(&root.0, |_| true);
        if path.exists() || fs::read(notes).unwrap() != b"keep" {
            panic!("clear changed unrelated files");
        }
    }
    #[test]
    fn concurrent_writers_never_publish_partial_records() {
        let root = Temp::new();
        let key = "b".repeat(64);
        let workers = (0..16)
            .map(|n| {
                let root = root.0.clone();
                let key = key.clone();
                std::thread::spawn(move || write(&root, "test", &key, &vec![n; 8192], false))
            })
            .collect::<Vec<_>>();
        let mut writes = 0;
        for worker in workers {
            writes += usize::from(worker.join().unwrap());
        }
        let bytes = read(&root.0, "test", &key).unwrap();
        if writes == 0 || bytes.len() != 8192 || bytes.iter().any(|b| *b != bytes[0]) {
            panic!("partial concurrent cache record");
        }
        let parent = location(&root.0, "test", &key).unwrap();
        if fs::read_dir(parent.parent().unwrap())
            .unwrap()
            .flatten()
            .any(|e| {
                e.file_name().to_string_lossy().starts_with('.') && e.file_name() != ".writer-lock"
            })
        {
            panic!("writer left temporary files/locks");
        }
    }
    #[test]
    fn namespace_shares_quota_and_recent_reads_protect_hot_entries() {
        let root = Temp::new();
        let key = "e".repeat(64);
        let bucket = location(&root.0, "first", &key).unwrap();
        let other = (0..1000)
            .map(|n| crate::digest::sha256(n.to_string().as_bytes()))
            .find(|key| location(&root.0, "second", key).unwrap().parent() == bucket.parent())
            .unwrap();
        let a = write_budget(&root.0, "first", &key, b"first", false, 16384, 1);
        let b = write_budget(&root.0, "second", &other, b"second", false, 16384, 1);
        if !a
            || !b
            || read(&root.0, "first", &key).is_some()
            || read(&root.0, "second", &other).as_deref() != Some(b"second")
        {
            panic!("namespaces escaped shared entry budget");
        }
        let source = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(location(&root.0, "second", &other).unwrap())
            .unwrap();
        source
            .set_times(fs::FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(1)))
            .unwrap();
        let _bytes = read(&root.0, "second", &other).unwrap();
        if source
            .metadata()
            .unwrap()
            .modified()
            .unwrap()
            .elapsed()
            .unwrap()
            > Duration::from_secs(10)
        {
            panic!("cache hit did not refresh stale LRU timestamp");
        }
    }
    #[cfg(unix)]
    #[test]
    fn a_duplicate_descriptor_does_not_extend_a_completed_write() {
        let root = Temp::new();
        let guard = lock_bucket(&root.0).unwrap();
        let duplicate = guard.0.try_clone().unwrap();
        let busy = lock_bucket(&root.0);
        assert!(matches!(busy, Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock));
        drop(guard);
        let next = lock_bucket(&root.0).expect("completed write still owns the bucket");
        drop(duplicate);
        let busy = lock_bucket(&root.0);
        assert!(matches!(busy, Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock));
        drop(next);
    }

    #[test]
    fn process_death_releases_bucket_and_recovers_partial_write() {
        use std::process::{Command, Stdio};
        const CHILD_BUCKET: &str = "THOR_TEST_INTERRUPTED_WRITER_BUCKET";
        if let Some(bucket) = env::var_os(CHILD_BUCKET) {
            let bucket = PathBuf::from(bucket);
            let _lock = lock_bucket(&bucket).unwrap();
            fs::write(bucket.join(".pending"), b"incomplete").unwrap();
            fs::write(bucket.join("ready"), []).unwrap();
            // EOF also releases the child if its parent exits before killing it.
            let mut byte = [0];
            let _ = std::io::stdin().read(&mut byte);
            return;
        }

        let root = Temp::new();
        let key = "c".repeat(64);
        let saved = write(&root.0, "test", &key, b"published", false);
        assert!(saved);
        let record = location(&root.0, "test", &key).unwrap();
        let bucket = record.parent().unwrap();
        let mut writer = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "diskcache::tests::process_death_releases_bucket_and_recovers_partial_write",
            ])
            .env(CHILD_BUCKET, bucket)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + Duration::from_secs(15);
        while !bucket.join("ready").is_file() {
            let status = writer.try_wait().unwrap();
            if status.is_some() || std::time::Instant::now() >= deadline {
                let _ = writer.kill();
                let _ = writer.wait();
                panic!("child failed to acquire cache lock: {status:?}");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let busy = write(&root.0, "test", &key, b"overwrite", false);
        let during = read(&root.0, "test", &key);
        writer.kill().unwrap();
        writer.wait().unwrap();
        assert!(!busy);
        assert_eq!(during.as_deref(), Some(b"published".as_slice()));

        let recovered = write(&root.0, "test", &key, b"complete", true);
        let after = read(&root.0, "test", &key);
        assert!(recovered);
        assert_eq!(after.as_deref(), Some(b"complete".as_slice()));
        assert!(!bucket.join(".pending").exists());
    }

    #[test]
    fn legacy_lock_does_not_block_new_writes_or_hide_legacy_records_from_quota() {
        let root = Temp::new();
        let key = "f".repeat(64);
        let record = location(&root.0, "test", &key).unwrap();
        let old = root
            .0
            .join(LEGACY)
            .join(record.strip_prefix(root.0.join(DIRECTORY)).unwrap());
        let marker = old.parent().unwrap().join(".write-lock");
        fs::create_dir_all(&marker).unwrap();
        fs::write(&old, b"legacy").unwrap();
        let initial = read(&root.0, "test", &key);
        assert_eq!(initial.as_deref(), Some(b"legacy".as_slice()));
        let saved = write_budget(&root.0, "test", &key, b"current", false, 4096, 1);
        let after = read(&root.0, "test", &key);
        assert!(saved);
        assert_eq!(after.as_deref(), Some(b"current".as_slice()));
        assert!(!old.exists());
        assert!(marker.is_dir());
    }

    #[test]
    fn unavailable_or_locked_storage_is_optional() {
        let root = Temp::new();
        let blocked = root.0.join("file");
        fs::write(&blocked, b"preserve").unwrap();
        let key = "d".repeat(64);
        let saved = write(&blocked, "test", &key, b"data", false);
        if saved
            || read(&blocked, "test", &key).is_some()
            || fs::read(&blocked).unwrap() != b"preserve"
        {
            panic!("unavailable cache changed files");
        }
        let saved = write(&root.0, "test", &key, b"good", false);
        if !saved {
            panic!("write failed");
        }
        let path = location(&root.0, "test", &key).unwrap();
        let lock = lock_bucket(path.parent().unwrap()).unwrap();
        let saved = write(&root.0, "test", &key, b"replacement", false);
        if saved || read(&root.0, "test", &key).as_deref() != Some(b"good") {
            panic!("busy cache changed existing entry");
        }
        drop(lock);
    }
    #[cfg(unix)]
    #[test]
    fn links_are_never_followed_for_write_read_or_eviction() {
        let root = Temp::new();
        let outside = Temp::new();
        let key = "c".repeat(64);
        fs::create_dir(root.0.join(DIRECTORY)).unwrap();
        let path = location(&root.0, "test", &key).unwrap();
        std::os::unix::fs::symlink(&outside.0, path.parent().unwrap()).unwrap();
        let saved = write(&root.0, "test", &key, b"data", false);
        clear(&root.0, |_| true);
        if saved
            || read(&root.0, "test", &key).is_some()
            || fs::read_dir(&outside.0).unwrap().next().is_some()
        {
            panic!("cache followed a directory link");
        }
    }
    #[cfg(unix)]
    #[test]
    fn linked_records_and_bucket_links_survive_clear() {
        let root = Temp::new();
        let outside = Temp::new();
        let key = "f".repeat(64);
        let path = location(&root.0, "test", &key).unwrap();
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let target = outside.0.join("data");
        fs::write(&target, b"keep").unwrap();
        std::os::unix::fs::symlink(&target, &path).unwrap();
        let saved = write(&root.0, "test", &key, b"replace", false);
        clear(&root.0, |_| true);
        if saved
            || read(&root.0, "test", &key).is_some()
            || !path.is_symlink()
            || fs::read(&target).unwrap() != b"keep"
        {
            panic!("cache changed a linked record");
        }
    }
}
