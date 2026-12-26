//! A manifest tracks what Thor can retire. Odin directory inputs are wider:
//! they also see unlisted sources that happen to occupy the same package.
use super::*;

#[cfg(unix)]
pub(super) struct Lease {
    path: PathBuf,
    _guard: crate::diskcache::BucketLock,
}

#[cfg(unix)]
pub(super) fn reserve(project: &Project) -> Result<()> {
    let mut lease = project.output_lease.borrow_mut();
    if lease
        .as_ref()
        .is_some_and(|held| held.path == project.destination)
    {
        return Ok(());
    }
    fs::create_dir_all(&project.destination)?;
    let guard = crate::diskcache::lock_bucket(&project.destination).map_err(|err| {
        Error::new(format!(
            "Cannot reserve Thor output directory {}: {err}. Use a separate --output-dir for concurrent builds.",
            project.destination.display()
        ))
    })?;
    *lease = Some(Lease {
        path: project.destination.clone(),
        _guard: guard,
    });
    Ok(())
}

// Check package membership after obsolete names have been retired. Do not
// recurse into linked SDK directories, or remove any unowned entry.
pub(super) fn packages<'a>(paths: impl Iterator<Item = &'a PathBuf>) -> Result<()> {
    let mut dirs = BTreeMap::<&Path, BTreeSet<&Path>>::new();
    for path in paths.filter(|path| path.extension().is_some_and(|e| e == "odin")) {
        if let Some(dir) = path.parent() {
            dirs.entry(dir).or_default().insert(path);
        }
    }
    for (dir, mut want) in dirs {
        let mut unmatched = vec![];
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            if path.extension().is_some_and(|e| e == "odin")
                && !want.remove(path.as_path())
                && !entry.file_type()?.is_dir()
            {
                unmatched.push(path);
            }
        }
        // A folding volume may preserve the original spelling. Match those
        // one-to-one by identity only after removing all exact matches.
        for path in unmatched {
            let id = published_id(&path)?;
            let spelling = want
                .iter()
                .copied()
                .find(|p| published_id(p).is_ok_and(|v| v == id));
            if let Some(expected) = spelling {
                want.remove(expected);
            } else {
                return Err(Error::new(format!(
                    "Unexpected Odin source in generated package: {}. Move it out of the generated directory or choose a separate --output-dir.",
                    path.display()
                )));
            }
        }
        if let Some(missing) = want.first() {
            return Err(Error::new(format!(
                "Missing generated Odin source or filename collision: {}",
                missing.display()
            )));
        }
    }
    Ok(())
}
