//! Project-specific checked SDK files share one sparse native package tree.
//! A layout-specific root prevents a prior directory link becoming a write parent.
use super::*;
use crate::semantics::Ref;

// A standalone package cannot rely on the build driver's private ODIN_ROOT.
// After checking the original calls, retain the public spelling when every
// SDK candidate belongs to a closed group of contextless scalar operations.
// Check the entire group before changing any call, including recursive edges.
// Other SDKs and mixed groups retain the original checked entry points.
pub(super) fn standalone_calls(
    resolver: &mut Resolver<'_>,
    facts: &mut crate::purity::Facts,
) -> Result<()> {
    let direct = facts
        .targets
        .values()
        .flatten()
        .copied()
        .filter(|target| resolver.sources[target.file].shared_native)
        .collect::<BTreeSet<_>>();
    if direct.is_empty()
        || !facts.conditional.is_empty()
        || facts
            .targets
            .values()
            .any(|group| group.iter().any(|t| direct.contains(t)) && !group.is_subset(&direct))
    {
        return Ok(());
    }
    let Some(root) = resolver
        .sources
        .iter()
        .find_map(|s| s.info["odin_root"].as_str())
    else {
        return Ok(());
    };
    let sdk = canonicalize(root)?;
    for &target in &direct {
        if !resolver.sources[target.file].path.starts_with(&sdk)
            || !facts.checked.contains(&target)
            || facts.parallel_callbacks.contains(&target)
            || facts.faults.contains_key(&target)
            || facts.gaps.contains_key(&target)
            || !scalar_body(resolver, target, facts, &direct)
        {
            return Ok(());
        }
    }
    facts.targets.retain(|_, group| group.is_disjoint(&direct));
    Ok(())
}

fn scalar_body(
    resolver: &mut Resolver<'_>,
    target: Ref,
    facts: &crate::purity::Facts,
    direct: &BTreeSet<Ref>,
) -> bool {
    use crate::semantics::Type;
    let source = &resolver.sources[target.file];
    let (Some(sig), Some(body)) = (
        source.role(target.node, "type"),
        source.role(target.node, "body"),
    ) else {
        return false;
    };
    if source.node(sig).data["calling_convention"] != "contextless"
        || source.descendants(sig).any(|id| {
            source.node(id).kind == "Field"
                && (source
                    .role(id, "default")
                    .is_some_and(|d| source.node(d).kind != "Literal")
                    || source.node(id).data["variadic"] == true)
        })
    {
        return false;
    }
    for role in ["params", "results"] {
        let fields = resolver.fields(
            Ref {
                node: sig,
                ..target
            },
            role,
        );
        if fields.is_empty()
            || !fields.iter().all(|(_, ty)| {
                ty.is_some_and(|t| {
                    let ty = resolver.type_of(t);
                    ty.numeric()
                        || matches!(&ty, Type::Enum(_))
                        || matches!(&ty, Type::Scalar { name, .. } if name == "bool")
                })
            })
        {
            return false;
        }
    }
    source
        .descendants(body)
        .all(|id| match source.node(id).kind.as_str() {
            "Block" | "Return" | "Declaration" | "Ident" | "Literal" | "Binary" | "Paren"
            | "Selector" | "ImplicitSelector" | "If" | "Switch" | "Case" | "Assignment" => true,
            "Unary" => matches!(source.node(id).op.as_str(), "-" | "+" | "!" | "~"),
            "Cast" => source.role(id, "type").is_some_and(|node| {
                resolver
                    .primitive(Ref { node, ..target })
                    .is_some_and(|t| t.numeric())
            }),
            "Call" => source.role(id, "callee").is_some_and(|node| {
                let callee = Ref { node, ..target };
                resolver.primitive(callee).is_some_and(|t| t.numeric())
                    || crate::purity::deterministic_intrinsic(resolver, callee).is_some()
                    || facts
                        .targets
                        .get(&Ref { node: id, ..target })
                        .is_some_and(|group| !group.is_empty() && group.is_subset(direct))
            }),
            _ => false,
        })
}

// Odin reserves the core/ vendor/ shared collections. A second copy of an SDK
// package (even via a different importer) splits native type identity. Walk
// imports of the emitted files and redirect exactly the reverse closure of
// packages with checked declarations. Build and check retain the sparse SDK.
struct PackageImports<'a> {
    sdk: &'a Path,
    runtime: &'a Path,
    support: &'a str,
}

impl PackageImports<'_> {
    fn directory(&self, path: &str, parent: &Path) -> Option<PathBuf> {
        let directory = match path.split_once(':') {
            Some((collection @ ("core" | "vendor" | "shared"), rest)) => {
                self.sdk.join(collection).join(rest)
            }
            Some((name, rest)) if name == self.support || name == "thor" => self.runtime.join(rest),
            Some(_) => return None,
            None => parent.join(path),
        };
        let dir = canonicalize(directory).ok()?;
        (dir.starts_with(self.runtime)
            || ["core", "vendor", "shared"]
                .iter()
                .any(|name| dir.starts_with(self.sdk.join(name))))
        .then_some(dir)
    }

    fn read(&self, raw: &str, parent: &Path) -> Vec<(Span, PathBuf)> {
        if !raw.contains("import") {
            return Vec::new();
        }
        let tokens = crate::diagnosticcleanup::tokens(raw);
        let mut imports = Vec::new();
        for (index, token) in tokens.iter().enumerate() {
            if *token != "import" || index > 0 && tokens[index - 1] == "foreign" {
                continue;
            }
            let Some(literal) = tokens
                .iter()
                .skip(index + 1)
                .take(2)
                .find(|t| t.len() >= 2 && t.starts_with(['"', '`']))
            else {
                continue;
            };
            let Ok(path) = unquote(literal) else {
                continue;
            };
            if let Some(dir) = self.directory(&path, parent) {
                let start = literal.as_ptr() as usize - raw.as_ptr() as usize;
                imports.push((Span::new(start, start + literal.len()), dir));
            }
        }
        imports
    }
}

impl SdkMirror {
    pub fn expose_packages(
        &mut self,
        destination: &Path,
        project: &str,
        support: &str,
        outputs: &mut BTreeMap<PathBuf, (usize, Emitted)>,
    ) -> Result<()> {
        let Some(view) = self.environment.remove("ODIN_ROOT") else {
            return Ok(());
        };
        let root = self
            .roots
            .iter()
            .find(|(_, v)| **v == view)
            .map(|(root, _)| root)
            .ok_or_else(|| Error::new("missing original SDK"))?;
        let reader = PackageImports {
            sdk: root,
            runtime: &self.runtime,
            support,
        };
        let mut affected = self
            .changed
            .iter()
            .filter(|path| path.starts_with(root))
            .filter_map(|path| path.parent().map(Path::to_owned))
            .collect::<BTreeSet<_>>();
        let mut work = affected.clone();
        let mut clients = BTreeMap::<PathBuf, BTreeSet<PathBuf>>::new();
        let mut imports = BTreeMap::new();
        for (path, (_, file)) in outputs.iter() {
            let original = path
                .strip_prefix(&view)
                .map(|p| root.join(p))
                .unwrap_or_else(|_| path.clone());
            let deps = reader.read(&file.text, original.parent().unwrap());
            work.extend(deps.iter().map(|(_, dir)| dir.clone()));
            imports.insert(path.clone(), deps);
        }
        let mut visited = BTreeSet::new();
        let mut sources = BTreeMap::new();
        while let Some(dir) = work.pop_first() {
            if !visited.insert(dir.clone()) || !dir.is_dir() {
                continue;
            }
            for entry in fs::read_dir(&dir)? {
                let file = entry?.path();
                if self.changed.contains(&file)
                    || file.extension().is_none_or(|ext| ext != "odin")
                    || file.starts_with(&self.runtime)
                        && file.to_string_lossy().ends_with("_test.odin")
                {
                    continue;
                }
                let raw = fs::read_to_string(&file)?;
                let deps = reader.read(&raw, &dir);
                for (_, dep) in &deps {
                    clients.entry(dep.clone()).or_default().insert(dir.clone());
                    if !visited.contains(dep) {
                        work.insert(dep.clone());
                    }
                }
                sources.insert(file, (raw, deps));
            }
        }
        work.clone_from(&affected);
        while let Some(dir) = work.pop_first() {
            for client in clients.get(&dir).into_iter().flatten() {
                if affected.insert(client.clone()) {
                    work.insert(client.clone());
                }
            }
        }
        let layout = sha256(&serde_json::to_vec(&(&affected, &self.changed))?);
        let base = PathBuf::from(format!(".thor-sdk-standalone-{}", &layout[..12]));
        let mut published = BTreeMap::new();
        for dir in affected {
            let relative = if let Ok(path) = dir.strip_prefix(&self.runtime) {
                base.join("runtime").join(path)
            } else {
                base.join("odin").join(
                    dir.strip_prefix(root)
                        .map_err(|_| Error::new("SDK dependency outside installation"))?,
                )
            };
            published.insert(dir, relative);
        }
        let replacement = |dep: &Path| {
            published.get(dep).map(|dir| {
                json!(format!(
                    "{project}:{}",
                    dir.to_string_lossy().replace('\\', "/")
                ))
                .to_string()
            })
        };
        // Rewrite structured output through the usual mapped edit path so
        // later diagnostics, breakpoints and nested witnesses keep their spans.
        let mut files = BTreeMap::new();
        for (path, (index, mut emitted)) in std::mem::take(outputs) {
            let mut edits = vec![];
            for (span, dep) in &imports[&path] {
                let Some(text) = replacement(dep) else {
                    continue;
                };
                let mut origin = emitted
                    .lookup(span.start, span.end - span.start)
                    .ok_or_else(|| Error::new("unmapped SDK import"))?;
                origin.exact = false;
                edits.push(crate::emit::MappedEdit {
                    span: *span,
                    text,
                    origin,
                });
            }
            if !edits.is_empty() {
                emitted = emitted.rewrite(&edits).map_err(Error::new)?;
            }
            let output = match path.strip_prefix(&view) {
                Ok(suffix) => destination.join(&base).join("odin").join(suffix),
                Err(_) => path,
            };
            if files.insert(output, (index, emitted)).is_some() {
                return Err(Error::new("standalone SDK output collision"));
            }
        }
        *outputs = files;
        self.links.retain(|path, _| !path.starts_with(&view));
        for (file, (mut raw, deps)) in sources {
            let Some(dir) = published.get(file.parent().unwrap()) else {
                continue;
            };
            for (span, dep) in deps.iter().rev() {
                if let Some(text) = replacement(dep) {
                    raw.replace_range(span.start..span.end, &text);
                }
            }
            self.replacements.insert(
                destination.join(dir).join(file.file_name().unwrap()),
                raw.into_bytes(),
            );
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct SdkMirror {
    pub environment: BTreeMap<String, PathBuf>,
    pub links: BTreeMap<PathBuf, PathBuf>,
    pub replacements: BTreeMap<PathBuf, Vec<u8>>,
    roots: BTreeMap<PathBuf, PathBuf>,
    changed: BTreeSet<PathBuf>,
    runtime: PathBuf,
    backend_runtime: PathBuf,
}
impl SdkMirror {
    pub fn plan(
        resolver: &Resolver<'_>,
        facts: &crate::purity::Facts,
        collections: &mut BTreeMap<String, PathBuf>,
        destination: &Path,
        overlays: &BTreeMap<PathBuf, String>,
        runtime_paths: (&Path, &Path),
        evaluation: Option<&crate::evaluation::Plan>,
    ) -> Result<Self> {
        let sources = resolver.sources;
        let (runtime, backend_runtime) = runtime_paths;
        let mut changed = facts
            .targets
            .values()
            .flatten()
            .filter_map(|target| {
                let source = &sources[target.file];
                source.shared_native.then(|| source.path.clone())
            })
            .collect::<BTreeSet<_>>();
        changed.extend(resolver.parameter_witnesses.values().filter_map(|witness| {
            let source = &sources[witness.declaration.file];
            (source.shared_native && evaluation.is_none_or(|plan| {
                plan.emits(source, witness.declaration.node)
            })).then(|| source.path.clone())
        }));
        if let Some(plan) = evaluation {
            changed.extend(
                sources
                    .iter()
                    .filter(|source| {
                        source.shared_native
                            && !source.path.starts_with(runtime)
                            && plan
                                .files
                                .get(&source.path)
                                .is_some_and(|view| !view.keep.is_empty())
                    })
                    .map(|source| source.path.clone()),
            );
            let packages = changed
                .iter()
                .filter_map(|path| path.parent().map(Path::to_path_buf))
                .collect::<BTreeSet<_>>();
            changed.extend(
                sources
                    .iter()
                    .filter(|source| {
                        source.shared_native
                            && source
                                .path
                                .parent()
                                .is_some_and(|path| packages.contains(path))
                    })
                    .map(|source| source.path.clone()),
            );
        }
        // SDK overlays also apply to ordinary calls. A new unsaved SDK file
        // need not be inspected by Thor's analyses for Odin to require it.
        // Keep this lookup out of ordinary builds without overlays.
        if !overlays.is_empty() {
            let sdk = sources.iter().find_map(|source| source.info["odin_root"].as_str())
                .map(crate::project::canonicalize).transpose()?;
            changed.extend(overlays.keys().filter(|path| {
                sdk.as_ref().is_some_and(|sdk| path.starts_with(sdk))
                    || sources.iter().any(|source| source.shared_native && source.path == **path)
            }).cloned());
        }
        if changed.is_empty() {
            return Ok(Self::default());
        }
        let sdk = sources
            .iter()
            .find_map(|s| s.info["odin_root"].as_str())
            .map(crate::project::canonicalize)
            .transpose()?;
        let mut roots = BTreeSet::new();
        for path in &changed {
            if let Some(sdk) = sdk.as_ref().filter(|sdk| path.starts_with(sdk)) {
                roots.insert(sdk.clone());
                continue;
            }
            let root = sources
                .iter()
                .flat_map(|s| s.collection_roots.values())
                .filter_map(|root| crate::project::canonicalize(root).ok())
                .filter(|root| path.starts_with(root))
                .max_by_key(|root| root.components().count())
                .ok_or_else(|| {
                    Error::new(format!(
                        "checked native source has no collection root: {}",
                        path.display()
                    ))
                })?;
            roots.insert(root);
        }
        changed.extend(
            overlays
                .keys()
                .filter(|path| roots.iter().any(|root| path.starts_with(root)))
                .cloned(),
        );
        let layout = sha256(&serde_json::to_vec(&(&roots, &changed))?);
        let base = destination.join(format!(".thor-sdk-linked-{}", &layout[..12]));
        let mut this = Self {
            changed,
            runtime: runtime.to_path_buf(),
            backend_runtime: backend_runtime.to_path_buf(),
            ..Self::default()
        };
        for root in roots {
            let native = sdk.as_ref() == Some(&root);
            let output = if native {
                base.join("odin")
            } else {
                base.join(format!(
                    "collection-{}",
                    &sha256(root.to_string_lossy().as_bytes())[..12]
                ))
            };
            this.roots.insert(root.clone(), output.clone());
            if native {
                if evaluation.is_none() {
                    this.environment.insert("ODIN_ROOT".into(), output);
                }
                for name in ["base", "core", "vendor", "shared", "bin", "lib"] {
                    let path = root.join(name);
                    if path.exists() {
                        this.include(&path)?;
                    }
                }
            } else {
                this.include(&root)?;
            }
        }
        for (path, raw) in overlays {
            if this.changed.contains(path) {
                let output = this
                    .output(path)
                    .ok_or_else(|| Error::new("SDK overlay has no output root"))?;
                this.replacements.insert(output, raw.as_bytes().to_vec());
            }
        }
        for root in collections.values_mut().filter(|_| evaluation.is_none()) {
            if let Ok(canonical) = crate::project::canonicalize(&root) {
                if let Some(output) = this.output(&canonical) {
                    *root = output;
                }
            }
        }
        Ok(this)
    }
    pub fn output(&self, path: &Path) -> Option<PathBuf> {
        self.roots
            .iter()
            .filter_map(|(root, output)| {
                path.strip_prefix(root)
                    .ok()
                    .map(|suffix| (root.components().count(), output.join(suffix)))
            })
            .max_by_key(|(depth, _)| *depth)
            .map(|(_, path)| path)
    }
    pub fn adapts(&self, path: &Path) -> bool {
        self.changed.contains(path)
    }
    fn include(&mut self, path: &Path) -> Result<()> {
        if path.starts_with(&self.runtime)
            && path.file_name().is_some_and(|name| {
                let name = name.to_string_lossy();
                name.ends_with("_test.odin") || name.ends_with("_test.thor")
            })
        {
            return Ok(());
        }
        if self.changed.contains(path) {
            return Ok(());
        }
        if self.changed.iter().any(|changed| changed.starts_with(path)) {
            let mut children = fs::read_dir(path)?
                .map(|entry| entry.map(|entry| entry.path()))
                .collect::<std::io::Result<Vec<_>>>()?;
            children.sort();
            for child in children {
                self.include(&child)?;
            }
        } else {
            let output = self
                .output(path)
                .ok_or_else(|| Error::new("SDK link has no output root"))?;
            let target = path
                .strip_prefix(&self.runtime)
                .ok()
                // Root metadata (for example runtime/README.md) is not part
                // of the filtered package view. Keep its original authority.
                .filter(|suffix|suffix.components().count()>1||path.is_dir())
                .map(|suffix| self.backend_runtime.join(suffix))
                .unwrap_or_else(|| path.to_path_buf());
            self.links.insert(output, target);
        }
        Ok(())
    }
}

/// Inspect an alias without treating an ordinary directory as a removable link.
pub(super) fn is_link(path:&Path)->bool {
    let Ok(metadata)=fs::symlink_metadata(path) else{return false;};
    if metadata.file_type().is_symlink(){return true;}
    #[cfg(windows)] {
        use std::os::windows::fs::MetadataExt;
        if metadata.file_attributes()&0x400!=0 {return junction::exists(path).unwrap_or(false);}
    }
    false
}

/// Generated views may use unprivileged Windows junctions and file hard links.
pub(super) fn points_to(path:&Path,target:&Path)->bool {
    let linked=fs::read_link(path).ok();
    #[cfg(windows)]
    let linked=linked.or_else(||junction::get_target(path).ok());
    if let Some(linked)=linked {
        if linked==target {return true;}
        let linked=if linked.is_absolute(){linked}else{path.parent().unwrap_or(Path::new(".")).join(linked)};
        let expected=crate::project::canonicalize(target).ok();
        return expected.is_some()&&crate::project::canonicalize(linked).ok()==expected;
    }
    #[cfg(windows)] {
        if path.is_file()&&target.is_file() {
            if let (Ok(a),Ok(b))=(file_id::get_high_res_file_id(path),file_id::get_high_res_file_id(target)) {
                if a==b {return true;}
            }
            // A different-volume/read-only source may require an independent
            // file copy. Certify its bytes, never just a timestamp or pathname.
            return crate::platform_io::read(path).ok().zip(crate::platform_io::read(target).ok()).is_some_and(|(a,b)|a==b);
        }
    }
    false
}

/// Remove an owned file or alias without following its target. Windows uses
/// RemoveDirectory for directory reparse points, including dangling junctions.
pub(super) fn remove_file_or_link(path:&Path)->std::io::Result<()> {
    #[cfg(windows)] {
        use std::os::windows::fs::{FileTypeExt,MetadataExt};
        let metadata=fs::symlink_metadata(path)?;
        if metadata.file_type().is_symlink_dir() ||
            metadata.file_attributes()&0x410==0x410&&junction::exists(path)? {
            return fs::remove_dir(path);
        }
    }
    fs::remove_file(path)
}

#[cfg(windows)]
fn copy_view_file(path:&Path,target:&Path)->std::io::Result<()> {
    use std::io;
    let parent=path.parent().ok_or_else(||io::Error::other("view file has no parent"))?;
    let nonce=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
    let temporary=parent.join(format!(".thor-view-copy-{}-{nonce}",std::process::id()));
    let copied=(|| {
        let mut input=fs::File::open(target)?;
        let mut output=fs::OpenOptions::new().write(true).create_new(true).open(&temporary)?;
        io::copy(&mut input,&mut output)?;
        drop(output);
        fs::rename(&temporary,path)
    })();
    if copied.is_err(){let _=fs::remove_file(&temporary);}
    copied
}

#[cfg(windows)]
fn unprivileged_link(path:&Path,target:&Path)->std::io::Result<()> {
    if target.is_dir(){return crate::file_alias::directory_junction(target,path);}
    // Hard links preserve edits without copying support files. Generated writes
    // always use atomic replacement, so they cannot change the original inode.
    if !fs::metadata(target)?.permissions().readonly()&&fs::hard_link(target,path).is_ok(){return Ok(());}
    copy_view_file(path,target)
}

pub(super) fn write_link(path:&Path,target:&Path)->Result<()> {
    let existing=is_link(path)||path.is_file();
    // Keep an already-correct Windows alias. Removing a hard link while Odin
    // has its file open can fail even though no filesystem change is needed.
    #[cfg(windows)]
    if existing&&points_to(path,target){return Ok(());}
    let parent=path.parent().ok_or_else(||Error::new("SDK link has no parent"))?;
    fs::create_dir_all(parent)?;
    if existing{remove_file_or_link(path).map_err(|error|Error::new(format!("Cannot replace native alias {}: {error}",path.display())))?;}
    #[cfg(unix)]
    std::os::unix::fs::symlink(target,path)?;
    #[cfg(windows)] {
        let fallback=||unprivileged_link(path,target).map_err(|error|Error::new(format!("Cannot create native library alias {} -> {}: {error}",path.display(),target.display())));
        if !crate::file_alias::symbolic(target,path,target.is_dir())?{fallback()?;}
    }
    #[cfg(not(any(unix,windows)))]
    return Err(Error::new("native SDK overlays require filesystem aliases"));
    Ok(())
}

#[cfg(all(test, any(unix, windows)))]
mod link_tests {
    use super::*;

    #[test]
    fn sparse_runtime_mirrors_keep_root_assets_and_filtered_package_targets() {
        let root=std::env::temp_dir().join(format!("thor-sdk-runtime-assets-{}-{}",std::process::id(),std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        let runtime=root.join("runtime");let view=root.join("view");let output=root.join("output");
        fs::create_dir_all(runtime.join("sample")).unwrap();fs::create_dir_all(view.join("sample")).unwrap();
        fs::write(runtime.join("README.md"),b"root asset").unwrap();
        fs::write(runtime.join("sample/code.odin"),b"package sample").unwrap();
        fs::write(runtime.join("sample/asset.txt"),b"authoritative").unwrap();
        fs::write(view.join("sample/asset.txt"),b"filtered view").unwrap();
        fs::write(runtime.join("sample/code_test.odin"),b"excluded").unwrap();
        let mut mirror=SdkMirror{runtime:runtime.clone(),backend_runtime:view.clone(),..SdkMirror::default()};
        mirror.roots.insert(runtime.clone(),output.clone());mirror.changed.insert(runtime.join("sample/code.odin"));
        mirror.include(&runtime).unwrap();
        let root_target=mirror.links.get(&output.join("README.md")).cloned();
        let package_target=mirror.links.get(&output.join("sample/asset.txt")).cloned();
        let excluded=mirror.links.contains_key(&output.join("sample/code_test.odin"));
        for (path,target) in &mirror.links {write_link(path,target).unwrap();}
        let bytes=fs::read(output.join("README.md")).unwrap();fs::remove_dir_all(&root).unwrap();
        if root_target!=Some(runtime.join("README.md"))||package_target!=Some(view.join("sample/asset.txt"))||excluded||bytes!=b"root asset"{panic!("sparse runtime mirror used a missing or unfiltered support target");}
    }

    #[test]
    fn replacing_owned_links_preserves_targets_and_handles_dangling_directories() {
        let root = std::env::temp_dir().join(format!("thor-sdk-link-{}-{}", std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        let first = root.join("first");
        let second = root.join("second");
        let link = root.join("generated/link");
        fs::create_dir_all(&first).unwrap();
        fs::create_dir_all(&second).unwrap();
        fs::write(first.join("asset"), "original").unwrap();
        write_link(&link, &first).unwrap();
        write_link(&link, &first).unwrap();
        write_link(&link, &second).unwrap();
        let retargeted = points_to(&link, &second);
        fs::remove_dir(&second).unwrap();
        write_link(&link, &first).unwrap();
        let restored = fs::read_to_string(link.join("asset")).unwrap() == "original";
        remove_file_or_link(&link).unwrap();
        write_link(&link, &first.join("asset")).unwrap();
        write_link(&link, &first.join("asset")).unwrap();
        let file_link = fs::read_to_string(&link).unwrap() == "original";
        remove_file_or_link(&link).unwrap();
        let refused_directory = remove_file_or_link(&first).is_err();
        let original = fs::read_to_string(first.join("asset")).unwrap();
        fs::remove_dir_all(root).unwrap();
        if !retargeted || !restored || !file_link || !refused_directory || original != "original" {
            panic!("owned-link replacement changed target files or followed a directory");
        }
    }
    #[cfg(windows)]
    #[test]
    fn unchanged_alias_survives_a_reader_without_delete_sharing() {
        use std::os::windows::fs::OpenOptionsExt;
        let root=std::env::temp_dir().join(format!("thor-open-alias-{}-{}",std::process::id(),std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        fs::create_dir(&root).unwrap();let target=root.join("source.odin");let alias=root.join("view.odin");
        fs::write(&target,b"authoritative").unwrap();unprivileged_link(&alias,&target).unwrap();
        let held=fs::OpenOptions::new().read(true).share_mode(1).open(&alias).unwrap();
        let repeated=write_link(&alias,&target);let bytes=fs::read(&target).unwrap();
        drop(held);fs::remove_dir_all(&root).unwrap();
        if repeated.is_err()||bytes!=b"authoritative" {panic!("unchanged alias was replaced while a reader used it: {repeated:?}");}
    }

    #[cfg(windows)]
    #[test]
    fn unprivileged_aliases_are_replaceable_and_generated_writes_do_not_modify_sources() {
        let root=std::env::temp_dir().join(format!("thor-unprivileged-links-{}-{}",std::process::id(),std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        fs::create_dir_all(&root).unwrap();
        let source=root.join("source");let link=root.join("link");let copied=root.join("copied");
        fs::create_dir(&source).unwrap();fs::write(source.join("file"),b"original").unwrap();
        unprivileged_link(&link,&source).unwrap();
        let directory=points_to(&link,&source);
        remove_file_or_link(&link).unwrap();
        unprivileged_link(&link,&source.join("file")).unwrap();
        let file=points_to(&link,&source.join("file"));
        atomic_write(&link,b"generated").unwrap();
        let original=fs::read(source.join("file")).unwrap();
        copy_view_file(&copied,&source.join("file")).unwrap();
        fs::write(&copied,b"separate").unwrap();
        let independent=fs::read(source.join("file")).unwrap();
        fs::remove_dir_all(&root).unwrap();
        if !directory||!file||original!=b"original"||independent!=b"original" {panic!("unprivileged aliases modified their authoritative source");}
    }

}
