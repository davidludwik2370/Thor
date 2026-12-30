//! Concrete table identities for tracing shallow copies. Only a nonempty
//! literal guarantees storage. Tables retain the identities of string
//! owners, even when an operation builds an independent table.
use super::*;

pub(super) struct Table {
    literal: Ref,
    released: bool,
    keys: Option<BTreeMap<String, Option<usize>>>,
}

impl Execution<'_, '_> {
    pub(super) fn literal_set(
        &mut self,
        at: Ref,
        ty: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let [key] = self.list(ty, "args")[..] else {
            return Err(self.gap(at, "The key type of this set is unknown."));
        };
        let kind = if self.r.native_builtin(key, "int") {
            "integer"
        } else if self.r.native_builtin(key, "string") {
            "string"
        } else {
            return Err(self.gap(key, "This set needs a key equality and lifetime proof."));
        };
        if self.read_only
            || self.arenas.ambient.is_some()
            || !self.s(at).thor
            || self.s(at).group(at.node, "elems").is_empty()
        {
            return Err(self.gap(at, "Vet cannot establish the allocation of this set table."));
        }
        let mut keys = (kind == "string").then(BTreeMap::new);
        for k in self.list(at, "elems") {
            if let Some(table) = &mut keys {
                if let Some((text, owner)) = self.string_key(k, frame) {
                    self.step(k, depth)?;
                    if table.insert(text, owner).is_some() {
                        return Err(
                            self.gap(k, "Equal keys need a proof of which owner is retained.")
                        );
                    }
                    continue;
                }
                if table.values().any(Option::is_some) {
                    return Err(self.gap(k, "Unknown key alongside borrowed text."));
                }
                keys = None;
            }
            self.step(k, depth)?;
            if self.kind(k) != "Literal" || self.s(k).node(k.node).op != kind {
                return Err(self.gap(k, "Vet needs the origin and lifetime of this set key."));
            }
        }
        self.uses_runtime = true;
        let id = self.sets.len();
        self.sets.push(Table {
            literal: at,
            keys,
            released: false,
        });
        self.record(at, format!("Allocate set table {}.", id + 1));
        Ok(Value::Set(id))
    }

    pub(super) fn set_lookup(
        &mut self,
        at: Ref,
        key: Ref,
        id: usize,
        depth: usize,
    ) -> Result<Value> {
        self.step(key, depth)?;
        if self.kind(key) != "Literal"
            || !matches!(self.s(key).node(key.node).op.as_str(), "integer" | "string")
        {
            return Err(self.gap(key, "Vet needs the value and lifetime of the lookup key."));
        }
        if self.sets[id].released {
            return Err(Stop::Violation(Event::at(
                self.r,
                at,
                format!("Lookup through a header of released set table {}.", id + 1),
            )));
        }
        if let Some(table) = &self.sets[id].keys {
            let Some(text) = plain(self.text(key)) else {
                return Err(self.gap(key, "Unknown lookup bytes."));
            };
            if let Some(Some(owner)) = table.get(text) {
                if self.texts[*owner].1 {
                    return Err(Stop::Violation(Event::at(
                        self.r,
                        at,
                        format!(
                            "Membership compares borrowed key bytes from released string {}.",
                            owner + 1
                        ),
                    )));
                }
            }
            self.check_key_bytes(at, id)?;
            return Ok(Value::Bool(
                table.contains_key(text) == (self.s(at).node(at.node).op == "in"),
            ));
        }
        // Identical literal spelling is sufficient for equality. Different
        // spellings (escapes, number bases) do not prove inequality.
        for k in self.list(self.sets[id].literal, "elems") {
            self.step(k, depth)?;
            if self.text(k) == self.text(key) {
                return Ok(Value::Bool(self.s(at).node(at.node).op == "in"));
            }
        }
        Err(self.gap(at, "This lookup needs a key equality proof."))
    }

    pub(super) fn release_set(&mut self, at: Ref, id: usize) -> Result<()> {
        if self.sets[id].released {
            return Err(Stop::Violation(Event::at(
                self.r,
                at,
                format!("Set table {} is released a second time. Assignment copies the header and shares the table.",id+1),
            )));
        }
        self.sets[id].released = true;
        self.record(at, format!("Release set table {}.", id + 1));
        Ok(())
    }
}

// Accept only a complete decimal interpolation with no escapes, computed
// arguments, format verbs or nested fields. Other forms retain the lowering gap.
fn plain(text: &str) -> Option<&str> {
    let text = text.strip_prefix('"')?.strip_suffix('"')?;
    (!text.contains(['\\', '"', '\n', '\r'])).then_some(text)
}
pub(super) fn constant_format(raw: &str) -> Option<String> {
    let (before, tail) = plain(raw.strip_prefix('f')?)?.split_once('{')?;
    let (decimal, after) = tail.split_once('}')?;
    if before.contains('}')
        || after.contains(['{', '}'])
        || !decimal.bytes().all(|c| c.is_ascii_digit())
        || decimal.parse::<i32>().ok()?.to_string() != decimal
    {
        return None;
    }
    Some(format!("{before}{decimal}{after}"))
}
impl Execution<'_, '_> {
    pub(super) fn format_owner(&mut self, at: Ref) -> Result<Value> {
        let args = self.list(at, "args");
        if !self.s(at).thor
            || self.read_only
            || self.arenas.ambient.is_some()
            || !matches!(args.as_slice(),[v] if self.kind(*v)=="Literal" && self.s(*v).node(v.node).op=="integer")
        {
            return Err(self.gap(at, "Formatting needs a verified argument and allocator."));
        }
        let text = constant_format(self.text(at))
            .ok_or_else(|| self.gap(at, "Unknown formatted bytes."))?;
        self.uses_runtime = true;
        let id = self.texts.len();
        self.texts.push((text, false));
        self.record(at, format!("Allocate string storage {}.", id + 1));
        Ok(Value::OwnedText(id))
    }

    fn string_key(&self, k: Ref, frame: &Frame) -> Option<(String, Option<usize>)> {
        if self.kind(k) == "Literal" {
            return Some((plain(self.text(k))?.to_owned(), None));
        }
        if self.kind(k) != "Ident" {
            return None;
        }
        let &Value::OwnedText(id) = frame.get(self.text(k))? else {
            return None;
        };
        (!self.texts[id].1).then(|| (self.texts[id].0.clone(), Some(id)))
    }
    fn check_key_bytes(&self, at: Ref, id: usize) -> Result<()> {
        if self.sets[id].released
            || !self.sets[id]
                .keys
                .as_ref()
                .is_some_and(|table| table.values().flatten().all(|&key| !self.texts[key].1))
        {
            return Err(self.gap(at, "This table may still borrow released string bytes."));
        }
        Ok(())
    }
    pub(super) fn edit_set(
        &mut self,
        at: Ref,
        id: usize,
        key: Option<Ref>,
        frame: &Frame,
    ) -> Result<()> {
        if self.read_only || self.sets[id].released || self.sets[id].keys.is_none() {
            return Err(self.gap(at, "Set mutation requires a live table and known keys."));
        }
        if let Some(k) = key {
            self.check_key_bytes(at, id)?;
            let (text, _) = self
                .string_key(k, frame)
                .ok_or_else(|| self.gap(k, "Unknown key bytes at removal."))?;
            self.sets[id].keys.as_mut().unwrap().remove(&text);
        } else {
            self.sets[id].keys.as_mut().unwrap().clear();
        }
        self.record(at, format!("Update the keys in set table {}.", id + 1));
        Ok(())
    }
    pub(super) fn copy_table(
        &mut self,
        at: Ref,
        left: usize,
        right: Option<usize>,
        depth: usize,
    ) -> Result<Value> {
        if self.read_only || self.arenas.ambient.is_some() || !self.s(at).thor {
            return Err(self.gap(at, "Copying keys requires a verified table allocator."));
        }
        for id in [Some(left), right].into_iter().flatten() {
            self.check_key_bytes(at, id)?;
            for _ in 0..self.sets[id].keys.as_ref().unwrap().len() {
                self.step(at, depth)?;
            }
        }
        let mut keys = self.sets[left].keys.clone().unwrap();
        if let Some(id) = right {
            let other = self.sets[id].keys.as_ref().unwrap();
            match self.s(at).node(at.node).op.as_str() {
                "-" => keys.retain(|k, _| !other.contains_key(k)),
                "&" => keys.retain(|k, _| other.contains_key(k)),
                op @ ("|" | "~") => {
                    for (k, owner) in other {
                        if op == "~" && keys.remove(k).is_some() {
                            continue;
                        }
                        if keys
                            .insert(k.clone(), *owner)
                            .is_some_and(|old| old != *owner)
                        {
                            return Err(
                                self.gap(at, "Set union needs a unique origin for equal keys.")
                            );
                        }
                    }
                }
                _ => return Err(self.gap(at, "Unknown set operation.")),
            }
        }
        if keys.is_empty() {
            return Err(self.gap(at, "The result may have no table storage."));
        }
        let id = self.sets.len();
        self.sets.push(Table {
            literal: at,
            keys: Some(keys),
            released: false,
        });
        self.record(
            at,
            format!(
                "Set table {} copies the key references of table {}.",
                id + 1,
                left + 1
            ),
        );
        Ok(Value::Set(id))
    }
}
