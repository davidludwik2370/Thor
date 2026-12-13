//! Concrete table identities for tracing shallow copies. Only a nonempty
//! literal with plain keys guarantees storage. Unknown growth, empty headers,
//! and borrowed key bytes require a separate proof.
use super::*;

pub(super) struct Table {
    literal: Ref,
    released: bool,
}

impl Execution<'_, '_> {
    pub(super) fn literal_set(&mut self, at: Ref, ty: Ref, depth: usize) -> Result<Value> {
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
        for k in self.list(at, "elems") {
            self.step(k, depth)?;
            if self.kind(k) != "Literal" || self.s(k).node(k.node).op != kind {
                return Err(self.gap(k, "Vet needs the origin and lifetime of this set key."));
            }
        }
        self.uses_runtime = true;
        let id = self.sets.len();
        self.sets.push(Table {
            literal: at,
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
