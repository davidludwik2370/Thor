//! Compact storage for homogeneous, statically initialized tables. Only
//! literal strings qualify. Never infer a particular row's length or bytes.
use super::*;

impl Analysis<'_, '_> {
    pub(super) fn text_table(
        &mut self,
        state: &mut State,
        at: Ref,
        ty: &Type,
        rows: &[Ref],
    ) -> Option<Value> {
        let Type::Slice(row) = base(ty) else {
            return None;
        };
        if rows.len() < 8
            || !matches!(base(row), Type::Struct(def) if self.r.sources[def.file].node(def.node).op!="raw_union")
        {
            return None;
        }
        let layout = if let Some(layout) = self.summaries.text_tables.get(&at) {
            layout.clone()?
        } else {
            let src = &self.r.sources[at.file];
            let parent = src.node(at.node).parent?;
            let [name] = src.group(parent, "names") else {
                return None;
            };
            if src.node(parent).kind != "Declaration"
                || !self
                    .r
                    .symbol(Ref { node: *name, ..at })
                    .is_some_and(|i| self.r.symbols[i].constant && !self.r.symbols[i].immutable)
            {
                return None;
            }
            let fields = self.r.shared_record_fields(row);
            let layout = (!fields.is_empty()
                && fields.len() <= 64
                && fields.iter().all(|(name, ty)| {
                    name != "_"
                        && (matches!(base(ty),Type::String{name,..} if name == "string")
                            || matches!(base(ty), Type::Enum(_)))
                })
                && rows.len() <= MAX_STEPS / (1 + fields.len())
                && rows.iter().all(|r| {
                    let src = &self.r.sources[r.file];
                    let elems = src.group(r.node, "elems");
                    src.node(r.node).kind == "Compound"
                        && src.role(r.node, "type").is_none()
                        && elems.len() == fields.len()
                        && elems.iter().zip(fields.iter()).all(|(&n, (_, t))| {
                            let lit = src.node(n);
                            if matches!(base(t), Type::Enum(_)) {
                                lit.kind == "ImplicitSelector"
                            } else {
                                lit.kind == "Literal" && lit.op == "string"
                            }
                        })
                }))
            .then(|| {
                fields
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect::<Vec<_>>()
            });
            self.summaries.text_tables.insert(at, layout.clone());
            layout?
        };
        let mut row = Value::default();
        for (name, lit) in layout.into_iter().zip(self.group(rows[0], "elems")) {
            if self.kind(lit) != "Literal" {
                continue;
            }
            let id = self.object(state, 0, lit, 3, Storage::Static, Value::default());
            row.fields
                .insert(Key::Field(name), Value::reference(Place::root(id)));
        }
        let mut table = Value::default();
        table.fields.insert(Key::Item(None), row);
        let id = self.object(state, 0, at, 2, Storage::Static, table);
        crate::profile::count("lifetime.literal_tables", 1);
        Some(Value::reference(Place::root(id)))
    }
}
