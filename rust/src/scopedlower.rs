//! Defer by address: cleanup reads the final owner, including a resized header.
use super::*;

impl Lower<'_, '_> {
    pub(super) fn scoped_declaration(
        &mut self,
        id: NodeId,
        code: Code,
        captures: Vec<Code>,
    ) -> Result<Code> {
        let names = crate::scoped::names(self.source, id);
        if names.is_empty() || self.querying != 0 {
            return Ok(code);
        }
        let module = self.module("scoped");
        let mut parts = captures;
        parts.push(code);
        for name in names {
            let allocator = crate::local_plan::allocator(&self.prefix, name.0);
            parts.push(self.g(
                crate::local_plan::release(&module, self.source.text(name), &allocator),
                name,
            ));
        }
        Ok(Code::concat(parts))
    }

    pub(super) fn scoped_captures(
        &mut self,
        id: NodeId,
    ) -> Result<(Vec<Code>, Vec<(NodeId, Option<Vec<String>>)>)> {
        if self.querying != 0 {
            return Ok((vec![], vec![]));
        }
        let names = crate::scoped::names(self.source, id);
        let mut parts = vec![];
        let mut pending = vec![];
        let locals = self.source.group(id, "names");
        let values = self.source.group(id, "values");
        let mixed = if values.len() > 1 && values.len() < locals.len() {
            let refs: Vec<_> = values.iter().map(|&node| self.reference(node)).collect();
            let widths = self.resolver.mixed_widths(&refs, locals.len(), &Default::default())
                .ok_or_else(|| Error::at(self.source, self.source.node(id).span, crate::scoped::MIXED_ERROR))?;
            Some(crate::scoped::mixed_slots(&refs, &widths))
        } else { None };
        let mut marked = names.into_iter().peekable();
        for (index, &name) in locals.iter().enumerate() {
            if marked.peek() != Some(&name) {
                continue;
            }
            marked.next();
            let allocator = crate::local_plan::allocator(&self.prefix, name.0);
            // Capture in place. One allocator argument may feed several
            // owners, even when other expressions surround the call.
            let origin = match &mixed {
                Some(slots) => slots.get(index).copied(),
                None if values.len() == 1 => Some((self.reference(values[0]), index)),
                None => values.get(index).map(|&node| (self.reference(node), 0)),
            };
            let (value, result_index) = origin.ok_or_else(||
                Error::at(self.source, self.source.node(name).span, crate::scoped::MIXED_ERROR))?;
            let branches = crate::scoped::initializations(self.resolver, value, result_index);
            let typ = self.typ(name);
            let arguments = if crate::scoped::stores_allocator(&typ) {
                vec![]
            } else {
                branches
                    .into_iter()
                    .map(|branch| crate::scoped::allocator_argument(self.resolver, branch))
                    .collect::<Vec<_>>()
            };
            if arguments.iter().any(Option::is_some) && arguments.iter().any(Option::is_none) {
                return Err(Error::at(self.source,self.source.node(name).span,"Scoped pointer/slice/string branches must all specify an explicit allocator when any branch does; pass allocator explicitly on each allocating branch, or use explicit defer cleanup."));
            }
            for arg in arguments.into_iter().flatten() {
                pending.push((arg.node, allocator.clone()));
            }
            parts.push(self.g(
                crate::local_plan::setup(&allocator),
                name,
            ));
        }
        // Commit only after validating every binding. Several owners may
        // share an argument. Reverse restoration must undo each push.
        let mut replacements = Vec::with_capacity(pending.len());
        for (arg, allocator) in pending {
            let previous = self.scoped_arguments.get(&arg).cloned();
            self.scoped_arguments.entry(arg).or_default().push(allocator);
            replacements.push((arg, previous));
        }
        Ok((parts, replacements))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ast::Source, semantics::Resolver};
    use serde_json::json;

    #[test]
    fn declined_capture_plan_leaves_outer_frame_intact_on_retry() {
        // The first owner has a valid explicit allocator. Validation of the
        // second one fails *after* discovery of the first capture.
        let text = "a~, b~ := f(allocator=z), p ? f(allocator=z) : x";
        let packet = json!({
            "scoped":[[0,1,2],[4,5,6]], "features":[], "edits":[], "selections":[],
            "nodes":[
                {"kind":"File","start":0,"end":48,"parent":-1},
                {"kind":"Declaration","start":0,"end":48,"parent":0,
                 "lists":{"names":[[0,1],[4,5]],"values":[[10,24],[26,48]]}},
                {"kind":"Ident","start":0,"end":1,"name":"a","parent":1},
                {"kind":"Ident","start":4,"end":5,"name":"b","parent":1},
                {"kind":"Call","start":10,"end":24,"parent":1,"roles":{"callee":[10,11]},"lists":{"args":[[12,23]]}},
                {"kind":"Ident","start":10,"end":11,"name":"f","parent":4},
                {"kind":"FieldValue","start":12,"end":23,"parent":4,"roles":{"field":[12,21],"value":[22,23]}},
                {"kind":"Ident","start":12,"end":21,"name":"allocator","parent":6},
                {"kind":"Ident","start":22,"end":23,"name":"z","parent":6},
                {"kind":"Ternary","start":26,"end":48,"parent":1,"roles":{"cond":[26,27],"x":[30,44],"y":[47,48]}},
                {"kind":"Ident","start":26,"end":27,"name":"p","parent":9},
                {"kind":"Call","start":30,"end":44,"parent":9,"roles":{"callee":[30,31]},"lists":{"args":[[32,43]]}},
                {"kind":"Ident","start":30,"end":31,"name":"f","parent":11},
                {"kind":"FieldValue","start":32,"end":43,"parent":11,"roles":{"field":[32,41],"value":[42,43]}},
                {"kind":"Ident","start":32,"end":41,"name":"allocator","parent":13},
                {"kind":"Ident","start":42,"end":43,"name":"z","parent":13},
                {"kind":"Ident","start":47,"end":48,"name":"x","parent":9}
            ]
        });
        let source = Source::from_frontend("/example.thor".into(), text.into(), packet, true).unwrap();
        let sources = [source];
        let mut resolver = Resolver::new(&sources);
        let mut lower = Lower::unprepared(0, &mut resolver, None);
        lower.scoped_arguments.insert(NodeId(8), vec!["outer".into()]);
        let before = lower.scoped_arguments.clone();
        for _ in 0..2 {
            let err = lower.render(NodeId(1), None, false).err().expect("mixed branches");
            assert!(err.to_string().contains("explicit allocator"), "{err}");
            assert_eq!(lower.scoped_arguments, before);
            assert!(lower.scoped_declaration_busy.is_empty());
        }
    }
}
