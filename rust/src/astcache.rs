//! Disposable, compiler-revisioned SDK syntax cache. It stores the normalized
//! arena directly; raw parser packets remain the portable fallback. No semantic
//! answers, allocator state or project-specific bindings are persisted.
use super::*;
use std::sync::OnceLock;

use crate::frontend::record;

pub(crate) fn revision() -> &'static str {
    static REVISION: OnceLock<String> = OnceLock::new();
    REVISION.get_or_init(|| sha256(concat!(
        include_str!("ast.rs"), include_str!("astcache.rs"), include_str!("frontend_rules.rs"),
        include_str!("nodefields.rs"), include_str!("kind.rs"),
        include_str!("packed.rs"), include_str!("aststorage.rs")
    ).as_bytes()))
}

#[derive(Default)]
struct Writer<'a> {
    bytes: Vec<u8>,
    strings: HashMap<&'a str, usize>,
}
impl<'a> Writer<'a> {
    fn uint(&mut self, mut n: usize) {
        while n >= 128 { self.bytes.push((n as u8) | 128); n >>= 7; }
        self.bytes.push(n as u8);
    }
    fn blob(&mut self, bytes: &[u8]) {
        self.uint(bytes.len()); self.bytes.extend_from_slice(bytes);
    }
    fn text(&mut self, text: &'a str) {
        if let Some(id) = self.strings.get(text).copied() { self.uint(id * 2); }
        else {
            let id = self.strings.len(); self.strings.insert(text, id);
            self.uint(id * 2 + 1); self.blob(text.as_bytes());
        }
    }
    fn span(&mut self, span: Span) { self.uint(span.start); self.uint(span.end); }
    fn value(&mut self, value: &'a Value) {
        match value {
            Value::Null => self.bytes.push(0),
            Value::Bool(false) => self.bytes.push(1),
            Value::Bool(true) => self.bytes.push(2),
            Value::Number(n) => { self.bytes.push(3); self.blob(n.to_string().as_bytes()); }
            Value::String(s) => { self.bytes.push(4); self.text(s); }
            Value::Array(xs) => {
                self.bytes.push(5); self.uint(xs.len());
                for x in xs { self.value(x); }
            }
            Value::Object(xs) => {
                self.bytes.push(6); self.uint(xs.len());
                for (k, v) in xs { self.text(k); self.value(v); }
            }
        }
    }
    fn optional(&mut self, value: &'a Option<Value>) {
        self.uint(usize::from(value.is_some()));
        if let Some(value) = value { self.value(value); }
    }
}

struct Reader<'a> { bytes: &'a [u8], strings: Vec<Arc<str>> }
impl<'a> Reader<'a> {
    fn byte(&mut self) -> Option<u8> {
        let (&byte, rest) = self.bytes.split_first()?; self.bytes = rest; Some(byte)
    }
    fn uint(&mut self) -> Option<usize> {
        let mut n = 0usize;
        for shift in (0..usize::BITS).step_by(7) {
            let byte = self.byte()?;
            let part = usize::from(byte & 127);
            if part > usize::MAX >> shift { return None; }
            n |= part << shift;
            if byte < 128 { return Some(n); }
        }
        None
    }
    fn length(&mut self) -> Option<usize> {
        let n = self.uint()?;
        (n <= self.bytes.len()).then_some(n)
    }
    fn blob(&mut self) -> Option<&'a [u8]> {
        let n = self.length()?;
        let (bytes, rest) = self.bytes.split_at(n); self.bytes = rest; Some(bytes)
    }
    fn text(&mut self) -> Option<Arc<str>> {
        let tag = self.uint()?; let id = tag / 2;
        if tag & 1 == 0 { return self.strings.get(id).cloned(); }
        if id != self.strings.len() { return None; }
        let text: Arc<str> = std::str::from_utf8(self.blob()?).ok()?.into();
        self.strings.push(text.clone()); Some(text)
    }
    fn span(&mut self, raw: &str) -> Option<Span> {
        let span = Span::new(self.uint()?, self.uint()?);
        span.is_valid_for(raw).then_some(span)
    }
    fn id(&mut self, count: usize) -> Option<NodeId> {
        let n = self.uint()?; (n < count).then_some(NodeId(n))
    }
    fn value(&mut self, depth: usize) -> Option<Value> {
        if depth > 128 { return None; }
        Some(match self.byte()? {
            0 => Value::Null, 1 => Value::Bool(false), 2 => Value::Bool(true),
            3 => Value::Number(serde_json::from_slice(self.blob()?).ok()?),
            4 => Value::String(self.text()?.to_string()),
            5 => {
                let n = self.length()?; let mut xs = Vec::with_capacity(n);
                for _ in 0..n { xs.push(self.value(depth + 1)?); } Value::Array(xs)
            }
            6 => {
                let n = self.length()?; let mut xs = serde_json::Map::new();
                for _ in 0..n {
                    let key = self.text()?.to_string(); let value = self.value(depth + 1)?;
                    if xs.insert(key, value).is_some() { return None; }
                }
                Value::Object(xs)
            }
            _ => return None,
        })
    }
    fn optional(&mut self) -> Option<Option<Value>> {
        match self.byte()? { 0 => Some(None), 1 => Some(Some(self.value(0)?)), _ => None }
    }
}

pub(crate) fn write(source: &Source, context: &[u8]) -> Vec<u8> {
    let _phase = crate::profile::span("parser.syntax_encode");
    let mut out = Writer::default();
    out.uint(source.nodes.len());
    for node in &source.nodes {
        out.text(node.kind.as_str()); out.span(node.span);
        out.uint(node.parent.map_or(0, |id| id.0 + 1));
        out.text(&node.op); out.text(source.names.get(node.name));
        out.uint(usize::from(node.mutable)); out.uint(usize::from(node.immutable));
        out.uint(node.roles.iter().count());
        for (name, id) in node.roles.iter() { out.text(name); out.uint(id.0); }
        out.uint(node.spans.iter().count());
        for (name, span) in node.spans.iter() { out.text(name); out.span(*span); }
        out.uint(node.lists.iter().count());
        for (name, ids) in node.lists.iter() {
            out.text(name); out.uint(ids.len()); for id in ids { out.uint(id.0); }
        }
        out.value(&node.data);
    }
    let migration_info = source.migration_identifiers.as_ref().map(|spans| {
        let mut info = source.info.clone();
        info["migration_identifiers"] = serde_json::json!(spans.iter()
            .map(|span| [span.start,span.end]).collect::<Vec<_>>());
        info
    });
    out.value(migration_info.as_ref().unwrap_or(&source.info));
    out.blob(&source.protocol_bytes());
    out.uint(source.protocol_overrides.len());
    for (id, fields) in &source.protocol_overrides {
        out.uint(id.0); out.optional(&fields.roles); out.optional(&fields.lists);
    }
    record::seal([revision().as_bytes(), context, source.raw.as_bytes()], &out.bytes)
}

pub(crate) fn read(path: PathBuf, raw: String, thor: bool, context: &[u8], packet: &[u8]) -> Option<Source> {
    let _phase = crate::profile::span("parser.syntax_decode");
    let payload = record::open([revision().as_bytes(), context, raw.as_bytes()], packet)?;
    let mut input = Reader { bytes: payload, strings: vec![] };
    let count = input.length()?;
    if count == 0 { return None; }
    let mut names = Names::default(); let mut nodes: Vec<Node> = Vec::with_capacity(count);
    let mut fields = storage::FieldsBuilder::default();
    for i in 0..count {
        let kind = Kind::from(input.text()?.as_ref()); let span = input.span(&raw)?;
        let parent = input.uint()?;
        if (i == 0 && parent != 0) || (i > 0 && (parent == 0 || parent > i)) { return None; }
        let parent = parent.checked_sub(1).map(NodeId);
        let op = input.text()?.to_string(); let name = names.intern(&input.text()?);
        let mutable = match input.byte()? { 0 => false, 1 => true, _ => return None };
        let immutable = match input.byte()? { 0 => false, 1 => true, _ => return None };
        let role_count = input.length()?;
        for _ in 0..role_count { fields.roles.push((input.text()?, input.id(count)?)); }
        let span_count = input.length()?;
        for _ in 0..span_count { fields.spans.push((input.text()?, input.span(&raw)?)); }
        let list_count = input.length()?;
        for _ in 0..list_count {
            let name = input.text()?;
            let item_count = input.length()?;
            let start = fields.items.len();
            for _ in 0..item_count { fields.items.push(input.id(count)?); }
            fields.lists.push((name, start..fields.items.len()));
        }
        fields.counts.push([role_count, span_count, list_count]);
        let data = input.value(0)?;
        data.as_object()?;
        let data = NodeData::from_object(data);
        nodes.push(Node { kind, span, parent, children: PackedSlice::default(),
            roles: NodeFields::default(), spans: NodeFields::default(),
            lists: NodeFields::default(), op, name, mutable, immutable, data });
    }
    let info = input.value(0)?;
    if !info.is_object() { return None; }
    let protocol: Arc<[u8]> = input.blob()?.into();
    let n = input.length()?; let mut protocol_overrides = HashMap::with_capacity(n);
    for _ in 0..n {
        let id = input.id(count)?;
        let fields = WireOverrides { roles: input.optional()?, lists: input.optional()? };
        if protocol_overrides.insert(id, fields).is_some() { return None; }
    }
    if !input.bytes.is_empty() { return None; }
    fields.finish(&mut nodes);
    storage::pack_children(&mut nodes);
    let by_span = storage::pack_spans(&nodes);
    Source::finish_packet(path, raw, thor, nodes, names, by_span, info, protocol, protocol_overrides).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn normalized_cache_preserves_protocol_and_rejects_corruption_and_wrong_source() {
        let source = Source::from_frontend("/source.thor".into(), "é 7".into(), serde_json::json!({
            "nodes":[{"kind":"File","start":0,"end":4,"parent":-1},
                {"kind":"Literal","op":"integer","start":3,"end":4,"parent":0}],
            "features":[],"selections":[],"edits":[],"extension":[-2,1.25,"😀",true,null]
        }), true).unwrap();
        let key = b"source identity".to_vec(); let bytes = write(&source, &key);
        let restored = read(source.path.clone(), source.raw.clone(), true, &key, &bytes).unwrap();
        if restored.frontend_info() != source.frontend_info() || restored.text(NodeId(1)) != "7"
            || restored.position(3) != source.position(3) || restored.nodes.len() != source.nodes.len() {
            panic!("normalized cache changed syntax or protocol");
        }
        for end in 0..bytes.len() {
            if read(source.path.clone(), source.raw.clone(), true, &key, &bytes[..end]).is_some() {
                panic!("truncated syntax cache accepted");
            }
        }
        let mut corrupt = bytes.clone(); *corrupt.last_mut().unwrap() ^= 1;
        if read(source.path.clone(), source.raw.clone(), true, &key, &corrupt).is_some()
            || read(source.path.clone(), source.raw.clone(), true, b"other", &bytes).is_some()
            || read(source.path.clone(), "é 8".into(), true, &key, &bytes).is_some() {
            panic!("changed syntax cache accepted");
        }
        // Structural validation is independent of the checksum.
        let mut invalid = vec![255; 40];
        let mut input = Reader { bytes: &invalid, strings: vec![] };
        if input.uint().is_some() { panic!("overflowing cache integer accepted"); }
        invalid = vec![5,255,255,255,255,255,255,255,255,255,127];
        let mut input = Reader { bytes: &invalid, strings: vec![] };
        if input.value(0).is_some() { panic!("unbounded cache allocation accepted"); }
    }

    #[test]
    fn all_derived_fields_round_trip_with_equal_spans_and_duplicate_operands() {
        let raw = "α\nx";
        let path = PathBuf::from("/input.thor");
        let packet = serde_json::json!({
            "nodes":[
                {"kind":"File","start":0,"end":4,"parent":-1},
                {"kind":"Call","start":0,"end":4,"parent":0,
                 "roles":{"callee":[0,2]},"lists":{"args":[[3,4],[0,2],[3,4]]}},
                {"kind":"Ident","start":0,"end":2,"name":"α","parent":1},
                {"kind":"Paren","start":3,"end":4,"parent":1,"roles":{"expr":[3,4]}},
                {"kind":"Ident","start":3,"end":4,"parent":3,"name":"x","mutable":true}],
            "features":[{"kind":"Run","start":0,"end":4}],
            "comments":[[0,2]],"edits":[{"start":0,"end":2,"text":""},{"start":3,"end":3,"text":"λ"}],
            "selections":[{"start":0,"end":4,"wildcard":false,"package_name":"_",
                "path":"p","names":["α","x"],"positions":[{"offset":0},{"offset":3}]}],
            "custom":{"array":[null,-99,true,false,"α","α",0.5]}
        });
        let source = Source::from_frontend(path.clone(), raw.into(), packet, true).unwrap();
        let bytes = write(&source, b"request");
        let cached = read(path, raw.into(), true, b"request", &bytes).unwrap();
        let expected = source.frontend_info();
        for src in [&source, &cached] {
            let actual = src.frontend_info();
            let operands = src.group(NodeId(1), "args");
            let child = src.role(NodeId(3), "expr");
            let resolved = src.role(NodeId(1), "expr");
            if actual != expected || src.prefix != source.prefix || src.excluded
                || operands != [NodeId(3), NodeId(2), NodeId(3)] || child != Some(NodeId(4))
                || resolved != Some(NodeId(3)) || !src.nodes[4].mutable
                || src.nodes[1].children.iter().copied().collect::<Vec<_>>() != [NodeId(2),NodeId(3)]
                || src.comments != [Span::new(0, 2)] || src.edits.len() != 2
                || src.edits[1].text != "λ" || src.edits[1].span != Span::new(3,3)
                || src.selections[0].names != ["α","x"] || src.position(3) != (2,1)
            {
                panic!("syntax occurrence, metadata or selection lost on decoding");
            }
        }
    }

    #[test]
    fn malformed_columns_fail_on_both_packet_paths() {
        use serde_json::json;
        let valid = json!({"nodes":[{"kind":"File","parent":-1,"start":0,"end":3}],
            "comments":[],"edits":[],"features":[],"selections":[]});
        for (key, bad) in [
            ("comments",json!([[1,2]])), ("comments",json!([[0,2],null])),
            ("do_tokens",json!([[0,2,3]])), ("immutables",json!([[2,1]])),
            ("optional_semicolons",json!([[0,4]])), ("selection_tags",json!([[0,-1]])),
            ("ro_parameters",json!([[1,0,2]])), ("mut_parameters",json!([[0,1,2]])),
            ("scoped",json!([[2,3,2]])), ("declaration_separators",json!([[0,2]])),
            ("auto_parameters",json!([[0,2,null]])),
            ("edits",json!([{"start":0,"end":2}])), ("edits",json!({"start":0})),
            ("edits",json!([{"start":0,"end":4,"text":"a"}])),
            ("selections",json!([{}])), ("selections",json!(false)),
            ("selections",json!([{"start":0,"end":3,"package_name":"","path":"p","wildcard":false,
                "names":["a"],"positions":[{"offset":1}]}])),
        ] {
            let mut packet = valid.clone();
            packet[key] = bad.clone();
            let parsed = Source::from_frontend("/a.thor".into(), "éa".into(), packet, true);
            if parsed.is_ok() { panic!("cold path accepted malformed {key}"); }
            let mut source = Source::from_frontend("/a.thor".into(), "éa".into(), valid.clone(), true).unwrap();
            Arc::get_mut(&mut source.syntax).unwrap().info[key] = bad;
            let bytes = write(&source,b"context");
            let cached = read(source.path.clone(),source.raw.clone(),true,b"context",&bytes);
            if cached.is_some() { panic!("warm path accepted malformed {key}"); }
        }
    }

    #[test]
    fn missing_middle_operand_is_not_compacted_away() {
        let parsed = Source::from_frontend("/call.thor".into(), "abc".into(), serde_json::json!({
            "nodes":[{"kind":"File","parent":-1,"start":0,"end":3},
                {"kind":"Call","parent":0,"start":0,"end":3,"lists":{"args":[[0,1],[1,2],[2,3]]}},
                {"kind":"Ident","parent":1,"start":0,"end":1},
                {"kind":"Ident","parent":1,"start":2,"end":3}]
        }), true);
        let error = parsed.unwrap_err().to_string();
        if !error.contains("args at 1..2") { panic!("imprecise error: {error}"); }
    }

    #[test]
    fn malformed_operand_lists_never_shorten_a_call() {
        use serde_json::json;
        for bad in [json!(false), json!(null), json!([[0,1],null,[0,1]]), json!([[-1,-1]]),
                    json!([[0]]), json!([[0,1,2]]), json!([[0,"1"]])] {
            let packet = json!({"nodes":[
                {"kind":"File","parent":-1,"start":0,"end":3},
                {"kind":"Call","parent":0,"start":0,"end":3,"lists":{"args":bad}},
                {"kind":"Ident","parent":1,"start":0,"end":1}]});
            let parsed = Source::from_frontend("/call.thor".into(),"abc".into(),packet,true);
            if !parsed.unwrap_err().to_string().contains("args") { panic!("missing argument list name"); }
        }
    }

    #[test]
    fn dictionary_and_lengths_cross_varint_boundaries() {
        let mut words: Vec<_> = (0..140).map(|i| format!("λ{i}")).collect();
        words.push("θ".repeat(128));
        let mut out = Writer::default();
        for s in words.iter().chain(words.iter().rev()) { out.text(s); }
        let mut input = Reader { bytes: &out.bytes, strings: vec![] };
        for s in words.iter().chain(words.iter().rev()) {
            let decoded = input.text().unwrap();
            if decoded.as_ref() != s { panic!("wrong interned text"); }
        }
        if !input.bytes.is_empty() || input.strings.len() != words.len() { panic!("extra fields"); }
    }
}
