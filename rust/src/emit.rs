//! Structured emission: flatten once; no marker strings, regexes, or source rescanning.
use crate::ast::{NodeId, Span};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::HashSet, path::Path, rc::Rc};

#[path = "print_plan.rs"]
mod print_plan;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Origin {
    pub file: String,
    pub span: Span,
    pub kind: String,
    pub exact: bool,
}
#[derive(Clone, Debug)]
enum Fragment {
    Text(String, Origin),
    Concat(Vec<Code>),
    Expansion(Code, Origin),
    Region(Code, Origin),
    Annotation(Code, String),
    Witness(Code, NodeId, &'static str),
}
#[derive(Clone, Debug)]
pub struct Code(Rc<Fragment>);
impl Code {
    pub fn generated(text: impl Into<String>, path: &Path, span: Span, kind: &str) -> Self {
        Self(Rc::new(Fragment::Text(
            text.into(),
            Origin {
                file: path.to_string_lossy().into_owned(),
                span,
                kind: kind.into(),
                exact: false,
            },
        )))
    }
    pub fn source(text: &str, path: &Path, span: Span) -> Self {
        Self(Rc::new(Fragment::Text(
            text.into(),
            Origin {
                file: path.to_string_lossy().into_owned(),
                span,
                kind: "source".into(),
                exact: true,
            },
        )))
    }
    pub fn concat(parts: impl IntoIterator<Item = Code>) -> Self {
        Self(Rc::new(Fragment::Concat(parts.into_iter().collect())))
    }
    pub fn expansion(self, path: &Path, span: Span) -> Self {
        Self(Rc::new(Fragment::Expansion(
            self,
            Origin {
                file: path.to_string_lossy().into_owned(),
                span,
                kind: "expression".into(),
                exact: false,
            },
        )))
    }
    pub fn annotated(self, kind: &str) -> Self {
        Self(Rc::new(Fragment::Annotation(self, kind.into())))
    }
    pub(crate) fn witness(self, id: NodeId, rule: &'static str) -> Self {
        Self(Rc::new(Fragment::Witness(self, id, rule)))
    }
    pub fn at_use(&self, path: &Path, span: Span) -> Self {
        match self.0.as_ref() {
            Fragment::Text(text, origin) if !origin.exact => {
                Self::generated(text.clone(), path, span, &origin.kind)
            }
            _ => self.clone(),
        }
    }
    pub fn region(self, path: &Path, span: Span, kind: &str) -> Self {
        Self(Rc::new(Fragment::Region(
            self,
            Origin {
                file: path.to_string_lossy().into_owned(),
                span,
                kind: kind.into(),
                exact: false,
            },
        )))
    }
    pub fn finish(&self) -> Emitted {
        let mut out = Emitted::default();
        self.append(&mut out);
        out
    }
    fn append(&self, out: &mut Emitted) {
        match self.0.as_ref() {
            Fragment::Text(text, origin) => {
                if text.is_empty() {
                    return;
                }
                let start = out.text.len();
                out.text.push_str(text);
                if matches!(
                    origin.kind.as_str(),
                    "expression-helper" | "debug-capture" | "source-call-target"
                ) || origin.kind.starts_with("pure-procedure|")
                {
                    out.regions.push((start, out.text.len(), origin.clone()));
                }
                if let Some(last) = out.segments.last_mut() {
                    if origin.exact
                        && last.origin.exact
                        && last.end == start
                        && last.origin.file == origin.file
                        && last.origin.span.end == origin.span.start
                        && last.origin.kind == origin.kind
                    {
                        last.end = out.text.len();
                        last.origin.span.end = origin.span.end;
                        return;
                    }
                }
                out.segments.push(Segment {
                    start,
                    end: out.text.len(),
                    origin: origin.clone(),
                });
            }
            Fragment::Concat(parts) => {
                for part in parts {
                    part.append(out);
                }
            }
            Fragment::Witness(code, node, rule) => {
                // Record only fragments actually flattened into the final file.
                // A speculative render can be discarded, reordered or repeated.
                let start = out.text.len();
                // Some rewrites (e.g. a switch result) re-enter render for
                // the same node. This is one open site, not two evaluations.
                // Keep distinct occurrences even if their origins coincide.
                if out.witnesses.last().is_some_and(|w| {
                    w.node == *node && w.rule == *rule && w.target.start == start && w.next == 0
                }) {
                    code.append(out);
                    return;
                }
                let i = out.witnesses.len();
                out.witnesses.push(Witness {
                    node: *node,
                    rule,
                    target: Span::new(start, start),
                    next: 0,
                });
                code.append(out);
                out.witnesses[i].target.end = out.text.len();
                out.witnesses[i].next = out.witnesses.len();
            }
            Fragment::Annotation(code, kind) => {
                let first = out.segments.len();
                code.append(out);
                for segment in &mut out.segments[first..] {
                    if segment.origin.kind == "generated" {
                        segment.origin.kind = kind.clone();
                    }
                }
            }
            Fragment::Region(code, origin) => {
                let start = out.text.len();
                let first = out.segments.len();
                code.append(out);
                for segment in &mut out.segments[first..] {
                    if segment.origin.kind == "generated" {
                        segment.origin.kind =
                            origin.kind.split('|').next().unwrap_or_default().into();
                    }
                }
                if out.text.len() > start {
                    out.regions.push((start, out.text.len(), origin.clone()));
                }
            }
            Fragment::Expansion(code, origin) => {
                let start = out.text.len();
                code.append(out);
                let identity = out.segments.last().is_some_and(|last| {
                    last.origin.exact
                        && last.start <= start
                        && last.end >= out.text.len()
                        && last.origin.file == origin.file
                        && last.origin.span.start + start - last.start == origin.span.start
                        && origin.span.len() == out.text.len() - start
                });
                if !identity {
                    out.expansions.push((start, out.text.len(), origin.clone()));
                }
            }
        }
    }
}
#[derive(Clone, Debug)]
pub struct Segment {
    pub start: usize,
    pub end: usize,
    pub origin: Origin,
}
#[derive(Clone, Debug)]
pub(crate) struct Witness {
    pub node: NodeId,
    pub rule: &'static str,
    pub target: Span,
    // Exclusive end of this subtree in preorder.
    pub next: usize,
}
#[derive(Clone, Debug, Default)]
pub struct Emitted {
    pub(crate) witnesses: Vec<Witness>,
    pub text: String,
    pub segments: Vec<Segment>,
    pub expansions: Vec<(usize, usize, Origin)>,
    pub regions: Vec<(usize, usize, Origin)>,
}
impl Emitted {
    pub fn lookup(&self, offset: usize, length: usize) -> Option<Origin> {
        if offset > self.text.len() {
            return None;
        }
        let index = self
            .segments
            .partition_point(|s| s.start <= offset)
            .saturating_sub(1);
        let segment = self.segments.get(index)?;
        let mut origin = segment.origin.clone();
        if origin.exact {
            origin.span.start += offset
                .saturating_sub(segment.start)
                .min(segment.end - segment.start);
            origin.span.end = origin
                .span
                .end
                .min(origin.span.start.saturating_add(length.max(1)));
        }
        Some(origin)
    }
    /// Version 1 wire format is shared with Python/TLS/debugger consumers.
    pub fn map_json(&self, generated: &Path, sources: &[(String, String)]) -> Value {
        let segments: Vec<_> = self
            .segments
            .iter()
            .map(|s| {
                json!([
                    s.start,
                    s.end,
                    s.origin.file,
                    s.origin.span.start,
                    s.origin.span.end,
                    s.origin.kind,
                    s.origin.exact
                ])
            })
            .collect();
        let expansions: Vec<_> = self
            .expansions
            .iter()
            .map(|(a, b, o)| json!([a, b, o.file, o.span.start, o.span.end]))
            .collect();
        let referenced: HashSet<_> = self
            .segments
            .iter()
            .map(|s| &s.origin.file)
            .chain(
                self.expansions
                    .iter()
                    .chain(&self.regions)
                    .map(|(_, _, o)| &o.file),
            )
            .collect();
        let sources: serde_json::Map<_, _> = sources
            .iter()
            .filter(|(path, _)| referenced.contains(path))
            .map(|(p, s)| (p.clone(), Value::String(s.clone())))
            .collect();
        let regions: Vec<_> = self
            .regions
            .iter()
            .map(|(start, end, origin)| {
                let mut parts = origin.kind.split('|');
                let kind = parts.next().unwrap_or_default();
                let mut row = vec![
                    json!(start),
                    json!(end),
                    json!(kind),
                    json!(origin.file),
                    json!(origin.span.start),
                    json!(origin.span.end),
                ];
                if kind == "pure-procedure" {
                    row.extend(parts.map(|part| json!(part)));
                }
                Value::Array(row)
            })
            .collect();
        json!({"version":1,"encoding":"utf-8","generated":generated,"sources":sources,
            "segments":segments,"expansions":expansions,"regions":regions})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nested_debug_regions_preserve_capture_spans_and_checked_identity() {
        let path = Path::new("/original.thor");
        let body = Code::concat([
            Code::generated("helper(", path, Span::new(0, 9), "support"),
            Code::source("value", path, Span::new(2, 7)).region(
                path,
                Span::new(2, 7),
                "debug-capture",
            ),
            Code::generated(")", path, Span::new(0, 9), "support"),
        ])
        .region(path, Span::new(0, 9), "expression-helper")
        .region(path, Span::new(0, 9), "pure-procedure|work|checked_work");
        let emitted = body.finish();
        let packet = emitted.map_json(Path::new("/generated.odin"), &[]);
        assert_eq!(emitted.text, "helper(value)");
        assert_eq!(emitted.lookup(8, 1).unwrap().span, Span::new(3, 4));
        assert_eq!(
            packet["regions"],
            json!([
                [7, 12, "debug-capture", "/original.thor", 2, 7],
                [0, 13, "expression-helper", "/original.thor", 0, 9],
                [
                    0,
                    13,
                    "pure-procedure",
                    "/original.thor",
                    0,
                    9,
                    "work",
                    "checked_work"
                ],
            ])
        );
    }
    #[test]
    fn fragments_map_reordered_and_repeated_unicode() {
        let path = Path::new("/source.thor");
        let a = Code::source("😀", path, Span::new(2, 6));
        let b = Code::generated("helper(", path, Span::new(0, 8), "helper");
        let code = Code::concat([
            b,
            a.clone(),
            Code::generated(",", path, Span::new(0, 8), "helper"),
            a,
        ]);
        let output = code.expansion(path, Span::new(0, 8)).finish();
        assert_eq!(output.text, "helper(😀,😀");
        assert_eq!(output.lookup(12, 4).unwrap().span, Span::new(2, 6));
        assert_eq!(output.expansions.len(), 1);
        let mut cursor = 0;
        for segment in &output.segments {
            assert_eq!(segment.start, cursor);
            cursor = segment.end;
        }
        assert_eq!(cursor, output.text.len());
    }
    #[test]
    fn exact_chunks_merge_and_identity_is_not_expansion() {
        let path = Path::new("a");
        let doc = Code::concat([
            Code::source("ab", path, Span::new(0, 2)),
            Code::source("cd", path, Span::new(2, 4)),
        ]);
        let emitted = doc.expansion(path, Span::new(0, 4)).finish();
        assert_eq!(emitted.segments.len(), 1);
        assert!(emitted.expansions.is_empty());
        assert_eq!(emitted.lookup(3, 4).unwrap().span, Span::new(3, 4));
    }
}
#[derive(Clone, Debug)]
pub struct MappedEdit {
    pub span: Span,
    pub text: String,
    pub origin: Origin,
}
impl Emitted {
    pub fn rewrite(&self, changes: &[MappedEdit]) -> Result<Self, String> {
        let mut edits = changes.iter().collect::<Vec<_>>();
        edits.sort_by_key(|edit| (edit.span.start, edit.span.end));
        let mut timeline = Vec::with_capacity(edits.len());
        let mut output = Self::default();
        let mut cursor = 0;
        let copy = |start: usize, end: usize, out: &mut Self| {
            let first = out.text.len();
            out.text.push_str(&self.text[start..end]);
            let skip = self.segments.partition_point(|s| s.end <= start);
            for segment in &self.segments[skip..] {
                if segment.start >= end {
                    break;
                }
                let low = segment.start.max(start);
                let high = segment.end.min(end);
                if low >= high {
                    continue;
                }
                let mut origin = segment.origin.clone();
                if origin.exact {
                    origin.span.start += low - segment.start;
                    origin.span.end = origin.span.start + (high - low);
                }
                out.segments.push(Segment {
                    start: first + low - start,
                    end: first + high - start,
                    origin,
                });
            }
        };
        for edit in &edits {
            if edit.span.start < cursor
                || edit.span.end < edit.span.start
                || edit.span.end > self.text.len()
                || !self.text.is_char_boundary(edit.span.start)
                || !self.text.is_char_boundary(edit.span.end)
            {
                return Err("Overlapping or invalid generated-source edits".into());
            }
            copy(cursor, edit.span.start, &mut output);
            let start = output.text.len();
            output.text.push_str(&edit.text);
            timeline.push((edit.span, Span::new(start, output.text.len())));
            if !edit.text.is_empty() {
                output.segments.push(Segment {
                    start,
                    end: output.text.len(),
                    origin: edit.origin.clone(),
                });
            }
            cursor = edit.span.end;
        }
        copy(cursor, self.text.len(), &mut output);
        let regions = |rows: &[(usize, usize, Origin)]| {
            rows.iter()
                .map(|(a, b, origin)| {
                    let span = print_plan::remap(&timeline, Span::new(*a, *b));
                    (span.start, span.end, origin.clone())
                })
                .collect()
        };
        output.expansions = regions(&self.expansions);
        output.regions = regions(&self.regions);
        output.witnesses = self.witnesses.clone();
        for item in &mut output.witnesses {
            item.target = print_plan::remap(&timeline, item.target);
        }
        Ok(output)
    }
}

#[cfg(test)]
mod rewrite_tests {
    use super::*;
    #[test]
    fn rewrite_keeps_unicode_source_spans_and_shifts_nested_regions() {
        let path = Path::new("/source.thor");
        let emitted = Code::source("ab😀cd", path, Span::new(0, 8))
            .witness(NodeId(1), "tail")
            .region(path, Span::new(0, 8), "expression-helper")
            .expansion(path, Span::new(0, 8))
            .finish();
        let origin = Origin {
            file: "/source.thor".into(),
            span: Span::new(1, 2),
            kind: "unused-local".into(),
            exact: false,
        };
        let edits = vec![
            MappedEdit {
                span: Span::new(0, 0),
                text: "{\n".into(),
                origin: origin.clone(),
            },
            MappedEdit {
                span: Span::new(2, 6),
                text: "x".into(),
                origin: origin.clone(),
            },
            MappedEdit {
                span: Span::new(8, 8),
                text: "\n}".into(),
                origin,
            },
        ];
        let result = emitted.rewrite(&edits).unwrap();
        assert_eq!(result.text, "{\nabxcd\n}");
        assert_eq!(result.lookup(5, 1).unwrap().span, Span::new(6, 7));
        assert_eq!(result.regions[0].0, 2);
        assert_eq!(result.regions[0].1, 7);
        assert_eq!(result.witnesses[0].target, Span::new(2, 7));
    }

    #[test]
    fn reentrant_render_preserves_the_outer_tree_and_repeated_uses() {
        let plain = Code::source("x", Path::new("f.thor"), Span::new(0, 1));
        let once = plain.witness(NodeId(1), "tail");
        let twice = once.clone().annotated("Return").witness(NodeId(1), "tail");
        let tree = Code::concat([twice, once])
            .witness(NodeId(0), "fn")
            .finish();
        let positions: Vec<_> = tree.witnesses.iter().map(|w| (w.target, w.next)).collect();
        assert_eq!(tree.text, "xx");
        assert_eq!(
            positions,
            [
                (Span::new(0, 2), 3),
                (Span::new(0, 1), 2),
                (Span::new(1, 2), 3),
            ]
        );
    }
    #[test]
    fn rewrite_rejects_overlaps_and_utf8_splits() {
        let path = Path::new("/source.thor");
        let emitted = Code::source("😀", path, Span::new(0, 4)).finish();
        let origin = Origin {
            file: "/source.thor".into(),
            span: Span::new(0, 4),
            kind: "generated".into(),
            exact: false,
        };
        let split = emitted.rewrite(&[MappedEdit {
            span: Span::new(1, 2),
            text: "x".into(),
            origin: origin.clone(),
        }]);
        assert!(split.is_err());
        let overlap = emitted.rewrite(&[
            MappedEdit {
                span: Span::new(0, 4),
                text: "x".into(),
                origin: origin.clone(),
            },
            MappedEdit {
                span: Span::new(0, 4),
                text: "y".into(),
                origin,
            },
        ]);
        assert!(overlap.is_err());
    }

    fn change(a: usize, b: usize, text: &str) -> MappedEdit {
        MappedEdit {
            span: Span::new(a, b),
            text: text.into(),
            origin: Origin {
                file: "helper.thor".into(),
                span: Span::new(4, 6),
                kind: "support".into(),
                exact: false,
            },
        }
    }

    #[test]
    fn rewrite_clips_nested_regions_and_preserves_empty_witnesses() {
        let file = Path::new("a.thor");
        let source = |s, a, b| Code::source(s, file, Span::new(a, b));
        let tree = Code::concat([
            source("ab", 0, 2),
            source("", 2, 2).witness(NodeId(1), "empty"),
            source("😀", 2, 6)
                .witness(NodeId(2), "child")
                .region(file, Span::new(2, 6), "debug-capture")
                .expansion(Path::new("use.thor"), Span::new(0, 1)),
            source("cd", 6, 8),
        ])
        .witness(NodeId(0), "outer")
        .finish();
        let inserted = tree
            .rewrite(&[
                change(2, 6, "x"),
                change(2, 2, "1"),
                change(2, 2, "β"),
                change(6, 6, "!"),
            ])
            .unwrap();
        assert_eq!(inserted.text, "ab1βx!cd");
        assert_eq!(inserted.witnesses[1].target, Span::new(5, 5));
        assert_eq!(inserted.witnesses[2].target, Span::new(5, 6));
        for text in ["", "x", "λ", "😀β😀"] {
            let rewritten = tree.rewrite(&[change(1, 7, text)]).unwrap();
            let end = 1 + text.len();
            for row in rewritten.regions.iter().chain(&rewritten.expansions) {
                assert_eq!((row.0, row.1), (1, end));
            }
            assert_eq!(rewritten.witnesses[0].target, Span::new(0, end + 1));
            assert_eq!(rewritten.witnesses[0].next, 3);
            assert_eq!(rewritten.witnesses[1].target, Span::new(1, 1));
            assert_eq!(rewritten.witnesses[2].target, Span::new(1, end));
            assert_eq!(
                rewritten.lookup(end, usize::MAX).unwrap().span,
                Span::new(7, 8)
            );
            assert_eq!(rewritten.lookup(end + 1, 0).unwrap().span, Span::new(8, 8));
            assert!(rewritten.lookup(end + 2, 0).is_none());
        }
    }

    #[test]
    fn map_includes_sources_referenced_only_by_outer_annotations() {
        let tree = Code::source("x", Path::new("a"), Span::new(0, 1))
            .region(Path::new("b"), Span::new(0, 2), "pure-procedure|fn")
            .expansion(Path::new("c"), Span::new(0, 3))
            .finish();
        let sources = ["a", "bb", "ccc", "dddd"].map(|s| (s[..1].to_owned(), s.to_owned()));
        let map = tree.map_json(Path::new("main.odin"), &sources);
        assert_eq!(map["sources"], json!({"a":"a", "b":"bb", "c":"ccc"}));
        assert_eq!(
            map["regions"],
            json!([[0, 1, "pure-procedure", "b", 0, 2, "fn"]])
        );
        assert_eq!(map["expansions"], json!([[0, 1, "c", 0, 3]]));
    }

    #[test]
    fn remap_matches_byte_provenance_for_every_interval_and_pair_of_edits() {
        // Independent oracle. Each output byte remembers the input interval
        // that produced it. A deletion is a zero-width contribution.
        let mut count = 0;
        for a in 0..=5 {
            for b in a..=5 {
                for c in b..=5 {
                    for d in c..=5 {
                        for x in [0, 1, 3] {
                            for y in [0, 1, 3] {
                                let pos = a + x + (c - b);
                                let edits = [
                                    (Span::new(a, b), Span::new(a, a + x)),
                                    (Span::new(c, d), Span::new(pos, pos + y)),
                                ];
                                let mut bytes = vec![];
                                bytes.extend((0..a).map(|i| (i, i + 1)));
                                bytes.extend(vec![(a, b); x]);
                                bytes.extend((b..c).map(|i| (i, i + 1)));
                                bytes.extend(vec![(c, d); y]);
                                bytes.extend((d..5).map(|i| (i, i + 1)));
                                for i in 0..=5 {
                                    for j in i..=5 {
                                        let left = bytes.iter().filter(|(_, hi)| *hi <= i).count();
                                        let right = bytes.iter().filter(|(lo, _)| *lo < j).count();
                                        let span = print_plan::remap(&edits, Span::new(i, j));
                                        assert_eq!(
                                            span,
                                            Span::new(left, if i == j { left } else { right })
                                        );
                                        count += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(count, 23814);
    }
}
