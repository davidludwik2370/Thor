//! Contiguous source-level storage for AST links and named field tables.
use super::*;
use std::ops::Range;

#[derive(Default)]
pub(super) struct FieldsBuilder {
    pub roles: Vec<(Arc<str>, NodeId)>,
    pub spans: Vec<(Arc<str>, Span)>,
    pub lists: Vec<(Arc<str>, Range<usize>)>,
    pub items: Vec<NodeId>,
    pub counts: Vec<[usize; 3]>,
}

impl FieldsBuilder {
    pub fn finish(self, nodes: &mut [Node]) {
        assert_eq!(nodes.len(), self.counts.len());
        let items = Arc::new(self.items);
        let lists = Arc::new(self.lists.into_iter().map(|(name, range)| {
            (name, PackedSlice::shared(&items, range))
        }).collect());
        let roles = Arc::new(self.roles);
        let spans = Arc::new(self.spans);
        let mut offsets = [0; 3];
        for (node, counts) in nodes.iter_mut().zip(self.counts) {
            node.roles = NodeFields::shared(&roles, offsets[0]..offsets[0]+counts[0]);
            node.spans = NodeFields::shared(&spans, offsets[1]..offsets[1]+counts[1]);
            node.lists = NodeFields::shared(&lists, offsets[2]..offsets[2]+counts[2]);
            for (offset, count) in offsets.iter_mut().zip(counts) {
                *offset += count;
            }
        }
    }
}

pub(super) fn pack_children(nodes: &mut [Node]) {
    let mut offsets = vec![0; nodes.len()+1];
    for node in nodes.iter() {
        if let Some(parent) = node.parent {
            offsets[parent.0+1] += 1;
        }
    }
    for index in 1..offsets.len() {
        offsets[index] += offsets[index-1];
    }
    let mut children = vec![NodeId(0); offsets[nodes.len()]];
    let mut cursors = offsets.clone();
    for (index, node) in nodes.iter().enumerate() {
        if let Some(parent) = node.parent {
            children[cursors[parent.0]] = NodeId(index);
            cursors[parent.0] += 1;
        }
    }
    let children = Arc::new(children);
    for (index, node) in nodes.iter_mut().enumerate() {
        node.children = PackedSlice::shared(&children, offsets[index]..offsets[index+1]);
    }
}

/// Ranges refer to one immutable source-local array. Building the index
/// requires one hash table and preserves node order within equal spans.
#[derive(Debug)]
pub(super) struct SpanIndex {
    ranges: HashMap<Span, Range<usize>>,
    ids: Vec<NodeId>,
}

impl SpanIndex {
    pub(super) fn get(&self, span: &Span) -> Option<&[NodeId]> {
        self.ranges.get(span).map(|range| &self.ids[range.clone()])
    }
}

pub(super) fn pack_spans(nodes: &[Node]) -> SpanIndex {
    let mut ranges = HashMap::with_capacity(nodes.len());
    for node in nodes {
        ranges.entry(node.span).or_insert(0..0).end += 1;
    }
    let mut offset = 0;
    for range in ranges.values_mut() {
        let count = range.end;
        *range = offset..offset;
        offset += count;
    }
    let mut ids = vec![NodeId(0); nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        let range = ranges.get_mut(&node.span).expect("indexed node span");
        ids[range.end] = NodeId(index);
        range.end += 1;
    }
    SpanIndex { ranges, ids }
}
