# Core 8.12c · Shared syntax from source and cache

[Roadmap](translation-core.md#812--production-correspondence) ·
[Production requirements](translation-correspondence.md) ·
[Lean examples](../../tests/translation_syntax.lean) ·
[Native comparison](../../tests/test_translation_syntax.py)

## What the proof gives the next stage

Given a selected file in the modeled grammar, its position derivation and
a fitting request, the syntax reader produces the same packet, positions,
overlaid rows and resolved links through every modeled cache history.
For any parent, the packed child array returns the original child row
numbers in order. Two occurrences can cover exactly the same bytes.

The source theorem is
[`ThorSyntaxInput.fromGrammar`](../../proofs/ThorSyntaxInput.lean).
Its premises include `FileEvidence SourceEntry` and `PositionEvidence`.
These express the syntax and positions for this file. A caller does not
have to assume that the reader succeeded, supply a cache hit or assume
that the stored answer is correct. The conclusion includes ordering of
the overlaid rows. [`ThorSyntaxPacking.delivered`](../../proofs/ThorSyntaxPacking.lean)
then recovers the packed sequence for any row, including rows without children.

The reverse direction, `ThorSyntaxInput.characterization`, uses
`LocalRead`, which includes the executable reader for individual declarations.
It characterizes successful reads. It cannot establish coverage of every
legal Thor file. In particular, the outer grammar still needs a derivation
for the contents of each declaration and the position rules need the field
windows found by `embeddedFields`.

## How to follow the proof

| Question | Result |
| --- | --- |
| Which bytes were consumed? | [`spelling`](../../proofs/ThorSyntaxInput.lean) recovers physical token spelling after the preamble, grouping and line handling, with a separate case for semicolons introduced at line boundaries. [`ThorFrontParse`](../../proofs/ThorFrontParse.lean) reads the expressions, types, declarations and statements. |
| What happens inside a format field? | [`embeddedExact` and `positionsExact`](../../proofs/ThorFrontGrammar.lean) connect nested lexical events, comment gaps and edit markers to seven ordered columns. They cover comments, `do`, immutable bindings, scoped owners and automatic, mutable and read-only parameters. Offsets are UTF-8 byte positions in the original file. |
| Can a failed parse change the next attempt? | [`ThorSyntaxEvents`](../../proofs/ThorSyntaxEvents.lean) visits each of the eleven dynamic parser columns once. `merge`, `rewind` and `resume` give concatenation, prefix restoration and subsequent append. The checked-in [Odin code](../../frontend/parser/events.odin) is generated from this list. `ThorSyntaxInput.installed` checks the file contents. |
| Does reconstruction lose an occurrence? | `exactChildren` and `nested` relate preorder emission to child identities. [`preserved` and `within`](../../proofs/ThorSyntaxPacking.lean) prove the shared array's offsets, writer separation and order for arbitrary interleaving. `noCompaction` and `missing` distinguish complete lists from lists with a missing operand. The Rust packing routine is pinned by `installed`. |
| Can two records be confused? | [`ThorSyntaxCodec`](../../proofs/ThorSyntaxCodec.lean) proves recovery with arbitrary dictionary and suffix, including repeated strings and multibyte lengths. [`ThorSyntaxPacket.both`](../../proofs/ThorSyntaxPacket.lean) applies this to every field of the model's packet and position records and to the normalized rows and links. |
| Does a hit change the result? | `anyHistory` applies [the cache history theorem](../../proofs/ThorIndexCache.lean) to both codecs. A raw hit still applies overlays and resolves links. A normalized hit restores them. The theorem requires valid actions under the cache model and permits arbitrary bucket collisions, interrupted publication and eviction. |

## What changed in ordinary builds

A nested parser used to forward three dynamic columns. As a result the
compiler could miss an immutable binding inside an interpolation. This
assignment now fails at the second `z`, including after a cache hit.

```thor
s := f"{(proc() -> int { z :> 1; z = 2; return z })()}"
defer delete(s)
```

The same rule applies to an expression supplying a field width. Nested
parsers propagate their observations, error counts and incomplete selectors.
The parser records `do` as it consumes tokens, excluding lookahead. An
unsuccessful attempt to parse a final switch as an expression rewinds the
same columns before trying the statement form.

Labels now start both the node and its references. Previously a case body
could lose a labeled loop because its reference started at `for` while
the node started at the label. The Rust reader rejects invalid and
unresolved entries in the fifteen operand lists produced by the frontend.
It preserves unknown extension metadata. Both packet paths check position
columns and import selections and rebuild path-dependent fields in
[`finish_packet`](../../rust/src/ast.rs).

## Evidence and remaining obligations

[The regression suite](../../tests/test_translation_syntax.py) rebuilds the
[earlier audit inputs](grammar-audit/cases.json) and adds combinations.
It compares 100 Thor cases, 16 shared cases in Odin mode and 16 additional
Thor cases against the Lean reader. For each, it compares ordered positions and the
actual Rust node kinds, resolved roles and ordered operand IDs. The tests
also inventory the fields of the seven exported record types and the
names of all known operand lists. A second pass uses the [native observer](../../rust/examples/frontend_observer.rs)
to compare the protocol and typed observations on cold, raw, promoted
and normalized reads. Removing access to the parser on those reads makes
a silent reparse fail the test. Rust tests also cover invalid UTF-8 byte
boundaries, dropped operands, repeated spans, extension data and malformed
records. The native checks include checked, assertions-disabled and
unchecked release configurations.

**The proof concerns the shared syntax model.** The codecs encode its
projection. The native JSON envelope, the full Rust storage format, host
size limits, diagnostics and ancillary metadata still rely on native
checks. The source pins detect changes to generated text and reviewed
routines. They do not prove the semantics of the surrounding handwritten
Odin and Rust code. In particular, independent grammar completeness,
native production of all required evidence and equivalence of the complete
physical formats remain open. Retain `syntax.bytes`, `syntax.edits`,
`syntax.events`, `syntax.packet` and `syntax.arena` as production
obligations when composing the driver in 8.12g–h and auditing coverage
in 8.13. No whole-language obligation is retired on the strength of the
132 comparisons.
