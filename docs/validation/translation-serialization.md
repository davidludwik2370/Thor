# Core 8.12f · Reading back emitted Odin

[Roadmap](translation-core.md#812--production-correspondence) ·
[Production requirements](translation-correspondence.md) ·
[Lean examples](../../tests/translation_serialization.lean) ·
[Regression tests](../../tests/test_translation_serialization.py)

## What is checked

Consider `steps := 32 / (8 / 2)`. Removing the parentheses leaves valid
Odin and changes the answer from 8 to 2. Replacing an explicit `int` with
`i32` can leave the answer unchanged and still change a caller's layout.
The serialization check therefore compares the expression tree, declaration
and layout, as well as checking the emitted file's relationship to its source.

The [boundary module](../../proofs/ThorPrintBoundary.lean) joins three
kinds of evidence. The proof audit tracks all three under the existing
production requirements. Ordinary builds use the generated source-map
projection. The independent readers run during verification.

### Expressions and declarations · `printing.text`

[ThorPrintSyntax](../../proofs/ThorPrintSyntax.lean) scans the emitted
UTF-8 bytes, joins adjacent operators, selects Odin precedence and reduces
pending operators using a stack. A new operator reduces a preceding one
of equal or higher rank. Grouping, call arguments and subscripts have
separate frames. The reader requires complete consumption. It keeps
quoted spellings, distinguishes `:=` from a typed declaration and rejects
a split `: =`.

* `operand` proves that reading a protected operand works with any pending
  operators, surrounding frames and following tokens. `roundtrip` specializes
  this to a complete tree. `explicit` and `inferred` give sufficient
  conditions on the independent scanner's tokens for the two declaration
  forms. They require correct tokenization of the printed operands.
* [ThorPrintExecution](../../proofs/ThorPrintExecution.lean) decodes a
  return expression preceded by zero or more `defer delete(name)`
  statements. The execution theorem connects atoms, binary operations,
  single-argument calls and indexing to [8.12e](translation-render.md).
  It carries the world from one operand to the next, respects the supplied
  short-circuit decisions and unwinds the actual list of owner names in
  reverse order. The typed operations and release functions are parameters.
  The reader can recognize additional forms such as multi-argument calls
  that the instruction decoder declines.
* The independent operator matrix checks 400 pairs, each ungrouped,
  grouped on the left and grouped on the right. Other tests change quotes,
  escapes, delimiters, spelling, types, cleanup order and return expressions.
  Runtime cases check results with assertions enabled, disabled and in the
  unchecked release configuration.

### Binding and layout · `printing.names`

[ThorPrintNames](../../proofs/ThorPrintNames.lean) reads a project built
from the same fragment bytes used for source locations. It discards the
template's disk and overlays. Active files must be Odin. The project reader
uses the shared [8.12d](translation-semantic.md) grammar and resolver
independently of the emitter and its witnesses. An expected view is
compared only after resolution.

The view includes the target, paths, tokens, syntax roles, package and
file visibility, declaration and name slots, calls, substitutions, named
results, field names and concrete offsets. It preserves unresolved lookup
answers as such. The result table covers exactly the specializations
reachable in the modeled graph. Non-generic records receive a physical
layout directly. Instantiated result layouts use the selected ABI. A
missing layout or an exhausted derivation yields no view.

The fresh-name proof starts with any path-derived byte stem. Appending
`x_` until the stem is absent terminates, and no name with that stem was
present in the original file. The separate project check allows the same
private spelling in distinct files and rejects collisions with visible
symbols. Tests feed two complete generated files back to the reader and
change the referenced procedure, privacy, field widths and declaration
syntax. Tests also force a prefix collision, rebuild, then restore the
original input using the same cache.

### Retained bytes and source locations · `printing.origins`

[ThorPrintOrigins](../../proofs/ThorPrintOrigins.lean) defines copied
runs, synthetic output, concatenation and nested annotations. Exact
lookups recover the original byte at the specified source location.
Repeated fragments can have different enclosing annotations. An output
partition can coalesce neighboring copies if it preserves every lookup.
The comparison covers the text, per-byte origins and annotation rows.
The source table includes files used only by a region or expansion.

[ThorPrintCuts](../../proofs/ThorPrintCuts.lean) compares a search over
ordered edits with an independent specification. Give each copied byte
its one-byte input interval and each replacement byte the entire replaced
interval. Count the output bytes whose input ends at or before the opening
cut. For a nonempty span, count those whose input starts before the closing
cut. A point uses the opening count twice. This convention keeps insertions
at both edges outside a nonempty span and includes a replacement touched
by the interior. A deletion contributes no bytes. Positions are UTF-8 byte
offsets throughout.

[ThorPrintSplice](../../proofs/ThorPrintSplice.lean) proves length and
retention through any sorted batch of disjoint rewrites. Its elements may
carry provenance alongside the byte. The boundary theorem `edited`
preserves the decoded execution of an untouched range, even when edits
abut both ends.

The [generated Rust helper](../../rust/src/print_plan.rs) uses the two
predicates from [ThorPrintPlan](../../proofs/ThorPrintPlan.lean). The
kernel checks the installed file against the generated text. Rust sorts
by both endpoints, records output coordinates once, then uses a partition
point for each endpoint. The [Python test consumer](../../tests/test_translation_serialization.py)
uses the same endpoint policy. A separate byte oracle checks all 23,814
combinations of two ordered edits and a queried interval in a five-byte
input with replacement sizes 0, 1 and 3. Four deliberately incorrect Rust
projections must each disagree with that oracle.

## Boundary still to discharge

These are conditional results for the modeled forms. No additional rule
has been credited as universally verified.

| Requirement | Remaining implementation argument |
| --- | --- |
| `printing.text` | Show every Rust rendering path produces the required tokens, separators and escapes. Extend decoding to the rest of Odin syntax and arbitrary statement composition. |
| `printing.names` | Derive the intended view from every native handler, import rewrite, specialization and migration. Cover every target ABI and prove correspondence to the native resolver, including reflection and all owner releases. |
| `printing.origins` | Connect all native fragment construction, edit ordering and partition searches to the model, including the complete JSON wire format, diagnostic columns, trace and debugger consumers. |

The projection proof assumes valid, ordered input ranges and representable
output sizes. Checking the generated Rust text does not formally execute
the Rust compiler or the standard library. The clean native replay is
additional evidence. Physical input selection, caches and handoff belong
to 8.12g. Stage 8.12h must account for the remaining implementation
premises before whole-language composition in 8.13.

## Reproducing the checks

With the repository toolchains configured, run the following commands
from the checkout. Regeneration is only needed after editing the plan.

```sh
python3 tools/check_vet_proof.py --write-print
python3 tools/build_compiler.py
cargo test --release --locked --offline --manifest-path rust/Cargo.toml --lib
python3 tools/test_compiler.py --match '^tests\.test_translation_serialization\.'
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/translation_scope.py
python3 tools/translation_gate.py check
```
