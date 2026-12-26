# B7 — compiler repairs

This checkpoint covers the [four B5 examples](claim-audit.md#independent-compiler-counterexamples)
and the [B6 parser example](claim-repairs.md#compiler-discrepancies). The
[statement](P3FinalShipped.lean), command requirements and 17 open proof
fields are unchanged. The old failing bytes remain available as negative
controls.

## Compiler behavior

| Case | Change | Regression |
| --- | --- | --- |
| Sole unused declaration | Standalone output includes a discard of a constant in the same control block. Both Thor and imported Odin use the same rule. The initializer stays in its original scope. | Direct Odin accepts the output. A counter checks initializers in taken and skipped branches and loops. Ordinary builds still warn. Explicit strict policies still reject. |
| Checked calls into the SDK | After purity and function safety analysis, standalone emission can retain the public calls for a closed group of checked contextless scalar procedures. The check examines every target, including recursive calls. | All eight [SDK examples](standalone_sdk.py) and a mixed time and math call run under the original SDK. Calling a procedure with effects from a pure function is still rejected. |
| Collection roots | An import path and the corresponding emitted package use the same encoding for forbidden directory components. The encoding prefix is reserved and escaped. | A final binding with an equals sign wins over an earlier directory. A distinct sibling named like the generated component remains distinct. |
| Import removal | When source locations are observable, unused import edits preserve line breaks and pad before following same-line text. A caller location in another project file also counts. | The [probe](metadata_edit.py) prints 6 and 7 before and after the edit. Tests also cover repeated application, CRLF, inline comments and caller columns. |
| Missing separators | The parser reports the next operand and leaves a balanced block's closing brace for its enclosing parser. | The original `x y` case yields one error at bytes `[31,32)`. Tests cover UTF-8 comments, argument lists, nested blocks, two errors and valid continuations. |

## Scope

The [regressions](test_pilot.py) require success on the corrected cases.
They do not establish general equivalence. In particular, checked calls
outside the supported scalar group can still require the build driver's
private SDK. The location repair targets import removals. Other edits and
configuration-dependent source observations still need independent review.

## Source review

Seven production files changed. The [parser](../../frontend/parser/parser.odin),
[lowering](../../rust/src/lower.rs), [native block edits](../../rust/src/storage.rs),
[file selection](../../rust/src/filelowering.rs), [project layout](../../rust/src/project.rs),
[SDK selection](../../rust/src/sdkmirror.rs) and [unused import fixes](../../rust/src/vet_unused.rs)
retain their existing review groups. The updated inventory moves 118 source
locations without changing their case identifiers or judgments. The decision
inventory also incorporates ten previously changed files that were already
in the B6 source review. No additional theorem credit was assigned.

The development review digest for this checkpoint is
`11b8bbc64568e66200ed6a11e0332971d65e6a7521bfd9bf0b89c4c17a446160`.

## Local validation

- 196 selected tests passed on the optimized compiler, comprising 17
  [command tests](test_pilot.py) and 179 supporting tests. The separate
  standalone, SDK, collection and metadata probes all passed. The two
  historical checks below are outside that count.
- The source audit checked 94 rules, 83 grammar tags, 332 case contracts
  and 108,031 implementation sites. Of 626 scoped obligations, 189 remain
  open. A rule can have several obligations.
- The Part C development check rebuilt 366 Lean dependencies and checked
  the 65 C and five D proof bodies. The final revision check loaded all
  380 embedded production inputs. The separate 17-field worksheet is
  still a draft. There was no full Phase 3 proof replay.
- The native frontend passed six direct checks in each of three profiles.
  The import edit and initializer tests exercise checked, assertions-disabled
  and unchecked optimized builds. Test outcomes use explicit checks.
- The ordinary Mac shell selected `~/Thor/thor`. A fresh project exercised
  all five repairs with that command. The installed parser source and
  executable matched the tested worktree byte for byte.

## Further compatibility checks

The following records the state at B7. [B8](b8-audit.md) subsequently
corrected both probes and expanded standalone SDK handling.

Two earlier probes outside the five B5 and B6 examples still fail on
the Mac. Each reports the same discrepancy for `check`, `build` and
`vet`. They compile the disputed examples without running them.

- [Slice permissions](permissions.py) rejects a direct read-only argument
  as expected. Wrapping the argument with `#runtime(a)` or
  `#runtime(a[:])` lets it reach a writing parameter. This is the
  higher-priority remaining issue.
- [Operator diagnostics](operator_diagnostics.py) expects rejection of
  the statically negative exponents in `n ** -1` and `n ** (1-2)`.
  Both are accepted. The failing compound predicate is rejected, but
  its reported range is `[104,120)` instead of `[104,138)`.

These failures remain visible in the direct checks. Neither check is
counted as a passing regression or waived by the formal statement.
