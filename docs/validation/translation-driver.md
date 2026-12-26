# Core 8.12h · Ordinary builds from request to consumption

[Roadmap](translation-core.md#812--production-correspondence) ·
[Production requirements](translation-correspondence.md) ·
[Lean cases](../../tests/translation_driver.lean) ·
[Native regressions](../../tests/test_translation_driver.py)

For the [closed scalar family](translation-scalar.md#exact-domain),
`thor build pilot.thor` needs no proof flag, certificate or successful
general compiler. The proof follows the filename in the Odin argument
vector to the new bytes on disk. For the shared compiler, the result is
conditional on the implementation of the selected rule and the shape
of its output. The [remaining obligations](#what-is-still-open) matter
when applying this result to a new feature.

The [shared directory pilot](translation-shared.md) now derives the full
handoff for the two published inputs with concrete scalar handlers.
The general operation theorem below retains its hypotheses.

## From a command to an action

[ThorJoinPlan](../../proofs/ThorJoinPlan.lean) generates the
[Rust route, value-option and query tables](../../rust/src/driver_plan.rs).
The audit checks their text. Each of the nine source actions has exactly
one route. The tenth source command inspects syntax.
[ThorJoinEntry](../../proofs/ThorJoinEntry.lean) proves that separate
option operands are opaque to source and version selection and that the
program argument tail cannot change the compiler's decisions. A bare
`--` ends the compiler arguments. Use a joined spelling such as
`--output-dir=--` to pass the delimiter as data.

The [native CLI](../../rust/src/main.rs) validates the options and resolves
the entry. [ThorJoinDriver](../../proofs/ThorJoinDriver.lean) and
[ThorJoinBoundary](../../proofs/ThorJoinBoundary.lean) distinguish the
following outcomes. A handoff describes what Odin is asked to consume.
It does not imply that the process, application or packaging step succeeds.

| Entry or condition | Path and stopping point |
| --- | --- |
| No arguments, help, version, capabilities | Information or usage error. No source translation. |
| `root`, `report`, `new`, `bundle`, `migrate`, internal symbolization, `verify-translation` | Separate tools. A generated project or a nested invocation needs its own checks. |
| Unknown command, malformed request or incompatible options | Terminal usage error. A validated target, microarchitecture or feature list query delegates to Odin before source discovery. |
| `ast` and `ast --record-inputs` | Load the project, optionally inspect supporting declarations, then stop before lowering. |
| `build` | Try the closed route for eligible saved files. Decline enters the general loader with the original request. A failed accepted build cannot fall back. Otherwise invoke Odin build. |
| `transpile` | Lower and publish. Optional control witnesses apply to eligible saved projects only. No final backend invocation. |
| `check` | Invoke Odin check. For check and build, a failed native policy pass or a policy-only request stops before the final backend. |
| `run`, `test` | Odin build, with test mode for tests. Only after success may the driver run the binary with its own arguments. Execution and exit reporting follow the handoff. |
| `vet` | Odin check, or build for test mode. Additional analysis, optional corrected sources and the verdict are separate outcomes. |
| `doc`, `strip-semicolon` | Odin doc or check, followed by the corresponding documentation or original-source operation on success. |
| `publish` | Separate preparation, ordinary project loading and lowering, layout-specific options, Odin build, then packaging on success. No scalar shortcut. |
| Discovery, guard, lowering, policy or I/O failure | Stop that path. A diagnostic packet can change how the error is presented. It cannot supply a missing translation. |

## What composes

**Closed pilot.** [ThorJoinPilot.ordinaryFile](../../proofs/ThorJoinPilot.lean)
takes a resolved input binding, its source bytes, a positional name and
the scalar domain. For widths of at least 32 bits it derives the ordinary
route and existence of a delivered refinement. It does so for arbitrary
prior outputs, histories, caller state and fallback. The general
`production` result also covers the admitted object form and option
spellings. `joins` relates the recognizer and executable translator to
the 8.12b driver even on decline. The proof checks the actual conversion
between byte representations and opens the path following the build verb
with `-file`. It does not assume a successful parse, a correct emitter, or
the desired Odin bytes.

**Shared operation.** [ThorJoinShared](../../proofs/ThorJoinShared.lean)
threads the 8.12g snapshot into 8.12d signature derivation. It selects
an active source, runs its mandatory checks and provides the opened file
and nested 8.12e dispatcher to the operation. Replacing the dispatcher and
layout algorithm with their specification counterparts yields the same
computation across arbitrary modeled histories, including failures.
The theorem is parameterized by the operation and its continuation.

[ThorJoinBoundary.composition](../../proofs/ThorJoinBoundary.lean)
ties that derivation to the serializer on the same state, the published
path, the policy result and the backend arguments. For a marked fragment
the serializer obligation is syntactic. The independent Odin reader must
recover the expression tree and the order of registered cleanups for that
operation. The theorem derives execution equality for every runtime world.
The caller still has to prove the operation implements its source rule and
that its serializer supplies that syntax. A successful invocation alone
does not establish either premise.

**Retries.** [ThorJoinRetry](../../proofs/ThorJoinRetry.lean) distinguishes
a generic module collision, a mappable unused-local batch and a terminal
result. Switching modules preserves the program and environment and
cannot happen twice. A warning rewrite needs a fresh interval calculation
on every retry. The trace proof permits insertions at either boundary
and disjoint batches of arbitrary length. An overlapping rewrite needs
a new proof. The model takes classified responses and edit ranges as
inputs. Success, cancellation, timeout, oversized output and unclassified
failure are terminal responses. Compile-time helper retries belong to the
staging path and do not turn failure of a final invocation into success.

**Companion tools.** [ThorJoinCompanions](../../proofs/ThorJoinCompanions.lean)
binds replay to an exact request, schema, compile-time mode, profile,
support inputs and both complete images, including overlays. The reader
receives the current images independently of witness positions. Every
accepted bundle has the expected positions and matching projected events.
An old result paired with its old source image cannot be reused after a
changed snapshot, including after migration, semicolon removal or vet
edits. Ordinary builds obtain no credit from these auxiliary checks.

## What changed in the compiler

* Source selection now treats `--fn-safety strict` the same as
  `--fn-safety=strict` before an explicit filename. Options consume one
  literal value. Previously `--output-dir --version` could exit successfully
  without building. A value that looked like another option could also
  be expanded twice or change tool selection or error presentation.
* An explicit single-file input checks the emitted entry itself. An
  unrelated sibling is left in place and cannot be opened by that
  `-file` invocation. Directory inputs and imported packages still reject
  unexpected Odin sources. Target selection now precedes publication.

## What is still open

The 8.12a requirements `dispatch.all`, `adapter.observations` and
`static.companions` have explicit proof boundaries. The Rust and Odin
implementations of those boundaries remain under review. The kernel
checks the generated tables and restricted programs. It does not
interpret arbitrary Rust, the complete argument and diagnostic parsers,
every cache dependency, or every native handler. Exact replay identity is
a model obligation for the reader and its supporting artifacts. It is
stronger than comparing the digests in a control certificate alone.

The shared theorem is local to selected operations and assumes successful
delivery, the 8.12g stable filesystem and external tool contracts. It does
not establish totality, that every operation has been covered, or that
arbitrary mixtures of language features preserve behavior. Neither
migration fidelity nor completeness of vet follows from rechecking the
resulting input. These distinctions leave the universal inventory unchanged.
[8.13](translation-core.md#813--whole-language-composition) needs to
discharge these premises before claiming universal correctness.

## Recheck locally

```sh
python3 tools/build_compiler.py
python3 tools/test_compiler.py --match '^tests\.test_translation_driver\.'
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/check_semantics.py
python3 tools/translation_scope.py
python3 tools/translation_gate.py check
```

Regenerate the Rust tables with `python3 tools/check_vet_proof.py --write-driver`.
The tests mutate the routes and option tables, exercise early exits,
compare direct and shared output using an independent Odin caller, and
recheck edits and stale observations. Checked, assertion-disabled and
unchecked runs use observable output as the test oracle.
