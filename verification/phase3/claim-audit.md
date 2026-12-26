# B5 — audit of the shipped compiler statement

This is the B5 snapshot. See [B6 repairs and remaining limits](claim-repairs.md)
for the subsequent changes to the definitions.

**Audit complete. Proof-only handoff blocked.** [Shipped i](P3FinalShipped.lean)
states the [requested guarantee](../../docs/validation/translation-boundary.md)
for a fixed installation. Its [worksheet](step-b-progress.md) has 17 open
proof fields. Some require missing source rules or corrections to the
compiler. Substituting proof terms alone would leave known problems.

## What the 17 fields require

[Coverage](P3FinalClaim.lean) and [Correct](P3Standard.lean) use one
equipment predicate and the same source readings. The domain starts at
a supported [request](P3Scope.lean) with a readable, nonempty physical
entry and a finite store. It includes overlays and can include bad source.
Neither parsing, successful compilation nor a certificate limits the domain.

| Fields | What would violate the requirement |
| --- | --- |
| `read`, `grounded`, `classified` | Omitting an admitted request, using unrelated syntax or diagnostics, or leaving a reading without a source outcome. Only a derivation of static divergence allows no decision. Runtime loops still need translation. |
| `faults`, `agreement` | Hiding a required rejection or choosing one of two conflicting readings. Agreement covers settings, reports, public names, permitted calls, possible and required observations, memory safety and fault traces. |
| `literals`, `locals` | Excluding a nested literal program, treating unused locals as fatal, producing no run or failing independent Odin checking. These controls test both sides without assuming validity first. |
| `valid` | Any fair attempt on a valid program fails, changes the ABI or host effects, loses a permitted context, has no execution, permits a forbidden observation or drops a required choice. This includes builds using cached work. |
| `invalid`, `rejected` | A mandatory error lacks its original cause or location. A checked rejection crashes, succeeds or delivers a runnable image. Generation alone may defer an error only with a paired checked refusal and independent native rejection of the exact output. |
| `build`, `run` | The ordinary command fails to deliver the right executable, launches the wrong child, passes the wrong arguments or input, changes its behavior, or fails to wait and forward the outcome. |
| `vet` | A safe verdict lacks the source safety property, an unsafe verdict lacks a matching failure trace, or the verdict and status disagree. [Undetermined](P3Verdicts.lean) needs a gap and remains allowed. Leak counts are separate. |
| `edits` | Unpermitted source writes, an edit that changes observable behavior across configurations, or a successful apply that fails to stabilize on the next invocation. |
| `ordinary`, `warning`, `mandatory` | Dropping the positive, warning-only or required rejection examples from the source interpretation. These witnesses supplement the universal duties. |

The **standalone** check reads the files visible at return. [Odin.direct](P3Odin.lean)
preserves the caller's applicable options and supplies collection paths.
The generated manifest locates the project. It cannot choose behavior
flags. There is no source repair, environment override or retry. Checked
commands use the actual final native launch. The extra delivery and verdict
duties use [Client.ordinary](P3Client.lean), which excludes cross-target,
non-executable, strict lint and edit modes. Editing has its own duty.

## Changes made during the audit

- The same executable inventory could describe a platform without the
  backend runtime needed by the direct reader. The support policy could
  not distinguish a zero budget either. [Endpoint](P3FinalClaim.lean)
  now requires the backend path and exposes only installation roots and
  resource provision alongside the existing kit and tool. The baseline
  must qualify. Source and command obligations share this condition.
- [Files.inFile](P3FinalFiles.lean) used to force Odin syntax before
  checking the file dialect. This hid a missing import in a Thor file
  containing `:>` or interpolation and could skip the dialect error in an
  Odin file. It now examines the unrestricted packet first. An unfinished
  operator has positive token evidence at the unexpected closer or the
  final operator at EOF. A failed parse alone still proves nothing.
- [Written.application](P3FinalSyntax.lean) could use a call's callee
  spelling to align the entire call with a childless procedure reference.
  An invocation must account for its operands. A reference must name
  the occurrence itself. This closes that local ambiguity without
  assuming a complete execution ever exploited it.

## Where proof alone is insufficient

These are concrete gaps in the source interpretation. They are a lower
bound, since this audit does not establish totality.

| Small input or condition | Finding and next definition needed |
| --- | --- |
| `x := 1; x += 2` | The compiler checks and runs this. The tree keeps `Assignment` and `+=`. [Written.structural](P3FinalSyntax.lean) accepts only `=` for ordinary assignment. [Set mutation](P3GeneralSpecCollections.lean) requires a set. Bind the scalar update to one evaluated destination, a read, the selected operation and a write. Repeating a side-effecting destination is incorrect. |
| `consume(f"{42}")` | The compiler checks and runs this call. [SurfaceAt.temporary](P3GeneralSpecSurface.lean) specifies cleanup, but [Written.surface](P3FinalSyntax.lean) excludes that synthetic node and source alignment supplies no enclosing continuation for it. Tie the lifetime to the actual use on the executed path, distinguishing named, returned and `f!` values. Removing the exclusion alone would allow arbitrary continuations. |
| `main :: proc(){ x y }` | The compiler reports a missing separator. The formal parser has no tree and the file fault rules give no cause. Define positive grammar faults for failed productions, keeping an unimplemented parse distinct from invalid source. |

## Scope and ordering checks from B2

- **Syntax and faults.** [Alignment](P3FinalSyntax.lean) checks the
  node, child order, source instance and actual operand positions.
  [Diagnostics](P3FinalDiagnostics.lean) requires positive evidence for
  each fault. The examples above limit coverage of those relations.
- **Libraries.** [Entry](P3FinalEntry.lean) and [startup](P3GeneralSpecEntry.lean)
  exclude a process start for `-no-entry-point` and `-build-mode:static`.
  Process startup begins with the supplied external bytes and empty internal
  state. An external procedure call needs its actual arguments and a
  qualifying incoming state. Generic templates have public descriptions
  but direct callers use concrete non-specialized exports. Show how every
  promised external instantiation is covered or extend the entry relation.
- **Static choices.** [Collecting logs](P3FinalClaim.lean) takes traces
  only from successful readings of the same input. It allows order variation
  while requiring the rest of the behavior to agree. If a permitted choice
  can change the runtime result, preserve the pairing with its log.
- **Early rejection.** [Physical and preliminary faults](P3FinalSource.lean)
  precede construction of [Effects.Linked](P3GeneralSpecEffects.lean).
  That record already requires the read-only condition. Also,
  [Link.Bound](P3FinalLink.lean) requires unique active keys, so
  [FailureOf.duplicate](P3GeneralSpecOutcomes.lean) cannot by itself
  diagnose duplicate keys there. Establish that the earlier rules cover
  errors preventing construction of these records or add positive causes
  before the affected record. Missing witnesses still fail `read`.

## Independent compiler counterexamples

These are B5 observations. See [the B7 repair and regression results](compiler-repairs.md)
for the subsequent changes to the compiler.

The Mac checks reproduced the following differences. They remain
requirements on the compiler. B5 made no compiler changes.

| Check | Observed |
| --- | --- |
| [Unused block](fixtures/unused_block.thor) | Ordinary commands succeed. Direct Odin rejects the unmodified intermediate file. |
| [SDK calls](standalone_sdk.py) | All eight cases, including `pure_calls`, refer to extra checked helpers absent from the original SDK. |
| [Collection paths](import_paths.py) | The control directory `last` works. `last=a` fails direct and checked use, including ordinary build, run and vet. |
| [Vet edit](metadata_edit.py) | The program prints 6 and 7 before the edit and 5 and 6 afterwards, including with assertions disabled and in unchecked release. |

The [existing issue list](README.md) also records refusal and diagnostic
problems. This audit did not rerun every historical example.

## Trust and evidence

Fix the installation independently. Its resource policy must reflect
actual adequate service for finite work. Its [toolchain](P3FinalOdin.lean)
must interpret inherited operations and the exact Rust and Odin inputs.
The [machine](P3FinalPlatform.lean) must observe real steps, source maps,
notices, files, cache replies, verdicts and child processes. The record
types alone cannot establish that fidelity. An installation chosen to
synthesize a desired answer, a hypothesis of compiler success, or a
support policy chosen after a failing test would be circular.

The [inventory](claim-inventory.lean.in) and [binding checks](claim-bindings.lean.in)
check dependency paths and the exact specialization. [Audit controls](P3FinalAuditCases.lean)
pin the service distinction, direct flags and principal obligation types.
[File](P3FinalFilesCases.lean) and [syntax controls](P3FinalSyntaxCases.lean)
exercise the revised boundaries. The checks establish structure and
specific examples. They do not establish semantic completeness or a proof
of the compiler.
