# Five-stage campaign · disagreement register

[Plan](../phase3/core-assessment.md) · [Tracker](../../docs/validation/translation-progress.md) · [Initial observations](disagreements-before.json)

Stage 1, macOS ARM64. Run `python3 -m verification.practical.disagreements PATH` with a fresh output file. Use repeated `--case NAME` arguments for subsets. Each selected case builds and vets in a private workspace. Only successful positive builds run. The tool returns nonzero for disagreements. Preserve the original observations. Review any changed answer against the independent rule, including a change from safe to undetermined or a changed failure cause. A model limitation and a passing test for an expected compiler difference do not count as agreement.

## Baseline

Of 42 executable comparisons on the original worktree binary, 13 built and produced the expected output, 25 were refused, two executed unevaluated work, one invalid query was accepted and one produced wrong output. Vet exited 1 on the same 27 programs, accepted the invalid query, and reported 12 safe and two undetermined on the other programs. Unknown answers do not prove safety. The 29 cases from the reader log comprise 13 matching outputs and 16 contract refusals. They are a subset of these 42 cases. No denominator here represents all programs or all tests.

| Group | Independent requirement and control | Original discrepancy | Repair stage |
| --- | --- | --- | --- |
| Type-only calls | [Placement.skipped](../phase3/P3GeneralPlacement.lean#L112), same query without the directive, reached call and invalid argument | Unexpected helper execution in size and result queries | 2 |
| Pack, scope and shape | [Query examples](../phase3/README.md#compiler-repair--outer-spread-in-a-type-query), ordinary call, explicit return type, remove outer spread | Two refusals, one invalid spread accepted | 2 |
| Fixed capacity | [Result policy](../../docs/comptime-modes.md), direct call preserves length, capacity and values | Helper writer refuses result | 2 |
| Captured constant | [Nested calls](../phase3/fixtures/nested-bridge/main.thor), same procedure with an explicit parameter or a proc | Two fn refusals | 3 |
| Mixed rows and product results | [Body and caller controls](../phase3/test_pilot.py#L1678), direct Odin without static annotations, swap/replacement and invalid transfer twins | 16 contract refusals, 12 successful controls | 3 |
| Row alias and parallel write | [Row before/after drain](../phase3/test_pilot.py#L1583), sequential stores and a read-only twin | Two additional refusals | 3 |
| Address identity | [Inline field](../phase3/test_pilot.py#L36), equivalent positive index | Output agrees, vet abstains | 3 |
| Selected import and spread | [Sibling control](../phase3/README.md#compiler-repair--selected-alias-hidden-by-a-sibling), file-private name and indexed row | Two refusals | 4 |
| Named zip | [Field model](../phase3/P3GeneralZipCases.lean), declaration order and actual backing arrays | Reversed arguments target the wrong columns, including in direct Odin, vet abstains | 4 |

## Original diagnostic and boundary discrepancies

Rechecked with vet JSON in temporary directories on the same Mac. The six source variants and five option spellings are separate from the 42. These require checks on the actual diagnostics, not just an exit status.

* Replace the final f-string with false in header-blank and header-setkeep. Both errors point at the first arm. Require the incompatible value. Keep the original arm types as positive controls.
* Put the discarded result last in viewcall-split and viewcall-writetwo. Both programs must reject the writable alias, but originally added an inaccurate assignment count error. Compare the original ordering.
* In decisions replace the mutable x binding with an immutable one. Require just the two destination spans [312,313) and [549,550). The compiler emitted two full-assignment spans and the first destination.
* In promotion the generic using parameter supplies both fields. Vet reported it unused. Compare an unused receiver and recheck after applying edits twice.
* Validate the requested target using the four-byte int assertion in [the CLI test](../phase3/test_pilot.py#L9772). The canonical target works. Mixed case survived in the report and three alternative spellings incorrectly reported the host. Compare a different word size. Only local analysis is required.

Additional safety and compatibility reviews without intentionally aborting a compiler during inventory include [recursive value layout](../phase3/README.md#compiler-repair--recursive-value-layout) versus indirection, [return inside a deferred block](../phase3/README.md#resolved-calls-and-staged-results) versus an ordinary exit, conditional consumption of a row container, and alias selection through an exclusive relay. Keep the [variadic inference difference](../phase3/README.md#open-difference-in-variadic-type-inference) separate from Thor-only rules because native Odin rejects the same source. Track unsupported forms and model-only gaps separately in the existing [family inventory](../phase3/semantic-review.md).

## Remeasurement on macOS ARM64

[Release observations](disagreements-after.json) cover the same 42 programs.
The 41 valid programs built and ran with the expected output. Both build and
vet refused the remaining outer spread with the intended argument diagnostic.
The comparison checks the reason and rejects additional errors. A keyword
mention or a zero exit paired with an error cannot satisfy the check.

The [boundary regressions](../../tests/test_core_boundaries.py) and
[command pilots](../phase3/test_pilot.py) track diagnostic changes independently.
In particular a write through a multi-line switch now highlights the immutable
destination and points back to its declaration. For a drained collection the
error belongs to the base of the access, including an alias. A malformed
index still gets its own diagnostic.

Vet reported 35 safe and six undetermined. A second pass with
`--unverified` found no leak findings, cleanup budget stops or unexplained
lifetime findings on the valid programs. No analysis limits changed.

| Undetermined inputs | Missing evidence |
| --- | --- |
| inline-field-address | Record subobject identity through an inline array field |
| captured-call and captured-run | The nested specialization and evaluation order of computed output arguments |
| query-parameter | The generic callback and its input storage contract |
| row-spread | Sequence backing storage and element values |
| named-zip | A verified lowering for the resulting view |

These are the remaining boundaries of this sample. Correct printed output
does not establish lifetimes, and the other 35 verdicts concern their checked
configurations only.

The separate Lean source comparison still lists the original 29 programs
as open. Those entries count missing source derivations. Running the 29
programs successfully does not supply those derivations. Likewise the
unchanged 28 production proof slots refer to implementing the specification
for arbitrary programs.

## Stage 5 controls

The [fresh cases](../../tests/test_core_challenges.py) were written before
scoring. The two value pairs (13, 79) and (97, 23) distinguish the owners and
callback reads across both branch outcomes. Check cold and warm executions
under normal, assertion-disabled and unchecked flags. Compile and vet the
12 erroneous twins without running them. Alter one output at a time to check
for a reversed pair, a missing row, a duplicate pair or the wrong survivor.

Five expressions times three cleanup positions give 15 caller programs.
The nested view maps to indices 2 and 3. Reads at -2 and 1 after cleanup
require exit 3 and exact release, callee-read and caller spans. A read before
cleanup is safe. An omitted release raises a separate leak concern. The
first score exposed an error in the **test expectation**. A stale argument
can be proved even when the callee only inspects a header, skips a read
or encounters a bounds trap. Require a definite call-site warning on all
five released inputs and an undetermined verdict with the entry obligation
on those last three. The underlying programs and expected verdicts stayed
fixed. The controls change verdicts, leak counts, use locations, read spans,
trace length and reasons one at a time.

An additional local check used the ordinary shell command on the same
`READ` template. For each length `n` from 0 through 4, use a seven-element
owner, `front := saved[1:n+2]` and `inner := front[1:]`, substituting literal
bounds. Try every subscript from `-n-1` through `n` inclusive after release.
The 20 indices in `[-n, n)` required exit 3 and the release, read and call
at lines 8, 2 and 9. The ten outside the view required an undetermined
verdict. Repeat each in-range case with immediate cleanup after the call,
deferred cleanup or omitted cleanup. All 60 required safe access and only
the 20 omissions required a leak finding. All 90 vet checks agreed. This
supplementary sweep is separate from the release roster. It never executes
a program with an invalid argument.

[Lean application checks](../phase3/core_controls.py) exercise the pair
publication, named return and query lemmas. Each clean application must
type-check before any altered premise or conclusion is scored. An import,
parse or unrelated proof failure is never a detection. A rejected application
shows that the current proof cannot be used in that way. It does not prove
that every altered statement is false. These are tests of the evidence checks.
Real compiler variants are measured separately in the [release replay](replay.md).

## What the five stages established

On macOS ARM64 the compiler with digest prefix `3a4f91f2` met all 42
expectations. The extra safety controls detected every deliberately stale
in-bounds read and rejected all 12 invalid fn cleanup variants. No unexpected
safe verdict appeared in these controls. The checked fn boundary requires
valid caller inputs. The caller checks deliberately exercise that obligation
without executing invalid programs. Unchecked builds only exercise output
agreement on valid inputs.

* The three Lean applications checked and all ten single changes failed
  at the intended proof application. Rust and Lean agreed on 80 verdicts,
  48 ownership, 36 cleanup, 77 composition and 164 worker cases. The four
  generated Rust tables and generated Odin guards matched.
* In the [generated release replay](replay.md) all differential, rewrite
  and bounded comparisons matched. The initial sample detected four of
  five behavioral changes. The repetition control caught the fifth on
  retest. All three reserved changes were detected. The comment-only
  change was equivalent. The sample is too small to estimate the rate at
  which other bugs would escape.
* The ordinary `thor vet --unverified` command returned safe with zero
  definite or possible leaks for the 30 bundled and 22 local projects.
  Fresh and saved **translation** checks agreed on 17 verified and 35
  unsupported projects. These are different properties. The [coverage
  report](baseline.md) lists the limits of each proof and test sample.

On the final compiler, standalone Odin exited on a signal once during
a native extrema test and once during a by-reference pilot. Both Mac
reports point into Odin type generation. Each test passed three isolated
retries. The entire 15-test module and 28-test batch passed when repeated.
The original failures are retained. No new automatic retry was introduced.
The Mac run excludes 17 Windows tests and one Linux test.

The highest-value next check is to carry subobject identity and view
origins through nested records, row expansion and zip results. Require
paired live and released aliases with independently predicted spans
before converting any of the six remaining abstentions to safe. Keep
the model's input derivation and the actual compiler comparison separate
until the full production bridge is proved.
