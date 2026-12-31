# Checking the checks with incorrect compilers

[Roadmap](../phase3/practical-roadmap.md) · [Changes and scoring](mutations.py) · [Controls](../../tests/test_practical_mutations.py)

Step 7 changes one matched source fragment at a time in a temporary copy of
the compiler. An offline Cargo build of the original copy must pass every
control first. Each replacement must have exactly one anchor. The runner
restores that file even when a probe fails. All variants use the same host
SDK, release under test's runtime sources and locked dependencies. Cargo's
temporary debug target is shared within this one batch and removed on exit.
The user's compiler and working sources stay unchanged.

The first panel uses a generated program with tracked allocations and a
compile-time result, a missing-cleanup error, a joined read through a generic
callback, an optimized diagnostic, a single-iteration exit and a stale view
passed to vet. Each comparison runs cold and warm. Stop at the first
difference, or check the entire panel before calling a change a survivor.
The second panel adds string repetition in both operand orders and zero
copies across checked, assertion-disabled and unchecked profiles.

A detection needs the expected kind of witness on both histories. These
include a changed output row, the tracking allocator reporting an imbalance,
a valid function being rejected, and a missed or misplaced compiler error.
One-sided differences, timeouts and unrelated failures are inconclusive.
A failed Rust build with an error in the modified file is unbuildable.
A compiler that builds and rejects valid Thor can still be detected.
The equivalent control inserts only a Rust comment outside literals. No
other undetected change earns equivalence credit.

Run the original panel with
`python3 -m verification.practical.mutations initial "$D/initial.json"`.
Run the original panel, expanded retest of survivors and three reserved
changes with `python3 -m verification.practical.mutations run "$D/mutations.json"`.
Reconcile the saved results with
`python3 -m verification.practical.mutations verify "$D/mutations.json"`.
A missing control, unresolved variant or remaining survivor fails the
extended check. A result measures these isolated changes and this panel.
The reserved changes were fixed before the first measurement. Future runs
of the same three changes are regression tests, with no fresh holdout credit.

## Measured on macOS ARM64

The [compiler records and witnesses](mutations.json) contain the exact
panel identifiers and first difference for each detected change.

| Group | Detected | Surviving | Unbuildable | Equivalent | Inconclusive |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial six | 4 | 1 | 0 | 1 | 0 |
| Retest of the one survivor | 1 | 0 | 0 | 0 | 0 |
| Three reserved changes | 3 | 0 | 0 | 0 | 0 |

The initial panel detected a slice read always selecting the first element,
a missing scoped release, a discarded loop path and a wrong diagnostic
code. It missed incorrect doubling in the constant string emitter. The
additional test expects `ababab ZZZZ 0` and got `abab Z 0`. The reserved
changes omitted an implicit return, merged complementary cleanup states
prematurely and introduced a spurious extra string copy. All three were
detected on their first run. Count the retested variant once. The expanded
checks have witnesses for eight distinct behavior changes. This small
sample cannot estimate a detection rate for arbitrary compiler bugs.

## Hardening stage 6

[Roadmap](../phase3/hardening-roadmap.md) · [Edits](mutation_set.py) · [Probes](mutation_probes.py) · [Runner](mutation_campaign.py) · [Recorded observations](mutation-campaign.json) · [Tests](../../tests/test_mutation_campaign.py)

The second campaign checks four kinds of compiler changes. Each edit replaces
one unique fragment in a temporary Rust copy. The ten Thor programs have
independent expected outputs, diagnostics or verdicts. A clean build must pass
them all. A detection requires the predicted first difference on the right
program, including the exact changed output and unchanged surrounding lines,
or the expected diagnostic or trace endpoint at the original source line.
Both cold and warm observations must agree. A timeout, missing result, other
error or different output requires investigation. A survivor must finish every
probe in its panel.

| Group on macOS ARM64 | Detected | Survived | Equivalent | Unbuildable | Inconclusive |
| --- | ---: | ---: | ---: | ---: | ---: |
| Twelve development changes, initial three probes | 6 | 6 | 0 | 0 | 0 |
| Two scoring controls, full panel | 0 | 0 | 1 | 1 | 0 |
| The six survivors, full panel | 6 | 0 | 0 | 0 | 0 |
| Six reserved changes, first run on the frozen full panel | 6 | 0 | 0 | 0 | 0 |

The initial probes detected reversed concatenation, a wrong extremum, missing
sign or filter, a repeated result type and a widened loop index. All six
survivors changed behavior. These were the gaps in the original three probes.

| Miss | Added observation |
| --- | --- |
| Exclusive lower bound on an inclusive switch arm | Sample both endpoints, the interior and both neighbors. |
| Omitted caller text | Print the value and original expression for a nontrivial argument. |
| Wrong numeric loop type | Accumulate the actual width of the annotated binding. |
| Only the first owner released | Check allocation balance after two scoped results leave the block. |
| Missing temporary string cleanup | Check balance again after passing a formatted temporary to a helper. |
| Deferred reads checked in registration order | Reverse two deferred actions through an alias. Check the safe order and the invalid order, with and without an ownership contract. |

The reserved edits affected the other endpoint, literal output, comprehension
element width, contract cleanup order, alignment and zero padding. The edits
were set aside before measurement. They target the same feature families as
the development set. The first measurement used the frozen probes and expected
differences. Later reruns use known examples. Count the six retested edits
once for **18 distinct behavior changes**. This measures sensitivity to these
specific mistakes. It gives no percentage for arbitrary compiler bugs.

Only the comment control qualifies as equivalent. A primary Rust error on the
edited lines identified the deliberate type mismatch. Neither control counts
as a detection. The ordinary test suite checks all six runtime probes in
checked, assertion-disabled and unchecked optimized builds. The four lifetime
cases use static analysis exclusively. The practical workflow runs the live
probes and rechecks the saved evidence. Rebuilding every deliberately modified
compiler is a separate local measurement.

Run the following from the repository root after building the normal compiler
and installing the locked Cargo dependencies. Use a new report path each time.

```sh
python3 -m unittest tests.test_mutation_campaign tests.test_practical_mutations
python3 -m verification.practical.mutation_campaign verify verification/practical/mutation-campaign.json
D=$(mktemp -d)
python3 -um verification.practical.mutation_campaign run "$D/results.json"
python3 -m verification.practical.mutation_campaign verify "$D/results.json"
```

The runner preserves measurements as it goes and verifies the results again
on completion. A fresh report must match the current compiler inputs. Replay
of the published report checks its frozen digest and recomputes the scores.
The report retains observations and compiler identities. Temporary build
objects, binaries and isolated project caches are discarded.
