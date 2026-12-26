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
