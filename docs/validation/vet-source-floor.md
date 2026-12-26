# Ordinary buffer proofs from Thor source

The [capability guide](../vet-capabilities.md#checking-a-source-file) gives
a working example. This extends the [original floor](vet-capability-floor.md).
The original checker starts with resolved identities and offsets. The new
checker starts with bindings, calls and structured control flow extracted
from one Thor syntax tree.

The [checked function proof](vet-checked-functions.md) extends the model to
arbitrary caller slices and adds verdict and translation checks. The counts
below describe the original buffer experiments.

## What Lean checks

[The model](../../proofs/VetSource.lean) defines a state, an executable
checker and a logical precondition for each statement. A continuation
describes what must hold next, including the return value, remaining
deferred operations and any subsequent use by the caller. Every statement
constructor carries a proof that a successful check implies the
precondition for **any** such continuation.

1. **Buffer operations.** `action_exact` relates the checks to live storage
   and absolute bounds in the allocation, including subviews of subviews.
   A checked bounds failure terminates that path before dereferencing.
2. **Control flow.** `fork` checks both arms. `seq` continues only after
   fallthrough. `unwind` runs on fallthrough and return. `last_registered_first`
   gives the order when two cleanups wrap the same suffix.
3. **Ownership.** Each allocation creates a fresh generation. Releasing one
   invalidates every alias to it. `transfer_then_free` restores the previous
   live extents when the sole new whole owner is returned and released.
   `clean_of_check` proves that no live allocation remains on a normal exit
   from the empty initial state. `safe_of_check` alone permits leaks.
4. **Procedures.** A call saves the caller's bindings and shares the heap.
   `borrow_contract` and `owner_contract` are equivalences for the two exact
   summary shapes. Other accepted helpers use the full translated body.
5. **Loops.** `invariant` proves the obligations for every finite repetition
   count by induction. A continuing iteration must restore the same state.
   An early return must meet the exit obligation instead. `indexed` covers
   every natural index, including a checked trap.

[ThorSource](../../proofs/ThorSource.lean) translates file bytes to
a closed program. The kernel checks that equality before using the
access and cleanup results. A separate evaluator only selects claims.
The dependency audit allows only `propext`, `Classical.choice` and
`Quot.sound`. The grammar assumes well-typed input. Its fidelity to the
full language, file selection, code generation, runtime and allocator
remain outside the theorem. This does not establish soundness or
completeness of arbitrary Rust vet verdicts.

## Reproduction

```sh
python3 tools/build_compiler.py
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/test_compiler.py --match 'tests\.test_vet_(source_proof|source_bridge|capabilities)\.'
```

The first comparison starts from 40 normalized plans. It emits each as
`int` and `u8` code, then compares the original prediction with vet and the
source checker. The [second matrix](../../tests/test_vet_source_proof.py)
starts from written Thor programs. Expected project verdicts, access proofs
and cleanup proofs are separate columns because all three can differ.
The tests only vet the invalid examples.

A backend control prints the lengths visible to a nested defer, an outer
defer and the caller. All three must see the explicit result. It runs
checked, with `-disable-assert` and with `-disable-assert -no-bounds-check
-no-type-assert -o:speed`. Only the checked configuration is modeled.

## Source results

The generated Rust table still matches the original Lean model. All 80
programs from the original plans agreed with the new translation. Vet
reported 56 safe, 16 unsafe and eight undetermined. The 56 safe cases
earned both certificates.

The new matrix uses 41 examples with each of two element types. These
are the results for the 82 cases, excluding the separate guide example.

| Vet verdict | Access proof | Normal-exit cleanup proof | Cases |
| --- | --- | --- | ---: |
| Safe | Yes | Yes | 36 |
| Safe | Yes | Inconclusive | 12 |
| Safe | Inconclusive | Inconclusive | 4 |
| Unsafe with a trace | Inconclusive | Inconclusive | 28 |
| Undetermined | Inconclusive | Inconclusive | 2 |

The twelve access-only cases include missing releases and branches that
can leave an allocation outstanding in the abstract model. The four safe
cases without certificates use a loop with an exact trip count of zero
or one. Vet evaluates the count. The stronger induction over arbitrary
counts cannot justify freeing the owner inside the loop. The two
undetermined cases attempt release through a partial view. Neither checker
claims that an inconclusive proof identifies a reachable error.

The controls also check that a write through a subview updates the original
byte, an unknown write destroys the old value, arithmetic never silently
widens a byte to `int`, and releasing either possible source of a borrowed
named result prevents further unguarded use. The named-result controls
require the trace to end on the caller's read.

One regression checks a byte local whose value becomes unknown before a
later assignment of `255`. A backend control confirms that `x+1 == 0` in
all three build modes. Vet keeps the byte width across the assignment.
The subsequent width extension models wrapping byte addition and direct
comparisons. Scalars of unknown width still require independent evidence.

## Project comparison

On December 12, 2026, two macOS arm64 release builds vetted the same
30 bundled and 22 local projects. The baseline was `ccd5469`. Both used
the same Thor root and shared bounded cache. Each project ran sequentially
with `vet --unverified -json-errors` on both builds. The order alternated
between projects and reversed on the repeat. The repeat enabled
`THOR_PROFILE`. The cache was never forcibly emptied.

| Across all 52 projects | Baseline | Updated |
| --- | ---: | ---: |
| Safe verdicts on each pass | 52 | 52 |
| Lifetime findings, leaks and cleanup budget stops | 0 | 0 |
| First pass | 73.62 s | 75.83 s |
| Repeat pass | 24.53 s | 25.03 s |
| Repeat median per project | 333.45 ms | 335.45 ms |
| Repeat memory verdict, including startup checks | 686.46 ms | 691.84 ms |
| Of which startup checks | 589.53 ms | 594.27 ms |

The first pass took 3.0% longer and the repeat 2.1% longer. The verdict
stage accounted for 5.38 ms of the roughly 505 ms repeat difference.
Two passes cannot establish whether small differences are repeatable.
No Lean process runs during regular vet. Search budgets remain 32 executions
of 16,384 steps, 4,096 structural steps and a nesting limit of 80. These
project results are ordinary vet verdicts. They do not imply that the
whole projects fit the proof subset.

## Regression checks

All 1,193 selected Python tests and 153 Rust library tests passed, with
no skips. The selection covers the project, vet, lifetime, cleanup budget,
unverified reporting and assertion hygiene suites. Lean 4.36.0 checked the
release comparison and the saved example certificate. Lean 4.33.0 also
checked both models and the 82 source cases against a development build.

The regular shell command reported safe for the guide program, a deferred
slice rebinding and `poker`. It returned exit code 3 on both deliberately
invalid reads. The named-result control also retained an unverified leak
notice. Its trace shows the release before the invalid read. Vet stops
exploring on a confirmed violation, so that trace alone cannot discharge
a cleanup obligation across all paths.
