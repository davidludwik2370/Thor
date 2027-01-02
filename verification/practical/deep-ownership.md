# Nested ownership, control flow and dependency edits

[Roadmap](../phase3/evidence-roadmap.md) · [Inputs and model](deep_cases.py) · [Runner](deep_run.py) · [Controls](../../tests/test_deep_ownership.py)

The fixed release panel runs 344 commands in 52 temporary project histories.
Those histories contain 16 generated function configurations and 36 pairs of
caller programs. Repeated commands test different compiler modes and cache
states. These counts describe a bounded test panel, separate from the local
application corpus and the Lean proofs.

## Reproduce

Use the repository's release compiler and Odin. Each history has a private
temporary cache and output directory. Only the observations and any first
difference per history are retained.

```sh
python3 tools/build_compiler.py
python3 -m unittest tests.test_deep_ownership
python3 -m verification.practical.deep_run show fn-15
python3 -m verification.practical.deep_run show caller-35
python3 -m verification.practical.deep_run run dist/validation/deep.json --jobs 3
python3 -m verification.practical.deep_run check dist/validation/deep.json
```

Use the same optional `--start` on all commands for another 16-seed window.
Function names use the absolute seed. Caller names remain fixed. The release
runner checks the default window against the selected compiler. Offline replay
recomputes the inputs, expected outcomes, host, Rust source identity and binary
digest. A failed history records its inputs, expected result, observed error
and preceding successful commands in a sibling difference file. Reproduce the
whole history for an edit-dependent discrepancy.

## What the checker must preserve

Each function dispatches through a reassigned callback and a polymorphic
forwarder. The result contains two owned rows, either in a record or in a
fixed array. The producer returns separate allocations or returns the same
row twice. In the latter case checked result promotion must give the caller
independently mutable rows. Both receive deferred cleanup. An alias mutates
the first row. Two nested loops combine deferred additions and doubling in
opposite orders. The test exercises both callback targets and three exits
from the inner loop, including a return before either scope unwinds.

The independent model composes complete iterations using the recurrence
`x' = 2*x + 2*y + d` with `d` equal to 1 or 2 according to deferred order.
An early return captures the value before the pending mutations. A separate
test interpreter using mutable cells and scope exits checks the closed form.
Each observation checks both `#run` and `#runtime` against this prediction.
Agreement between the two columns alone is insufficient.

| Check | Expected evidence for the default window |
| --- | --- |
| 60 native runs | 360 pairs of predicted values across 96 distinct base routes plus edits and repeats. All configurations run checked, assertion-disabled and optimized unchecked. |
| 48 invalid functions | Both transpile and vet must reject all 48. Missing cleanup, duplicate cleanup and an early release require their own codes and exact source sites. These inputs have no staged calls. |
| 44 positive function checks | Vet must report safe before and after changes, including repair after failed compilation. |
| 144 caller checks | 36 pairs of safe and unsafe programs, each observed twice. Reversing deferred read and rebinding changes which allocation is read on return, break and continue. Each unsafe trace must identify the same owner at allocation, release and final use, in order and at the expected sites. |

Only positive functions execute. The caller cases use vet alone. Package
histories change a callback body, reorder the deferred operations, and
restore the source. The entry file stays untouched during these edits.
Equal-length changes retain the original modification time. Clean comparisons
discard the entire temporary cache. Every command receives a clean output
directory. The tests check that a populated cache is available for reuse. They do
not observe which entries the compiler reads.

## Reduced regressions

* [Fixed arrays of slice headers](../../tests/test_project_fixed_storage.py) test that a type declaration requires no runtime initialization. A variable or an initializer using that type still requires a storage proof.
* [Repeated diagnostics](../../tests/test_fn_safety.py) test the cutoff on both sides of 16 reports. A skipped defer cannot establish that cleanup was missing. Strict checking retains the original fatal error. If a mode can filter the original error, it must still reject an outstanding named owner with an incomplete cleanup diagnostic. [TLS](../../tests/test_fn_safety_tls.py) checks the original read location and an unsaved repair.

The release gate checks specific finite paths. It does not prove arbitrary
loop depths, every callback specialization, or the absence of leaks inside
the implementation of a checked function.
