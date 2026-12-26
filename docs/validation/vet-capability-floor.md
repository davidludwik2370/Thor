# Vet capability floor, December 13, 2026

The [capability guide](../vet-capabilities.md) describes what users can
expect. This record separates the proved model from the implementation
checks. Measurements used macOS arm64, a release compiler and Odin
`dev-2026-10:8169255`.

## Repeat the checks

```sh
python3 tools/build_compiler.py
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/test_compiler.py --match 'tests\.test_(vet_capabilities|vet_source_bridge|vet_certificates|project_memory_verdict|project_map_ownership|contract_guidance|contract_tls)\.'
```

The [Lean development](../../proofs/VetAccess.lean) generates a Rust table
covering all 12 combinations of operation, validity and liveness. The
[dependency check](vet-ownership.md#reproduce-the-checks) includes the
model, the lowering proofs and the additional rejection proofs.

The [source bridge tests](../../tests/test_vet_source_bridge.py) deliberately
mismatch a proposed program and rehashed bytes. They also change binding
offsets, remove calls and cleanup, redirect reads, change a write into a
read and swap type specializations. Each change must prevent certification.
Structured buffers and [checked functions](vet-checked-functions.md) now
check the translation in Lean. The remaining model comparisons, including
worker protocols, test the compiler against the model separately.

The source comparison uses two independent four-element allocations and
varies the copied owner, released identity, order of operations, subview
bounds and index. The model predicts **safe**, **unsafe** or **undetermined**.
All 40 plans agreed with vet for both `int` and `u8`. Of the 80 source
programs, 56 verified, 16 produced unsafe traces and 8 remained undetermined.
The comparison now requires the precise verdict for each program. Previously
an unsafe trace and an inconclusive result both counted as uncertified.

`rejection_exact` relates the first definite failure to a separate predicate
over slots and views. An in-bounds read of released storage establishes a
fault. A checked bounds trap ends the path before the read. A partial release
of live storage or creating an in-bounds subview of dead storage leaves the
proof open. A later operation cannot turn either gap into a witness. The
straight-line witness rule stops at a fork because either arm could be
unreachable. Vet needs separate reachability evidence for branching code.

On December 12, one parallel invocation stopped in Odin with an internal array assertion.
An unchanged retry and a single-worker run both passed. The comparison
driver specifies one Odin worker. This leaves normal Thor settings intact.

## Regression controls

* A live subview can be used while an unrelated owner is released. A read
  through a released owner fails. An invalid checked index traps before the
  attempted access. Forming an in-bounds view of dead storage does not certify.
* Five independent branches can exhaust enumeration. The structural proof
  must succeed from the entry point on its own. Incomplete evidence from
  two attempts cannot be combined to certify a program.
* The switch regression makes the same 1,024-statement arm execute once
  or fifteen times. One visit fits the concrete budget. Repeated visits
  expose both the 16,384-step execution limit and the 4,096-step structural
  limit. The branch and nesting budgets remain 32 and 80.
* The project verdict is independent of leak diagnostics. The missing
  cleanup control retains its finding even though its accesses verify.

A local comparison against 243 small programs went from 146 safe, 96
undetermined and one unsafe to 237 safe, five undetermined and one unsafe.
Three open cases retained a view across dynamic growth and two retained a
map slot across insertion. These are selected examples, so the ratio cannot
predict coverage of arbitrary programs. The ten positive guide programs
also ran with checks enabled, with `-disable-assert`, and with
`-disable-assert -no-bounds-check -no-type-assert -o:speed`. An unchecked
execution is a compatibility check only. It cannot establish a safety verdict.

## Proof and compiler comparison on December 13

All 405 comparisons agreed. Alongside the 80 buffer cases, the
[ownership checks](vet-ownership.md#reproduce-the-checks) cover 48 borrow,
36 cleanup, 77 composition and 164 worker cases. A negative case must
produce the intended primary error. For example, the previous compiler
rejected a released worker argument but suggested waiting for a job.
The new comparison catches that incorrect reason even though the
compiler rejected the call in both versions.

[Cleanup evidence](vet-ownership.md#when-a-warning-can-be-removed) has a
separate check. All 511 histories of up to eight release observations
agree with the rule that every observed instance must be released. A
two-iteration source test leaves one, both or neither instance outstanding
and checks the leak report separately from the access verdict.

The previous compiler (`f3f6b08`) and the updated compiler reported the
same verdicts and diagnostics for 30 examples and 22 local projects. All
52 reported safe, with no leak findings or cleanup budget stops. The
median per-project change in elapsed vet time was +0.05% starting with
separate empty caches and +0.14% on the warm comparison. Each compiler
reused its cache across the projects. One pair per condition cannot
resolve a difference this small. The targeted regression run passed
1,388 distinct Python tests and 158 Rust unit tests.

## Whole projects on December 12

The 30 bundled examples and 22 local projects all reported safe on both
builds. Neither run reported lifetime or leak findings or cleanup budget
stops. The local projects are additional evidence outside the public tests.

| Measurement across 52 projects | Previous compiler | Updated compiler |
| --- | ---: | ---: |
| First paired pass | 74.53 s | 73.48 s |
| Repeat pass | 24.06 s | 24.07 s |
| Repeat pass, memory verdict stage only | 671.2 ms | 675.0 ms |

Each pair ran sequentially with alternating order and the shared bounded
cache. The repeat enabled compiler profiling. Wall time includes the backend
and process startup. The verdict stage includes checking the selected SDK.
These timings can detect a large regression, but a single pair of passes
does not establish a small speed difference.

The selected Python suites passed 1,191 distinct tests after the switch
budget fixture was updated. The Rust library passed 153 tests.
