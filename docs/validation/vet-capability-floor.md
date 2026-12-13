# Vet capability floor, December 12, 2026

The [capability guide](../vet-capabilities.md) describes what users can
expect. This record separates the proved model from the implementation
checks. Measurements used macOS arm64, a release compiler and Odin
`dev-2026-10:8169255`.

## Repeat the checks

```sh
python3 tools/build_compiler.py
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/test_compiler.py --match 'tests\.test_(vet_capabilities|project_memory_verdict|project_map_ownership)\.'
```

The [Lean development](../../proofs/VetAccess.lean) checks 11 theorems.
The dependency audit found only `propext` and `Quot.sound` among their
axioms. Lean 4.33.0 and 4.36.0 emitted the same Rust table. That table is
exhaustive over the 12 operation, validity and liveness combinations.

The source comparison uses two independent four-element allocations and
varies the copied owner, released identity, order of operations, subview
bounds and index. The model predicts **certified** or **uncertified**.
All 40 plans agreed with vet for both `int` and `u8`. Of the 80 source
programs, 56 verified, 16 produced unsafe traces and 8 remained undetermined.
Only the last two groups combined are compared to the uncertified set.
Independent tests check the exact verdicts and diagnostic positions.

One parallel invocation stopped in Odin with an internal array assertion.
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

## Whole projects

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
