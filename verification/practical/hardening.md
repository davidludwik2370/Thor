# Stage 7 · Proofs for recurring compiler errors

[Roadmap](../phase3/hardening-roadmap.md) · [Theorem statements and dependencies](hardening.json) · [Replay](hardening_proof.py) · [Tests](../../tests/test_practical_hardening.py)

[Bridge.afterEdit](hardening/HBridge.lean) connects edits, cached computations,
staging, dispatch, deferred operations, branch reads and returned owners.
It takes four premises.

1. Publishing an edit to one file in a captured world succeeds.
2. Its original byte intervals are sorted, nonoverlapping and in bounds.
3. Every existing cache entry came from the same keyed computation in some world.
4. After any finite history of modeled cache operations, the request in the new world returns an answer.

The published bytes then equal reverse-order splicing. The graph and site
records agree with fresh reads in the edited world. A positive helper answer
covers every reachable site. A positive whole answer covers every listed
site and every reachable site. Each covered call has a possible target,
excludes nil, and has nonempty exit evidence for **every** possible target.
For each supplied normal exit, pending actions use live storage in reverse
registration order. Returned owners have the expected positions, are fresh
and live after cleanup, and each is accounted for exactly once by release
or forwarding.

This is a theorem about those mathematical operations. The graph, resolved
addresses, key identities, result shapes, exit records and reads are inputs.
Proving that Rust constructs them faithfully for every source program remains
open. In particular, a recorded disposition describes what a caller does.
The model cannot discover an omitted exit or prove that Odin ran a recorded
release. The new results leave the [language-wide counts](../../docs/validation/translation-status.md)
and [production obligations](../phase3/production-inventory.json) unchanged.

## What each part covers

| Rule and Lean file | Premises and guarantee | What still needs checking in production |
| --- | --- | --- |
| [Branch joins](hardening/HJoin.lean) | A chosen owner exists on its path. Any permitted read is live there. For a fresh merge of exact snapshots with all read tickets enabled, permission is equivalent to liveness on every selecting path. | The checker must retain the right alternatives and invalidate old tickets. A read confers no cleanup rights. |
| [Storage](hardening/HStorage.lean) | For any list of resolved header cells and operations, the merged check agrees with checking each path. Replacing backing storage retires the old generation permanently. Preserving backing retains aliases. Pending actions unwind last in, first out. | The compiler must distinguish copies from shared cells, resolve aliases at the right time and model actual allocator outcomes. Retirement needs a well-formed generation counter. Bounds, permissions and allocator behavior are separate. |
| [Summaries and moves](hardening/HSummary.lean) | Shapes distinguish scalars from independent whole owners. Adjacent results use disjoint fresh ranges. The caller must account for every owner exactly once. Given unique live authority per backing, a move from a live source preserves uniqueness. Refusal leaves it unchanged. | The caller supplies the freshness boundary, backing identity and success condition. Nested borrowed views and arbitrary callee bodies need separate evidence. The raw transition alone does not authorize a move. |
| [Dispatch](hardening/HDispatch.lean) | Given specialized keys, table bounds and target-specific records, saved values survive later writes. A live slice sees the updated slot. Unknown, nil, missing and empty evidence cannot certify a call. Every listed exit must pass. | Target discovery, substitutions and enumeration of normal exits must be complete. This checks pending actions and final results, excluding unrelated body effects. |
| [Staging](hardening/HStage.lean) | Helper acceptance requires all roots and closure under dependency edges. On a finite closed graph with unique nodes and declared roots, at most one sweep per node suffices for exact reachability, including cycles. The whole check also rejects dangling edges outside the helper. | Discovery must include required imports, specializations, callbacks and contracts. Reachability alone says nothing about the value produced by `#run`. |
| [Cache histories](hardening/HCache.lean) | Nested tasks concatenate their actual reads, including absence. With sound initial packets, replay agrees with a fresh computation through writes, interruption, relocation, eviction or clearing. A failed read differs from observed absence. | All relevant reads must be captured. Options and toolchain identity must be in the key or observations. Filesystem atomicity, concurrent mutation and serialization are outside this model. |
| [Edits](hardening/HEdit.lean) | Sorted byte edits applied backwards match the forward specification, with ties in reverse application order. For untouched nonempty ranges, endpoint shifts preserve the exact bytes. Publication needs the original revision. A changed file invalidates packets that recorded its old bytes. | The edit selector must produce that order. The proof uses mathematical offsets and one file. UTF-8 boundaries, UTF-16 columns, zero-width points, edits inside a diagnostic and filesystem failures require separate checks. |

## Controls and compiler evidence

The release proof job replays **54 general theorems and 43 checked examples**.
[Controls](hardening/HChecks.lean) include a stale retry after a successful
move, an expired second exit, a missing staged dependency, a discarded nested
read and an edit that activates a previously unreachable call. All declarations
are checked with warnings treated as errors. The record includes the exact
statement of each theorem, source digests for the ten modules and fifteen
imported modules, and each theorem's transitive axiom list. Only Lean's
`propext`, `Quot.sound` and `Classical.choice` are permitted.

The [Lean grid](hardening/HGrid.lean) must agree row by row with separate
[Python calculations](hardening_proof.py). Its 6,672 rows cover 256 branch
and deferred-read histories, 512 result transfers, 1,024 saved or rebound
targets, 4,096 complete graphs, 512 partial graphs, 128 cache histories and
144 edit batches. The finite comparisons supplement the general proofs.

The [ownership interactions](memory-differential.md#ownership-interactions),
[mutation controls](mutations.md#hardening-stage-6) and
[production correspondence](correspondence.py) exercise real compiler behavior.
Stage 7 fixed a discrepancy in [vet](../../rust/src/vet.rs). An insertion at
the exclusive end of a finding used to expand its underline. A nonempty
range now ends before that insertion. A point stays a point and follows it.
A Rust test constructs both boundaries directly. The
[CLI regression](../../tests/test_lifetime_vet.py) compares edited and freshly
computed primary and related locations with CRLF and non-BMP text under
three check profiles.

## Reproduce

Run the first command to rebuild the proof modules. The second checks the
pinned record offline. Only the release proof job and explicit development
commands run Lean.

```sh
python3 -m verification.practical.hardening_proof check
python3 -m verification.practical.hardening_proof recorded
python3 -m unittest tests.test_practical_hardening
```

To review a change, use `candidate --out <new-file>`. Compare the statements,
imports, dependency lists and observations before replacing the reviewed
record and its fingerprint.
