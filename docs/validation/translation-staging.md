# Core 8.9 · Compile-time execution and reconstruction

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Progress](translation-progress.md) ·
[Lean cases](../../tests/translation_staging.lean) ·
[Generated, native and editor tests](../../tests/test_translation_staging.py) ·
[Using the four modes](../comptime-modes.md)

## Claim

Given a resolved program, which calls must run while compiling, which may
remain at runtime and what value reaches the caller? The source model
selects requests in evaluation order, observes the selected procedure and
reads its typed result. The target model discovers work, checks admission,
uses an execution helper or a committed result, then emits a literal or a
constructor. The proof compares those paths, including failure and pending
execution.

[`ThorStageProgram.composition`](../../proofs/ThorStageProgram.lean)
equates the two ordered result streams for arbitrary plans, enabled or
disabled reuse, arbitrary cache responses and a store satisfying the
publication invariant. `closed` starts with an empty store. Only requests
which reach the launch decision need an admitted source image. A refusal,
failure or pending result ends the prefix.

`delivered` traces a success, including a cache hit, to a successful
source call. It identifies the returned value, its type, shape and logical
contents, then proves that executing the emitted representation recovers
that value in any caller pool. The result includes the number of new
backing blocks. `failure` preserves a failed launch at the request site.

## How the checks compose

1. [Demand](../../proofs/ThorStageDemand.lean) checks the mode, debug
   policy, host, barriers, specialization, inputs, effects, result family
   and allocator effects against `ThorSemantics.selectPhase`. An explicit
   request and a constant binding are independent facts. A preparation
   failure permits fallback only for a speculative ordinary procedure.
2. [Discovery](../../proofs/ThorStagePlan.lean) proves that a traversal
   carrying a pending suffix visits the source requests exactly once in
   order. A type query admits no requests. A known choice drops the
   unselected arm. A runtime choice retains explicit requests in reachable
   arms and suppresses speculation. First-match alternatives keep testing
   after an unknown label. A later certain match excludes the suffix.
   `prediction` and `fixedChoice` allow unknown operands to change arbitrary
   state or fail. Knowing the truth of a Boolean expression leaves the
   guard's runtime effects intact.
3. [Admission and execution](../../proofs/ThorStageProgram.lean) use the
   8.7 source specialization, the 8.8 graph and contract checks and the
   8.6 execution histories. The target needs the same call site, callee,
   profile, argument pack and result types. A mandatory error precedes
   cache lookup. Both histories agree at every call and loop depth.
4. [Execution outcomes](../../proofs/ThorStageExecute.lean) distinguish
   a suspended observation from a trap, cancellation, crash, malformed
   payload, size limit or expired deadline. Zero disables the deadline.
   A completed history stabilizes. Without interruption a divergent history
   stays pending at every depth. Execution failure cannot become a runtime
   retry. An optional secondary result is discarded only after checking
   the entire result type list.
5. [Snapshots](../../proofs/ThorStageSnapshot.lean) read the selected
   cells of live helper storage, including offset views, nested records,
   nil, zero-width elements, text and dynamic capacity. The accumulator
   writer agrees with the structural read for every suffix. Typed logical
   data crosses the boundary. Reference cells are interpreted through
   descriptors so helper addresses do not become caller addresses.
6. [Reconstruction](../../proofs/ThorStageMaterial.lean) proves a read
   after construction in arbitrary surrounding storage. Every issued
   block is fresh. Two uses get disjoint blocks, even for the same packet.
   Updating one leaves the other intact. Constants require a static
   representation. A runtime use of owned data runs a new constructor.
7. [Reuse](../../proofs/ThorStageCache.lean) checks structural identity,
   type, shape and correspondence to a committed success. Every transitively
   imported unit needs a unique policy and every declared file observation
   must be present, including observed absence. Publication preserves the
   invariant from an empty store. A stale or changed packet misses. A hit
   skips the producer. Repeated reads can bypass, evict or skip publication.
8. [Scheduling](../../proofs/ThorStageSchedule.lean) preserves the prefix
   and the store invariant after each dispatch. A separate batch check
   requires positional key agreement and acceptable results. It excludes
   missing, extra and reordered jobs. A key alone cannot certify a value.

## Scope of the guarantee

- The source and target share resolved guards, complete typed paths,
  effects, inputs, specializations and the description of each live
  value's layout. The model checks consistency at these interfaces.
  Discovering all such facts from source and pairing them with the right
  emitted code remain production obligations.
- The cache theorem starts from a sound store or the empty store. It
  compares logical keys and packets. It assumes the dependency list covers
  actual reads and that a key fixes the helper environment. Physical
  encoding, hashes, on-disk atomicity and native process handling still
  need an implementation correspondence proof.
- Equality of complete streams fixes the resource observations. A hit
  need not take as long as a new launch. `retimed` proves the committed
  value agrees with the uninterrupted source observation even when a
  fresh launch would now time out. Resource events are inputs to the
  model. Loop and call observation depths are proof indices.
- The snapshot model uses the resolved active shape and logical scalar
  cells. Big-number arithmetic, formatting, comprehension and worker
  instructions are covered by [8.10](translation-helpers.md). [8.11](translation-projects.md)
  derives project membership and file scopes from normalized inputs.
  The Rust frontend, scheduler and renderer, the driver and arbitrary
  feature composition through final Odin remain for 8.12–8.13.

## Reproduction

Run `python3 tools/check_vet_proof.py` and
`python3 -m unittest tests.test_translation_staging`. The independent
matrix varies phase selection, storage eligibility, lazy control flow,
guard effects, resource events, heap spans, reconstruction and cache
identity. Fixed cases include deliberately incorrect decisions, changed
profiles, changed data, incomplete dependency manifests, out-of-order
batches and a later invalid task behind a refusal.

Native checks compare results and emitted Odin with and without cache
reuse. They cover normal checks, disabled assertions, unchecked release,
all four policies, generic calls, nested owners and configuration edits.
The editor checks preserve the original diagnostic location and verify
that a corrected buffer clears the error.
