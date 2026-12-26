# Core 8.8 · Permissions, lifetime and ownership

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Progress](translation-progress.md) ·
[Lean examples](../../tests/translation_permissions.lean) ·
[Independent cases and native tests](../../tests/test_translation_permissions.py)

## Claim

Take a resolved, typed 8.7 program with its storage origins, complete
ownership paths, possible call targets and specialized contract interfaces.
The permission pass either reports a mandatory error or erases the checks.
For admitted paths, erasure preserves which storage can be used, the order
of argument effects, the returned allocations and the caller's remaining
ownership. A pure function cannot pay a result obligation by handing back
an input. It must produce a live, whole owner for each allocated component.

The statement has two directions. `ThorPermitProgram.accepted` requires
both a valid effect graph and a successful 8.7 source request. Together
they guarantee the same program, call and packed arguments on the target
side. Conversely a successful target build establishes both premises.
`mandatory` gives a particular rejection for an invalid graph under every
runtime configuration. A failed type or link request is a separate outcome.

`composition` follows the selected specialization to its installed body,
contract identity, result mode and checked paths. It then applies the
8.6–8.7 history theorem at every pair of call and loop depths. The
separate `handoff` theorem takes a pure normal path, the caller's live
owner inventory and disposal authority. It proves input retention,
the caller's post-call inventory, and equality of the untagged, promoted
result tree with distinct destination roots. The execution history and
ownership path must describe the same invocation. See the boundary below.

## Why result timing matters

A native procedure takes its return snapshot before unwinding. A pure
function returning an owned tuple reads its backed slots after user defers,
including scalar siblings. The 8.7 installer previously left the promotion
bit at its default for every procedure. That was visible in the formal
model even though native Thor already selected the late result.

The regression computes a tuple containing a slice and a scalar. A deferred
write changes the slice element to 7 and a second one changes the scalar
from 3 to 5. Native Thor returns `[7] 5`. The Lean test makes the difference
observable at the scalar slot in both histories. Forcing the early mode on
that pure result fails the graph check. In the ordinary procedure control,
only the element changes and the scalar stays 3. A deferred write through
an existing reference differs from rebinding a result slot.

## Repeating an owned result

A pure function can allocate one slice `a` and return `[2][]int{a,a}`.
The two occurrences must have equal initial values and independent lifetimes.
The earlier draft rejected the second occurrence. The checked rule now
distinguishes the roots read from the function’s scratch storage from the
roots delivered to the caller.

`route` checks the occurrences in traversal order. The first can detach
the original owner. Each repeat requires fresh backing with the same shape.
The output checks reject a reused slot, an existing caller allocation,
and a changed extent or generation. The promotion proof preserves the
payload tree, identifies the detach and copy positions and counts distinct
destination roots. Returning `a[:]` still fails the whole-owner check.
An ordinary procedure cannot transfer the same caller-owned argument twice.

The native regression mutates the first row, checks the second and deletes
both rows. It runs at runtime and with a result reconstructed by `#run`.

## How the checks compose

| Module | Result |
| --- | --- |
| [Access](../../proofs/ThorPermitAccess.lean) | The 8.1 projection and write demand agree with the declarative restriction on a binding. The 8.7 field layouts agree. A live generation, authority, compatible loans and worker access are required. A pure body may write local state and read borrowed inputs. Rejections carry a use and declaration site. |
| [Storage](../../proofs/ThorPermitStorage.lean) | A live logical generation maps to a concrete 8.4 backing object. Reads have the right extent. The permission judgment supplies the store precondition. Splice and cell copy agree across any list of admitted stores, including overlaps, and preserve the representation. |
| [Contracts](../../proofs/ThorPermitContract.lean) | The checker constructs siblings from the entire argument list. Every input sees one consistent post-call generation. It checks active and inactive guards, declared view origins, one use per destination and distinct owned results. Draining consumes independent rows and retains the table. |
| [Owners](../../proofs/ThorPermitOwners.lean) | A whole-owner ticket and a full-length view are different. Move and resize advance the epoch. Raw target operations address slots without ticket checks. On an admitted transition they produce the same logical state. Unpacking a return from just its slots recovers the declared tree. Named owners must be disposed of or transferred. Anonymous scratch left over at a pure return can be reclaimed. |
| [Flow](../../proofs/ThorPermitFlow.lean) | Source deferred suffixes and the target stack agree on order. The stream for each input must match its access history and terminal action. Nonreturning prefixes owe their executed accesses. Normal returns also owe cleanup, ownership and the declared results after unwind. |
| [Caller](../../proofs/ThorPermitSession.lean) | Each prior alias to released or transferred storage expires. Returned views survive on their permitted roots. A stored or forwarded owner replaces its old generation. A fresh output requires a virgin logical slot. The caller inventory stays live and unique across arbitrary chains of checked calls. |
| [Specialization graph](../../proofs/ThorPermitGraph.lean) | Fold the specialized field layouts for inline arrays and records, match output obligations and a conditional transfer's Boolean status, then check all supplied paths and every possible callback target against the shared ABI. Purity carries through any finite chain of recursive edges. A known nil call is distinct from missing targets. |
| [Program](../../proofs/ThorPermitProgram.lean) | Enforce the graph before selecting a target. Resolve the exact ABI and body, including the late snapshot policy. Link legal paths to the earlier observations and prove the pure handoff rule. |

## What remains assumed

- This is a resolved effect model. The code body and ownership paths are
  paired inputs. No theorem yet extracts a complete set of paths, events
  or callback targets from arbitrary source or from an arbitrary 8.6 body.
  The graph checks every supplied branch. It cannot detect an omitted
  branch, a misclassified origin or an unreported effect. Loops require
  complete summaries of reachable states and nonreturning prefixes.
- The caller must supply valid input storage and accurately identify
  ownership, lexical cells, aliases, loans, live workers, empty destinations
  and logical generations. The storage theorem assumes an injective mapping
  to backing objects with the stated extents. The owner machine tracks
  payloads at the ownership boundary. Element mutations use the separate
  8.4 store theorem. Matching the two descriptions to actual object bytes,
  allocator behavior and native lifetimes remains a production obligation.
- Inputs and results use resolved field identities in declaration order.
  A row drain expands into a retained header and per-row obligations.
  The shape check counts inline, statically described components and allows
  extra input obligations for expanded rows. A supplied depth witness must
  suffice to expand by-value layouts. Pointers stop expansion. Arbitrary
  cyclic results, optional empty descriptors, dynamic sets of nested owners
  and foreign or opaque representations still need suitable descriptions.
  Worker checks use outstanding access summaries. They do not prove a
  scheduler or foreign code correct.
- Diagnostic reasons and sites are modeled. Exact native text and spans
  have regression coverage. The Rust checker, syntax extraction, printing
  and delivery remain for 8.12–8.13, along with the evidence that all these
  descriptions agree. The 189 open production obligations are unchanged.

## Reproduction

Run `python3 tools/check_vet_proof.py` for the cumulative Lean audit and
`python3 tools/test_compiler.py --match '^tests\.test_translation_permissions\.'`
for the 8.8 tests. The matrix includes 144 access combinations, 80
conditional transfers, 32 overlap cases, 64 cleanup and result choices
and 81 placements of repeated owners.
The fixed regressions also change an event's order, remove cleanup, duplicate
or redirect a transfer, alter a target set, retain a stale alias, swap
snapshot modes and try to pass a view as an owner. A raw release would
succeed for the last case, so the mandatory source check is essential.

The native tests build each example with normal checks, disabled assertions
and optimized unchecked settings. They compare cold and cached Odin output
and use Python to check results and diagnostic locations. For two named
allocations, the native matrix also builds all 16 combinations of deferred
deletes and returned rows. Exactly four satisfy both obligations. Invalid
programs are compiled only.
