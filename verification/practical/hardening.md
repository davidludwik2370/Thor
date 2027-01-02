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
That layer cannot discover an omitted exit or prove that Odin ran a recorded
release. The new results leave the [language-wide counts](../../docs/validation/translation-status.md)
and [production obligations](../phase3/production-inventory.json) unchanged.

The [priority 5 extension](obligation-review.md) derives those dispositions
from finite call and caller traces. Its [balance theorem](hardening/HReturn.lean)
proves that the released and forwarded owners account for all saved results.
The supplied trace still needs to describe what the compiler actually did.

## Stage 1 · Deriving branches and early exits

The [paired proof roadmap](../phase3/paired-proof-roadmap.md) starts one
step earlier. Each modeled callee now supplies a structured body. For example,
if a switch arm falls through, its local cleanup runs before the next arm.
That arm executes even when its own selector would be false. A return inside
it skips the switch continuation and still unwinds the enclosing scopes.

* [Control](hardening/HControl.lean) defines small steps with a continuation
  stack. `returnSnapshot` proves exactly which registrations are pending at
  any return across an arbitrary stack. Intervening statements are skipped.
  The existing return checker saves the result first and executes the pending
  actions in reverse registration order. Abrupt stops finish at the prefix.
* [Explore](hardening/HExplore.lean) distinguishes fixed conditions, stable
  input facts (including negation) and a fresh choice on every dynamic visit.
  `exactRows` relates the symbolic search to individual runs at any depth.
  `frontier` characterizes unfinished work by an actual executable prefix.
  `completePaths` gives both inclusions between finished rows and reachable
  outcomes when the search has no frontier.
* [Route](hardening/HRoute.lean) derives normal exits and stopped prefixes.
  `exact` rules out both missing and invented paths at the level of set
  membership. `refusal` characterizes an incomplete traversal or a branch
  without a destination. `accepted` and `replay` apply the earlier storage
  and ownership results to every execution of every selected target, including
  answers from a sound cache.

The model requires an explicit block wherever a scope owns cleanup. Guards
marked stable must actually be stable. Loops use labeled transfers with a
post step, and a failed test exits the loop. The model explores finite paths
up to a caller-specified depth. A longer possible execution precludes a
positive answer from this checker. Thor's own loop analysis can also use
summaries. The depth parameter here is independent of production limits.
At least one normal exit is required by the linked ownership checker.

The Rust compiler still has to produce the intended body, guards, target set,
resolved operations, caller continuation and read dependencies. A target
missing from that input is outside this result. The [compiler checks](safety-evidence.md#branch-and-early-exit-comparisons)
sample this correspondence separately. These proofs do not cover arbitrary
source parsing, all runtime effects or the native implementation of cleanup.

## Stage 2 · Nested aliases and growth

Consider a dynamic array of slices. Saving `child := rows[i]` copies the
child's header. Saving `prior := rows[:]` copies a view of the outer
allocation. When the outer allocation moves, reading `prior[i]` is invalid.
The independent `child` can still be read while **its own** backing is
live. If the outer allocation stays put and the program overwrites slot
`i`, reloading through `prior` sees the new child. The saved child still
names the old one.

* [Projection](hardening/HProjection.lean) represents a view by its
  generation, element offset and length. A successful probe is equivalent
  to a derivation that checks bounds and liveness at every level. Subviews
  compose by addition of their offsets. A write changes one header cell.
  Unaffected routes keep their result, including routes to a shared child.
* [Growth](hardening/HGrowth.lean) treats the current growable header
  separately from saved views. Within capacity the backing stays put.
  Beyond capacity the allocator can fail, grow in place or move. The model
  distinguishes preserving length on reserve, clearing newly exposed slots
  on resize and writing a single appended element. Shrinking alone preserves
  an older slice's tail. Re-expansion can clear reused slots even when the
  request for more space fails.
* [Alias](hardening/HAlias.lean) proves preservation of independent paths and
  of a retained prefix through the current header. A retired generation never
  becomes readable again. `commonRoom` calculates a bound across two branches.
  `batch` proves that consuming up to that bound preserves the backing without
  needing an exact insertion index. `histories` relates the optimized capacity
  check to every possible allocator response through any finite sequence.
  `coverage` checks every completed Stage 1 path and every such sequence for
  the supplied next read. A depth cutoff or invalid transfer cannot pass.
  A stop has no successor read. The earlier route check handles its prefix.

The model uses already resolved storage generations, correctly sized views,
typed cells and mathematical sizes. It assumes a valid current header,
ordinary Odin dynamic arrays, single-element append and the stated allocator
outcomes. It does not infer object identity from raw pointers, model arbitrary
custom allocators, or prove the extraction of each path's buffer, requests and
read from Thor source. An out-of-bounds or absent element has no successful
read in this model. The project checker distinguishes bounds stops from
lifetime violations. See the [separate compiler checks](safety-evidence.md#nested-alias-comparisons).

## Stage 3 · Callback selection and specialization

Consider a callback variable that starts as a concrete reader of the first
argument. One branch replaces it with a generic reader of the second argument.
Both can run. A copy made before the branch still calls only the first reader.

* [Specialization](hardening/HSpecialize.lean) matches structural type
  patterns against a supplied signature. Repeated occurrences of a type
  variable must agree with one another and with captured bindings. The
  variables must cover exactly the declared slots. `solve` and `unique`
  show that resolution succeeds exactly for a solution and identifies a
  unique key containing the declaration and its ordered type arguments.
* [Selection](hardening/HSelection.lean) follows stores, copies and
  replacements along the paths from Stage 1. `collected` characterizes set
  membership. A successful collection contains exactly the keys reachable
  at a normal call. A stopped path contributes none. `refusal` covers
  unfinished exploration, invalid paths and unresolved selections, including
  nil at the call. A checked nil trap can be represented as an earlier stop.
* Given a valid storage entry, `coverage` links a successful check to a
  body for every selected key. Each body finishes exploration within the
  supplied budget and satisfies the earlier route checks on every modeled
  outcome. The [controls](hardening/HSelectionChecks.lean) exercise missing
  bodies, conflicting substitutions and changes after a copy.

The model takes resolved locations, operation labels, normalized types,
declarations and the mapping to specialized bodies as inputs. It does not
derive them from arbitrary source or prove the frontend's overload and
constraint rules. [Compiler comparisons](safety-evidence.md#callback-comparisons)
check those inputs and the resulting decisions on a finite set of programs.

## Stage 4 · Composing checked calls

Suppose a function reads the first of two buffers and returns two new
buffers with a scalar between them. A wrapper swaps the arguments and
forwards the results in reverse order. The original second buffer must be
live at the read. The first buffer the wrapper returns is the producer's
second allocation. The intervening scalar has no cleanup obligation.

* [Call frames](hardening/HCallFrame.lean) compute the callee's entry from
  the caller's operations and actual argument locations. The return uses
  the saved positions and the heap **after** deferred cleanup. Other caller
  cells retain their original bindings. The checker requires a matching
  layout and tracks old generations through replacement. `discharge` proves
  each returned generation occurs exactly once among retirements or
  forwarded owners. Retiring a replacement cannot pay for the original.
* [Composition](hardening/HCompose.lean) proves this for arbitrary finite
  stacks of modeled callers. `coverage` starts from a valid outer entry and
  an accepted check. It derives the entry at each level, applies Stage 3 to
  every selected specialization and checks the same stack on every normal
  return. Stopped paths must have safe prefixes. They do not resume callers.
  `demand` derives liveness for a selected entry read at the mapped location.
  `scalarExit` shows that when the outer caller returns only inline values,
  the live generations after return are exactly the ones live on entry.
* [Controls](hardening/HComposeChecks.lean) include a missing target, stale
  read on a stopping path, duplicate cleanup, borrowed result, scalar holes,
  caller-local replacement, six forwarding layers and insufficient fuel.

The frames describe one nested call chain. Each wrapper has a supplied
prefix, parameter map and continuation in execution order. The selected
body can branch. Extracting those frames from arbitrary syntax, proving
termination and modeling all nested object graphs remain outside this
result. The [compiler comparisons](safety-evidence.md#composition-comparisons)
exercise the connection to Thor source.

## Stage 5 · Incomplete paths and vet limits

[HLimits](hardening/HLimits.lean) starts from the structured transitions of
Stage 1. `schedule` proves that expanding a state into a tree preserves the
ordered outcomes of the earlier search, including unfinished paths. A known
test consumes no fork. A split consumes one attempt before either child.
`firstWitness` and `witnessWindow` characterize exactly which feasible
candidates occur in the visited prefix. A candidate in a queued sibling
cannot decide the verdict. `violation` connects a reported candidate to a
terminating execution under some input.

`complete` characterizes one method finishing within its allowance. The
tree must fit, no path may need another transition, and the method must
clear every reachable outcome. `safe` requires a valid start, no witnessed
violation and at least one complete method. A second method can start at
the same root with its own allowance. `noStitch` rules out combining two
partial methods even when their successful parts cover different branches.
`ownership` instantiates both methods with the earlier storage checks.
Given valid storage at entry, acceptance implies the modeled ownership
postcondition on every normal exit and safe prefixes on stopped paths.

`bypassExact` characterizes the additional local evidence for a skipped
statement. The path proof must be exhaustive and the pending finding must
refer to one site. At least one observation is required, and every visit
must jump past the site. [Controls](hardening/HLimitsChecks.lean) include
an empty history, both orders of mixed visits and a cutoff before cleanup.

The theorem takes the structured program and the classification of leaves
as inputs. Its transition and attempt budgets are mathematical parameters.
The [compiler comparisons](safety-evidence.md#limit-comparisons) check the
Rust counters, feasibility decisions, control transfers and structural
restart separately. Production step costs and arbitrary source extraction
remain outside this proof.

## Stage 6 · Evaluation order and early exits

[Operand semantics](hardening/HOrder.lean) evaluate source expressions directly.
The target machine uses a value stack, branches and a fresh stack for each
generated helper. For any expression in this model, starting state, stack and
continuation, `preserve` gives the same value or stopping site, shared cell and
ordered events. Repeated occurrences of the same identifier remain separate
events. An exit skips the remaining operands and the caller's continuation.
The named result retains its saved value on failure and the deferred event
runs once at the end. A type witness emits no events.

The [controls](hardening/HOrderChecks.lean) cover both interval endpoints,
negated membership, literal membership, right-associated powers, fixed
array and borrowed slice reductions, and positional arguments. The
[independent oracle](order_cases.py) uses ordinary arithmetic and explicit
trace prefixes. It predicts 384 observations from 12 expressions, four input
vectors, three possible failing operands or success, and two guard outcomes.
For example, when the first two comparisons already decide membership, a
failure in operand three must still leave the saved result and run cleanup.

[Compiler tests](../../tests/test_order_coverage.py) exercise these predictions
with ternary, switch and fallback expressions, both at runtime and in `#run`.
Three build profiles give 6,912 comparisons. Each compares the returned value,
failure site, changed storage and ordered effects. The status is checked inside
the program even with assertions disabled. Separate probes cover a checked
helper returning an independent slice, enum errors, optional result arity,
nested loop exits, per-operand `#branch_location` and exact diagnostic ranges.
The tests also change calls while preserving their values to check that an
extra evaluation or omitted cleanup is visible.

The proof assumes resolved operand rules and natural-number values. It does
not cover overflow, arbitrary heap aliasing, the selection of source rules
by Rust, or Odin execution. Its exit records a site. The next layer
connects that site to a destination and a return status.

### Mixed early exits

A single expression can contain exits to several destinations. For example,
the following test counts a valid score only when a limit is available.

```thor
if (score(i) or_return) in 0..<(limit(i) or_continue) {
    count += 1
}
```

A missing score returns immediately with the current count. The limit is
never requested on that path. A missing limit skips just this iteration.
An enclosing defer observes the original failing call, even when both
calls share a generated helper.

[Routing](hardening/HMixed.lean) collects possible sites from both arms of
a choice and all strict operands. It removes duplicate destinations while
keeping each label distinct. An early exit carries a nonzero route, its
original site and the return payload when applicable. Intermediate calls
propagate the packet unchanged. The caller consumes statuses from right to
left. Success bypasses every transfer. `fromExpression` proves that the table
derived from a modeled expression covers the actual failure and dispatches
to its destination with exactly its state. `scopes` and `lifo` cover the
cleanup order given the defers registered in the scopes being exited.

This proof takes resolved labels, per-site error values and the scope
boundary as inputs. It does not establish lexical resolution, the concrete
Odin representation or native cleanup. The [independent tests](../../tests/test_mixed_coverage.py)
check those boundaries. The [source oracle](mixed_cases.py) predicts the
trace for three choices at each of three sites, four cut points and both
guard outcomes. The [Lean grid](hardening/HMixedChecks.lean) executes the
lowered model for all 216. Direct and nested forms at runtime and during
`#run` in three profiles give 2,592 compiler comparisons. Other fixtures
cover two labeled loops, enum errors, multiple results, map reads, optional
values, temporary string cleanup, Unicode source columns and both LF and CRLF.

## What each part covers

| Rule and Lean file | Premises and guarantee | What still needs checking in production |
| --- | --- | --- |
| [Branch joins](hardening/HJoin.lean) | A chosen owner exists on its path. Any permitted read is live there. For a fresh merge of exact snapshots with all read tickets enabled, permission is equivalent to liveness on every selecting path. | The checker must retain the right alternatives and invalidate old tickets. A read confers no cleanup rights. |
| [Storage](hardening/HStorage.lean) | For any list of resolved header cells and operations, the merged check agrees with checking each path. Replacing backing storage retires the old generation permanently. Preserving backing retains aliases. Pending actions unwind last in, first out. | The compiler must distinguish copies from shared cells, resolve aliases at the right time and model actual allocator outcomes. Retirement needs a well-formed generation counter. Bounds, permissions and allocator behavior are separate. |
| [Summaries and moves](hardening/HSummary.lean) | Shapes distinguish scalars from independent whole owners. Adjacent results use disjoint fresh ranges. The caller must account for every owner exactly once. Given unique live authority per backing, a move from a live source preserves uniqueness. Refusal leaves it unchanged. | The caller supplies the freshness boundary, backing identity and success condition. Nested borrowed views and arbitrary callee bodies need separate evidence. The raw transition alone does not authorize a move. |
| [Dispatch](hardening/HDispatch.lean) | Given specialized keys, table bounds and target-specific records, saved values survive later writes. A live slice sees the updated slot. Unknown, nil, missing and empty evidence cannot certify a call. Every listed exit must pass. | Target discovery, substitutions and enumeration of normal exits must be complete. This checks pending actions and final results, excluding unrelated body effects. |
| [Resolved traces](hardening/HExecution.lean) | Checked operations use live generations and preserve entry storage. A local generation can be retired at most once. | Determine actual header cells and growth outcomes. |
| [Return accounting](hardening/HReturn.lean) | Capture results before deferred cleanup, restore caller headers and derive distinct releases and forwarding from each continuation. | Represent all paths, result mappings and cleanup registrations. |
| [Linked calls](hardening/HLinked.lean) | Every selected target has a checked normal path, all its supplied paths pass, and stopping prefixes check accesses. Cache replay uses the current graph and calls. | Supply complete targets, prefix effects, reads and a sound initial store. |
| [Staging](hardening/HStage.lean) | Helper acceptance requires all roots and closure under dependency edges. On a finite closed graph with unique nodes and declared roots, at most one sweep per node suffices for exact reachability, including cycles. The whole check also rejects dangling edges outside the helper. | Discovery must include required imports, specializations, callbacks and contracts. Reachability alone says nothing about the value produced by `#run`. |
| [Cache histories](hardening/HCache.lean) | Nested tasks concatenate their actual reads, including absence. With sound initial packets, replay agrees with a fresh computation through writes, interruption, relocation, eviction or clearing. A failed read differs from observed absence. | All relevant reads must be captured. Options and toolchain identity must be in the key or observations. Filesystem atomicity, concurrent mutation and serialization are outside this model. |
| [Edits](hardening/HEdit.lean) | Sorted byte edits applied backwards match the forward specification, with ties in reverse application order. For untouched nonempty ranges, endpoint shifts preserve the exact bytes. Publication needs the original revision. A changed file invalidates packets that recorded its old bytes. | The edit selector must produce that order. The proof uses mathematical offsets and one file. UTF-8 boundaries, UTF-16 columns, zero-width points, edits inside a diagnostic and filesystem failures require separate checks. |

## Controls and compiler evidence

The release proof job replays **198 general theorems and 239 checked examples**.
[Controls](hardening/HChecks.lean) include a stale retry after a successful
move, an expired second exit, a missing staged dependency, a discarded nested
read and an edit that activates a previously unreachable call. All declarations
are checked with warnings treated as errors. The record includes the exact
statement of each theorem, source digests for the thirty-four modules and sixteen
imported modules, and each theorem's transitive axiom list. Only Lean's
`propext`, `Quot.sound` and `Classical.choice` are permitted.

The [Lean grid](hardening/HGrid.lean) must agree row by row with separate
[Python calculations](hardening_proof.py). Its 11,082 rows cover 216 mixed exits, 384 operand traces, 512
budget decisions, 504 jump histories, 480
[call chains](hardening/HComposeChecks.lean), 360
[callback selections](hardening/HSelectionChecks.lean), 576 [nested projections](hardening/HAliasChecks.lean), 18 buffer histories, 336 [structured branch programs](hardening/HBranchChecks.lean), 1,024 caller
handoffs (56 accepted, 968 rejected), 256 branch
and deferred-read histories, 512 result transfers, 1,024 saved or rebound
targets, 4,096 complete graphs, 512 partial graphs, 128 cache histories and
144 edit batches. [Return controls](hardening/HReturnChecks.lean) include
an invented release, mixed output positions, cached changes and an inhabited
example satisfying the linked theorem. The finite comparisons supplement the
general proofs.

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
python3 -m unittest tests.test_practical_hardening tests.test_mixed_coverage
```

To review a change, use `candidate --out <new-file>`. Compare the statements,
imports, dependency lists and observations before replacing the reviewed
record and its fingerprint.
