# Typed operations and composition

[Core 3](translation-core.md) extends the [typed expressions](translation-typed.md)
with statements. For every accepted region, the model generates a well-typed
target with the same interface. For any admitted input, external responses
and allocation policy, both machines agree after **every** statement step.
This includes all preceding effects when a later operand fails.

The main results are [`Flow.correct`](../../proofs/ThorTypedPaths.lean),
an instance of the [Core 1 contract](translation-boundary.md), and
[`Flow.Patch.preserves`](../../proofs/ThorTypedOccurrence.lean), which allows
individual replacements inside the generated code. Names here are in
`ThorTyped`. The theorem concerns typed operations. [Core 4](translation-extensions.md) maps these
operations to resolved extension rules. Core 5 concerns the production emitter.

## The two machines

[Source statements and target instructions](../../proofs/ThorTypedPrograms.lean)
have separate constructors and static judgments. A source region has a
signature and a finite tree. The source fixes sites, declaration identities,
operand order, loop targets, lexical scopes and resolved call bodies.
`Flow.compile` lowers expressions, converts jumps, and orders the operands of
headers, calls and protected regions for the target. `Flow.checked` and
`Flow.coverage` preserve scope checking and structural return coverage. Inactive
arms still undergo checking. A loop alone cannot establish that a result
is always delivered, since its body may never run.

| Source form | Target form | Required behavior |
| --- | --- | --- |
| Skip, perform, sequence | `nop`, `discard`, `block` | Continue only on normal completion. |
| Mandatory panic | `abortAt` | Stop at the original site in every assertion mode. Skip normal-exit cleanup. |
| Assign | `batch` | Capture destinations, then values, then store left to right. Require equal, nonzero arity. |
| Return a value | `snapshot` | Save the evaluated value before unwinding. A saved view still aliases its backing generation. |
| Branch | `test` | Evaluate one guard and execute only the selected arm. |
| Loop and labeled jumps | `header`, `toPost`, `leaveLoop` | Test on entry and re-entry. Fallthrough and matching continue execute the post step. Matching break skips it. Propagate other jumps and returns. |
| Register a defer around the remaining scope | `protect` | Run registered handlers in reverse registration order on fallthrough, return or jump. Restore the pending exit after successful cleanup. |
| Storage operation, scoped view | `mutate`, `pin` | Share the current heap. Capture the permitted range and permission at entry to the view's scope. |
| Direct call | `invoke` | Save arguments in order. Bind only the callee's parameters. Execute its handlers, then bind the returned word in the caller's continuation. |

A handler or loop post may have its own loops and calls, but cannot jump
or return out of the surrounding region. An abrupt exit while evaluating
a call argument prevents call entry. A trap, undefined operation or
divergent primitive stops ordinary unwinding. For example, if a handler
traps, its effects remain visible and the saved return never resumes.
An allocation refusal is a stop in this model. A library operation with a
recoverable failure result needs its own contract.

## Captures, storage and aliasing

[`Batch.once`](../../proofs/ThorTypedBatch.lean) proves the target's
continuation-based register saves equivalent to evaluating an ordered list
of actions once each, up to the first exit. `Batch.arity` ensures pairing
the lists loses no item. `Batch.simultaneous` holds for every equal arity,
including overlapping locations. `Batch.cancelled` excludes final writes
after a failed right-hand capture. Earlier operand effects stay in the
state. Writes themselves proceed in order and a later failed write has no
rollback semantics. `Batch.visible` identifies the updated cell through any
alias and preserves every other cell.

For example, start with `xs = [3, 5, 7]` and `ys = xs[1:]`. The assignment
`xs[0], ys[-1] = ys[-1], xs[0]` must yield `[7, 5, 3]`. Interleaving each
load and store would give `[7, 5, 7]`. With `xs[1], ys[0] = 8, 9` the two
places coincide and the final value is 9.

[`Storage.same`](../../proofs/ThorTypedStorage.lean) compares the existing
source heap operations with explicit target updates to the binding,
generation and payload tables. Logical storage slots are shared across
calls. A policy sees the request site, count and current state. It may
permit growth in place, require relocation or refuse the request.

- Creation requires a vacant slot and produces a fresh live generation.
  Growth in place preserves the length of an earlier view. Relocation
  retires the old generation. Refusal preserves the old heap and records
  the failed request.
- `give` hands off a binding, clears the old slot and keeps the generation
  alive. `take` transfers the contents to a fresh generation and expires
  old views. These are distinct model operations. Mapping a surface
  ownership annotation to either one requires a separate justification.
- Release requires a live owner. Conditional cleanup skips a cleared
  binding. An expired binding still fails a second release.
- `Storage.savedRange` proves that reborrowing a saved slice preserves
  its base and count and cannot increase write permission. Reborrowing
  must also check current liveness, backing storage and range. Reading
  the whole allocation through a subrange would give both machines the
  same wrong answer, so the range theorem and independent test expectations
  matter even when translation equivalence holds.

## Contexts and infinite executions

The [machines](../../proofs/ThorTypedSteps.lean) share the external oracle,
word and heap representation, event vocabulary, scalar call protocol and
individual branch, loop-entry and binding operations. Source and target
implement their respective dispatch, capture, mutation and continuation
unwinding. A step may evaluate a whole expression or assignment. Its
ordered effects are part of the result. A step count is a model observation,
not a native instruction count.

1. [`Contexts.replace`](../../proofs/ThorTypedContexts.lean) lifts local
   expression laws through every constructor on both sides. Rewrites can
   depend on the child path, including when two children have the same syntax.
   Preserve inference, the restriction on early exits and the action on
   every state. A target rewrite must also preserve whether a slice endpoint
   has a register.
2. [`Flow.step`](../../proofs/ThorTypedSimulation.lean) commutes with
   compilation on arbitrary cursors. This relates the current code,
   pending jump or result, entire stack, caller bindings, memory and events.
   `everyJoin` iterates this equality for every natural step count.
3. [`allPaths`](../../proofs/ThorTypedPaths.lean) equates the two observation
   functions, including pending signals and stack depths. Final states
   remain final. Divergence means no finite step is final, or a reached
   primitive explicitly diverges with a silent or productive tail.
   `recurring` and `runsForever` prove an infinite loop with exactly one
   cleanup event per iteration. No finite test cutoff implies divergence.
4. [`Flow.composed`](../../proofs/ThorTypedRewrites.lean) combines expression
   translation with a repeated local instruction rewrite. For example,
   complement a constant guard and exchange the arms. A local edit
   preserves the first transition, static validity and return coverage.
   [`Patch.paths`](../../proofs/ThorTypedOccurrence.lean) also allows
   distinct edits inside the same tree. It relates separately edited
   continuations and reconstructs the loop relation on every back edge.
   A loop guard may change when its action and static check agree.

## Scope and checks

Calls in this tree have finite nesting, word parameters and one word
result. Imported operations obey the Core 2 oracle contract. Loops may
execute indefinitely. The result leaves recursive call graphs, general
callbacks, aggregate calling conventions, recovering allocators, parallel
execution and rewrites that change the number of statement steps to
separate proofs. Equality of a modeled invalid access does not establish
memory safety or give native undefined behavior a meaning. The source
and target share some primitives, so those contracts also require review.
The [inventory](translation-coverage.md) gives these proofs supporting
status only.

[Regression tests](../../tests/test_translation_flow.py) check invalid
programs, individual step results, exact events, rejected accesses,
pending returns and nested replacements. Deliberately incorrect targets
include a sequential swap, reversed cleanup, a changed loop exit and lost
argument effects. A Python oracle checks both interpreters on all 625
combinations of two destinations and two values chosen from five indices
across two overlapping slices. A second oracle checks 64 combinations of
normal return, trap, silent divergence and infinite output in a callee and
its two cleanup handlers. It checks the exact event order, saved return
and current cell even if a later handler cannot run.

The 256 in-range assignment combinations also run
through the native compiler, with distinct tags for evaluation order, in
checked, assertion-disabled and unchecked release modes.

```sh
python3 tools/check_semantics.py
python3 tools/check_vet_proof.py
python3 tools/test_compiler.py --match '^tests\.test_translation_(flow|typed|evaluation)\.'
```
