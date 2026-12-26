# Typed Thor and Odin expressions

[Core 2](translation-core.md) gives the [Core 1 contract](translation-boundary.md)
two independently executable languages. The input is a resolved expression
region and its signature. The output is a tree of typed Odin operations.
The theorem covers every tree in the grammar below that passes the source
judgment. It does **not** yet cover parsing, the shipping Rust emitter,
serialized Odin or a native executable.

## What passed the kernel

| Claim | Evidence |
| --- | --- |
| Every accepted source has a target with the same interface, and every permitted call has a permitted outcome. | [ThorTyped.correct](../../proofs/ThorTypedBridge.lean) instantiates `ThorBoundary.Correct` on the actual result of the model builder. |
| Every rejected source gets a diagnostic and no target. | `rejection` distinguishes an invalid interface, an ill-typed body and a result mismatch. This covers the model's judgments. Compiler wording and locations remain separate. |
| Every well-formed signature has at least one caller. | `inhabited` constructs a call with scalar arguments and live views sharing a backing array large enough for the largest required extent. No target facts enter this construction. |
| Lowering preserves type inference and complete behavior. | `typing` proves equality of the two inference results. `execution` proves equality as actions on **all** intermediate states for a fixed environment. This includes effects preceding a stop. |
| A shared internal error cannot make the result look correct. | [Results.both](../../proofs/ThorTypedResults.lean) rules out a malformed operation and checks the type of both fallthrough and early results for every valid source and accepted input. It does not claim that a checked bounds failure is impossible. |

The result typing proof uses argument identity and extent evidence where the
code actually reads them. The proof allows an out-of-bounds operation to
stop. In unchecked mode the model labels an invalid access as undefined.
That label marks the end of the specified native domain. Comparing two such
labels gives no guarantee about the behavior of a native unchecked access.

## What the two languages share

[ThorTyped](../../proofs/ThorTyped.lean) defines data, external contracts,
storage operations and the observation vocabulary. Neither interpreter imports
the other. A candidate carries no claimed result, derivation or source tree.

- A key identifies package, declaration and specialization. Entry, parameter
  and import keys must be distinct. Calls use a closed list of word-to-word
  imports. A body cannot read, write or call outside the declared effect
  permissions. Projecting a view inspects its header without loading a cell.
- The interface fixes parameter order, result type, size and alignment.
  Signed words and internal places use the configured four or eight bytes.
  Flags use one byte. A view has two words, aligned to one word. Unit has
  no payload. These are logical layouts for this fragment. A fixed array
  appears as an addressable view with an exact element count.
- Inputs must supply the right keys, types and arity. Integers and stored
  elements must fit. Each view borrows a live generation, has a backing
  array and fits within it, including an empty view at the end. Aliases
  may observe the same cells at different offsets and with different
  permissions. A place names a generation and an absolute element index.
  Only a writable view can produce a destination. Places, absent endpoints
  and owning headers cannot enter through the parameter list.
- A region has one effective word size, indexing policy, bounds policy,
  assertion policy and type-assertion policy. The latter is reserved for
  dynamic casts. Changing it cannot disable an ordinary assertion here.
  Eliding an assertion skips its operand at execution. Both branches and
  elided operands still undergo static checking.
- An import receives its identity, argument and prior event history. It
  may return a wrapped word, trap, run silently forever or emit an infinite
  stream of outputs on its channel. Both languages use the same arbitrary
  environment. It cannot inspect private registers or mutate storage.
- Observations distinguish normal completion, early return, a site and fault,
  and divergence. They retain the resulting world and the ordered calls,
  replies and writes. A divergent computation has a finite prefix followed
  by silence or a stream indexed by the natural numbers. `coherent` shows
  that observing for longer extends the previous prefix. No time limit or
  empty set of outcomes stands for an infinite execution.

## How the pilot forms lower

[ThorTypedSource](../../proofs/ThorTypedSource.lean) and
[ThorTypedOdin](../../proofs/ThorTypedOdin.lean) each define syntax, type
inference, program validity, evaluation and an interpretation of
`ThorBoundary.Meaning`. [ThorTypedBridge](../../proofs/ThorTypedBridge.lean)
contains the only lowering between them.

| Source form | Obligation in the target |
| --- | --- |
| Literal and computed intervals | Evaluate the value, low and high in order, even on a lower miss. Choose the correct upper comparison and negate the entire predicate when requested. Reuse `ThorTranslation.endpoints`. |
| Comparison switch | Save the selector, evaluate successive parameter bounds with optional imported transformations, choose the first matching arm number or the fallback. Reuse `ThorTranslation.comparison`. |
| Signed subscript | Capture the base before the index. Load after index effects or return the exact writable place. Widen and adjust once under Thor indexing, retain the original index under native indexing. Reuse `ThorTranslation.location`. |
| Constant subscript of a fixed array | Require the declared extent, prove the adjusted literal is in range and check the actual argument length. Emit a direct native index. |
| Slice | Capture the original header. Save each present bound once, low before high. Default to zero and the captured length. Preserve root, offset and permission. Reuse `ThorIndexProgram.operands` and `ThorTranslation.slicing`. |

Word and flag literals, parameter lookup, negation, conditionals, scalar
calls, a single store, assertions, sequencing and early returns compose these
forms. Each store resolves its destination before evaluating the right side.
The target checks that each requested bound register is initialized exactly
once. Both register orders can be well typed. The `ordered` theorem proves
that the actual lowering chooses the source order, including in the presence
of a fault, a return or divergence.

## Regression checks

[The tests](../../tests/test_translation_typed.py) build invalid source
and target programs separately. Five kernel-checked counterexamples refute
refinement for reversed captures, omitted normalization, an exclusive
upper comparison substituted for an inclusive one, a relocated assertion
failure and a missing assertion. The reversed captures produce the **same**
view and different traces.

An independent Python oracle checks 10 element positions and 121 endpoint
pairs in each of four policy combinations against **both** interpreters.
The native fixture combines a write through one alias, a read through
another, negative indexing, a slice, an interval and a first-match switch.
Run it with checks enabled, assertions disabled and unchecked release flags.

```sh
python3 tools/check_semantics.py
python3 tools/check_vet_proof.py
python3 tools/test_compiler.py --match '^tests\.test_translation_typed\.'
```

## Composition

[Core 3](translation-flow.md) proves replacement in nested expressions and
extends this model with loops, simultaneous updates, allocation, transfer,
relocation, cleanup and unwinding across calls. Core 2 alone has no user-defined
call bodies, nil views without backing, dynamic casts, general pointers,
concurrency or interleaved infinite heap effects. The proof quantifies over
the represented expressions and environments. It cannot justify giving a
production rule credit for a translation that has yet to be connected to
these terms. The [coverage inventory](translation-coverage.md) therefore
records these lemmas as supporting results.
