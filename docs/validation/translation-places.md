# Core 8.4 · Assignments, indexing, slices and destructuring

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Expression interface](translation-expressions.md) ·
[Progress](translation-progress.md)

## The guarantee

For every finite assignment in the resolved model, lowering preserves its
outcome in every starting world. This includes the order of observable
effects and writes, the storage contents, the point of a stop, and the
prefix before a computation diverges. Destination expressions can alias,
call other operations, or change the storage subsequent expressions see.
No limit on the number of destinations or expression depth appears in the
proof.

For example, consider a mutable slice `s` initially viewing `[2, 3, 5]`.

```thor
s[0], s[-3] = s[-3] + 10, s[0] + 20
// [22, 3, 5]
```

Both addresses denote cell zero. Both loads see 2. The writes store 12
and then 22. Looking only at the final value would miss an extra read
or a reordered destination with a side effect. The regression suite
observes the calls and writes separately.

## What the proof compares

| Layer | Result |
| --- | --- |
| [Bounds](../../proofs/ThorPlaceBounds.lean) | `keyValue` preserves the mathematical integer in a resolved machine operand. `boundSame` compares normalization in unbounded arithmetic with the widened target calculation before narrowing. `indexInside`, `sliceInside` and `fieldInside` preserve the backing generation, containment and write permission. |
| [Storage](../../proofs/ThorPlaceMemory.lean) | The source replaces a contiguous region. The target copies individual cells. `putSame` proves equality for a permitted write. `visible` characterizes every cell afterward. `stable` preserves the extent and liveness checks on any other saved address. |
| [Expressions](../../proofs/ThorPlaceOps.lean) | `addPlaces` extends any linked pair of 8.3 expression interpreters. `indexOrder` and `sliceOrder` specify the state passed to each operand. `bytes` identifies the selected string byte. Packed values, views and addresses are separate operations. |
| [Assignments](../../proofs/ThorAssignments.lean) | The source collects destinations recursively. Target code saves them on a private stack. `order` reconciles them even on an early exit. `checkedCount` and `zipped` rule out dropped results. `assignment` preserves the complete execution. `prefixFailure` preserves all stores before a failing store and skips its suffix. |
| [Composition](../../proofs/ThorPlaceComposition.lean) | `composed` derives target shape checks, result count on normal completion and execution equality from a source check and the earlier expression link. `canonical` instantiates the link with the earlier typed lowering. `compoundOrder` proves the read-modify-write schedule. `overlap` characterizes each cell after two writes, including partial overlap. |

## Evaluation and failure

1. Evaluate destinations from left to right. An address records the storage
   generation, first cell, extent and access permission. An indexed address
   evaluates its base before its key. A slice captures the base header,
   then evaluates the supplied low and high bounds in order. Either bound
   can change the variable holding the header. Later data changes in the
   captured backing storage remain visible.
2. Apply the effective region policy. A signed negative operand counts from
   the end when enabled. A missing bound defaults to zero or the captured
   length. A high endpoint can equal the length. An element index cannot.
   Empty views and zero-sized fields require no invented cell. Strings
   count bytes, even when a slice splits a UTF-8 code point.
3. Evaluate the right side once. Destructuring keeps each resolved field
   width and consumes a result for each blank. Check conversions and arity
   before the first store. A failed operand or an escaping status preserves
   effects up to that point without starting the stores.
4. Commit left to right using the captured addresses. Every store checks the
   generation again. A later overlapping write wins only inside its own
   range. A compound assignment loads the saved location **after** the
   right operand finishes. For example, if the right operand replaces 2
   with 4 and returns 2, `**=` stores 16.

## Composition and assumptions

* `initializer` supplies the 8.2 declaration interface given the source
  typing, shape and access facts. `afterLocal` composes an existing
  declaration proof with an assignment. It preserves conversion acceptance,
  binding rows, pending cleanup and abrupt outcomes. Both sides use the
  same installation of binding rows into storage. The conversion check is
  a mathematical condition on the initializer result. It does not require
  executing a user expression twice.
* `previousRead` proves agreement with the previous indexing model for a
  valid unit-stride view, including an out-of-range stop. `previousWrite`
  proves the same absolute cell and resulting memory for a permitted scalar
  write. `previousSlice` agrees with the earlier successful two-bound
  projection. These bridges use Thor's from-end policy and a representable
  length. The new model also covers disabled normalization, missing bounds
  and wider element layouts.
* A cell here is a logical component. Descriptor encoding records a view
  snapshot for the interpreter. It does not specify Odin's physical ABI.
  A well-formed resolved input supplies the correct layout, writable
  projections, backing generations, typed keys, effective file policy,
  result slots and operator choices. A shape check alone cannot prove
  these facts. Malformed inputs and invalidated addresses have explicit
  model outcomes. An invalid unchecked native access has no guaranteed
  result.
* Native map keys, enumerated arrays and multi-pointers retain their
  existing operations. The earlier `ThorIndexStorage.bypass` covers that
  dispatch for resolved storage classes. Native examples exercise these
  cases separately. Their behavior does not follow from a sequence proof.
* 8.5 supplies surrounding control flow and unwinding. [8.6](translation-invocations.md)
  supplies resolved call bodies and logical frames. 8.7–8.8 owe type
  resolution, physical layout, permissions and ownership. 8.9–8.11
  cover staging, helpers and packages. 8.12 must relate the production
  parser, lowering and emitted Odin to these operations. 8.13 must show
  that these and the other families exhaust the valid language. The
  supporting theorems here leave the open production obligations in the
  release inventory intact.

## Regression checks

[Lean cases](../../tests/translation_places.lean) include deliberate target
changes that reverse or repeat destinations, reverse the right operands,
lose a destination or substitute a different backing object. Additional
checks distinguish an early load from a post-call load and a saved view
from a reread header.

[The test driver](../../tests/test_translation_places.py) generates 1,024
cases for the Lean kernel. These include 432 endpoint combinations, 556
integer representation and access checks, and 36 pairs of signed indices.
Python computes the expected answers independently. The same 36 pairs
run through the production compiler. For ordinary Odin constructs the
suite also compiles the same program directly with Odin. Thor-specific
capture rules use explicit expected outputs. Each successful native case
compares cached emission with a fresh translation in all three modes.

```sh
python3 tools/test_compiler.py --match '^tests\.test_translation_places\.'
python3 tools/check_vet_proof.py
python3 tools/translation_gate.py check
```
