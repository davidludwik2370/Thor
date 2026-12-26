# Core 8.3 · Expressions, operators and conversions

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Earlier composition interface](translation-composition-local.md) ·
[Progress](translation-progress.md)

## What was proved

For any finite expression in the resolved algebra, lowering preserves the
complete outcome in every initial state. The outcome contains either the
ordered results and final state, an early exit with its state, or a
nonterminating trace. The state may contain memory, captured values and the
entire history of observable calls. No determinism across *different* states,
effect freedom or termination of the child operations is required.

For instance, given `x :> items[0] < 9 ? items[1] : items[4]`, execution reads
the guard first, runs just the selected index and passes one result to the
immutable binding. Moving the last read before the guard can preserve the
type and change the behavior. The execution theorem rules that out even if
the unused read would have stopped execution.

The proof is by structural induction over expressions. It does not depend
on enumerating programs, test outcomes, a maximum nesting depth, or the
particular input values used in the native tests.

| Result | What it establishes |
| --- | --- |
| [`ThorScalarOps.roundTrip` and `accepted`](../../proofs/ThorScalarOps.lean) | The mathematical range and the target bit round trip agree for every signed and unsigned width. A successful contextual integer conversion preserves the exact value. |
| [`ThorExpressions.preserved`](../../proofs/ThorExpressions.lean) | Lower eager operands in source order, gather the target stack in result order, turn short circuits into branches and split the final status off a result group. A skipped subtree contributes no effects. A failing or divergent operand prevents all later operands from running. |
| [`inspected`, `conforms` and `ready`](../../proofs/ThorExpressions.lean) | Given a source typing derivation, the separate target inspector recovers the same ordered types. Every normal result has that shape. The expression supplies the existing 8.2 declaration contract. |
| [`ThorExpressionOps.linked`](../../proofs/ThorExpressionOps.lean) | The concrete resolved operations satisfy the primitive contract. Checks include exact pack lengths, ordered aggregate fields, masking whole results, and complete consumption of cells when unpacking. |
| [`ThorExpressionLink.derived`, `complete` and `link`](../../proofs/ThorExpressionLink.lean) | The source shape check is equivalent to the typing relation. Combine these operators with the earlier independently typed call and index lowering and a resolved external call interface. |
| [`ThorExpressionLocal.composed`](../../proofs/ThorExpressionLocal.lean) | For the local syntax adapter, source admission, source-only checks and the typed leaf bridge imply successful scheduling and execution agreement through the 8.1 declaration and modeled cache histories. The canonical leaf lowering supplies the bridge. |
| [`ThorExpressionSlots.prepared`, `noFallback` and `effects`](../../proofs/ThorExpressionSlots.lean) | The two sides agree on checked destination conversion, including rejection. On success the total runtime conversion yields those exact values with no fallback. The two runtimes then agree on binding, blank destinations, exits and deferred cleanup. |

## Operators and assumptions

* Integer modes include 32- and 64-bit words, fixed widths through 128 bits,
  signedness, underlying nominal types, byte, rune and explicit byte order.
  The model works with logical values after decoding storage. Integer
  division truncates toward zero. The sign of a nonzero remainder follows
  the dividend for `%` and the divisor for `%%`. Shifts use the left width.
  Power uses mathematical exponentiation on the source side and modular
  repeated squaring on the target side. Typed arithmetic wraps. An untyped
  constant such as `2 ** 8` still has to fit its destination.
* Conversions include integer representability, runtime narrowing, finite
  dyadics rounded to f16, f32 and f64, signed zero, subnormals, ties and
  overflow. Float power consumes the selected format's bit patterns and
  calls the corresponding inherited math operation. Floating library
  accuracy, byte loads and the native arithmetic instructions remain
  external. The expression proof does not validate a decimal lexer or
  every possible conversion between Odin types.
* Other operations include comparisons, Boolean negation, bitwise
  operations, interval and collection membership, aggregate construction,
  fieldwise operations, expansion, constant sequence concatenation, byte
  repetition in either operand order and extrema with or without a
  presence flag. A slice result with a false flag is distinct from a
  scalar zero. Length checks count bytes for strings and elements at a
  resolved stride for arrays.
* Conditional expressions include both ternary spellings, logical
  operators and status handling. The last result is tested exactly once.
  A successful producer bypasses the fallback. Matched discards filter
  whole values. A failing escape passes the status and site to a handler.
  The proof preserves handler invocation and all its effects. Deciding
  the enclosing return slots, loop targets and unwind behavior belongs
  to 8.5.
* The shared `Link` assumption requires signature and execution agreement
  for each supplied primitive. The concrete instance discharges those
  obligations for the modeled operators and the existing typed leaves.
  Resolved external ports share an ABI that must return the declared pack
  on normal completion. [8.6](translation-invocations.md) derives this
  interface from resolved procedure bodies for direct-call ports and
  also proves dynamic dispatch. The type check concerns tags and arity. It cannot
  validate a library implementation or prove a reference is live. An
  ill-formed payload, unsupported operation or trap does not count as a
  normal result.

## Scope of the source connection

The executable local adapter reads integer literals, simple unescaped
strings, named values, direct calls, indexed reads from 8.2, numeric casts,
eager and lazy operators, intervals, conditional expressions and selected
status forms. It checks source shape before building a local schedule.
Use the checked destination step for narrowing. The older type-only
admission test alone cannot establish that a constant fits.

The resolved algebra has a wider domain than this adapter. For example, it
can use decoded float literals, field layouts, masked multi-result groups
and resolved overloads supplied by another family. The proof assumes a
valid resolved Thor expression. It does not infer arbitrary overloads,
prove a constant is legal in every syntactic context, or establish
availability of a translation for every program. The validity of inherited
primitive operations is shared by both languages.

8.4 supplies computed places and overlapping writes. 8.5–8.8 supply control,
call bodies, resolution, layout and ownership. 8.9 and 8.10 cover compile-time
selection, helpers and library behavior. [8.11](translation-projects.md)
selects packages from normalized snapshots. Correspondence between these
terms and every emitted Odin file remains 8.12–8.13 work. The supporting theorems do not close unrelated inventory
obligations or change ordinary compiler flags.

## Regression evidence

[Kernel cases](../../tests/translation_expressions.lean) and
[native tests](../../tests/test_translation_expressions.py) exercise
nested effects, exit order, live call and index inputs, representation
boundaries and rejected conversions. Python generates independent integer
and floating-point expectations and all 64 Boolean combinations of two
logical operators, three truth values and both association orders.
Wrong translations reverse or duplicate operands, force an unselected
branch, invert the status policy, drop a producer, swap a result mask,
or alter the binding site. The native runs also compare cold and reused
output and compare integer widths against ordinary Odin multiplication.

Run the focused suite and the cumulative checks from the repository root.

```sh
python3 tools/test_compiler.py --match '^tests\.test_translation_expressions\.'
python3 tools/check_vet_proof.py
python3 tools/translation_gate.py check
```
