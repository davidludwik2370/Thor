# Core 8.10 · Generated helpers

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Progress](translation-progress.md) ·
[Lean examples](../../tests/translation_helpers.lean) ·
[Independent and native tests](../../tests/test_translation_helpers.py)

## What was proved

For a resolved helper operation, lowering produces instructions with the
same outcome and observable state. This includes a normal value, an abrupt
exit with its reason, or the observed prefix of a divergent computation.
The source interpreter uses field and collection semantics and input-order
worker results. The instruction interpreter uses saved registers, a
forward loop with private accumulation, numeric algorithms and a completed
worker schedule. Both operate on the same initial state.

The [composed call engine](translation-resolved.md) reserves exit code 4
for a suspended call. A partial observation leaves its captures live.
A helper-generated failure with that numeric label becomes a settled
failure with code 1 and releases captures in reverse order. The distinction
applies to the Lean execution model. Native compiler exit codes are unchanged.

[`ThorHelperCode.emitted`](../../proofs/ThorHelperCode.lean) proves the
equality. `link` carries the argument and result types through the 8.3
expression engine. It checks the actual pack before and after the storage
adapter. A mismatched pack cannot be published. This property alone
cannot show that an adapter chose the right representation.

[`ThorHelperProgram.composition`](../../proofs/ThorHelperProgram.lean)
instantiates the procedure proof with both scalar operations and these
helper sites. It preserves the full history, including arbitrary loop and
recursion observation indices, callbacks, control exits and divergence.
`staged` and `replay` transport this equality to 8.9 request plans with a
sound store. `stored` gives a typed snapshot with disjoint fresh backing
on repeated reconstruction. The converse direction matters too. The
`resolved`, `field` and `traversal` theorems let earlier elaborated,
permission-checked programs supply operands to a helper. Each call sees
the world at that point in the traversal. Admission requires the original
declaration, specialization, permission graph and matching request key.

## Rules and boundaries

| Family | What the model establishes | What it takes as input |
| --- | --- | --- |
| [Effects and storage](../../proofs/ThorHelperEffects.lean) | Ordered concatenation equals the private builder for any number of contributions. On a failed or divergent step the suffix cannot contribute. Cleanup nests in reverse order. Byte extent and returned length both matter. An overlapping view survives relocation through a snapshot. A successful exact-size copy releases the old buffer and a move transfers it. | World transitions for individual operations, valid views and the allocator's reported outcomes. The model distinguishes normal exits from nonreturning prefixes. |
| [Formatting](../../proofs/ThorHelperFormat.lean) and [layout](../../proofs/ThorHelperText.lean) | Evaluate the value, capture it, evaluate and validate the dynamic width, then render the saved value once. A failed save installs no cleanup. A completed field releases its capture before the next field. Decimal grouping counts only the leading digit run. Width uses runes, the overflow guard uses bytes. Centering, zero padding after the sign and base marker, integer precision and explicit fill are separate decisions. | A resolved verb and flags, the correct shallow or owned capture, and the renderer's sign and base marker, digits and suffix. Native float conversion, Unicode encoding, invalid byte handling and custom formatter implementations remain dependencies. |
| [Comprehensions](../../proofs/ThorHelperCollect.lean) | Evaluate the source once and validate a narrowed index before filtering. A visit may read current storage or supply a saved value. Skip rejected items, concatenate accepted contributions in order, evaluate keys before values and let the last duplicate win. Set observation is membership. A failed insertion releases the outer prefix. | The legal iteration stream, including any order allowed for a map or set. A contribution can be one element, a spread or an abrupt exit. Shallow element owners stay with their existing owners. |
| [Integers](../../proofs/ThorHelperInteger.lean) | Exact arithmetic, truncating division, dividend-signed remainder, divisor-signed modulus, arithmetic shifts, negative operand guards and power by squaring. Bitwise laws hold at every bit in every finite observation window, including sign extension and AND-NOT. | Exact primitive arithmetic and sufficient backend storage. The bitwise theorem is an observation law independent of the limb implementation. |
| [Rationals](../../proofs/ThorHelperRatio.lean) | Cross products, normalization, ordering, both remainder policies, reciprocal powers, invalid divisors and exponents, and nearest-even rounding for positive denominators. | Canonical logical values, including the zero header interpreted as zero, and the scaled magnitude for decimal rounding. Concrete backend limb and decimal-string routines remain external. |
| [Workers](../../proofs/ThorHelperWorkers.lean) | Reject negative requests and missing output. Missing work storage selects one partition. Missing task storage or a failed start keeps the affected work local. For every completed schedule the jobs form a permutation without duplication and output slots remain in input order. Slot-local actions on disjoint destinations commute. The lane lifecycle, scratch isolation conditions and loan retirement are explicit. | Stable input rows and independent callbacks with valid captures. The argument assumes completion of admitted callbacks, successful OS starts and joins where recorded, and the specified allocator and scratch behavior. It does not cover arbitrary shared mutation. |

The worker parameter has a constructive witness in `ThorHelperCode.serial`.
A theorem quantifying over completed schedules would be of little use
if no schedule existed. The replay tests discard, duplicate or reorder
events and require the recognizer to reject the altered history.

## Native checks

The tests pass a refusing allocator to the public map operation and the
ordinary and checked native value and action helpers. A refusal can carry
an explicit error or return no storage with no error. In both cases the
three jobs must run exactly once if only scheduling storage is missing.
If the output or the checked standalone copy cannot be created, the caller
must receive a failure. The tests also check invalid widths, scalar fills,
byte extents, radix and precision, short formatting and set conversion,
signed arithmetic and mixed compile-time and runtime expressions.
Python checks outcomes with assertions enabled, disabled and in unchecked
optimized builds. Successful cases compare cold and warm emitted Odin.

Run the focused checks locally from the repository root.

```sh
python3 tools/build_compiler.py
python3 tools/test_compiler.py --match '^tests\.test_translation_helpers\.'
python3 tools/check_vet_proof.py
python3 tools/translation_gate.py check
```

## Remaining correspondence

The proved code is the generated helper instruction model. Mapping actual
source and Rust emission to that model, including operand choice, callback
purity, generated text, allocation and cleanup on every concrete runtime
path, remains part of 8.12. File identities detect changes to reviewed
implementations. They do not prove those implementations. [8.11](translation-projects.md) derives
selection for normalized projects. Step 8.13 must check coverage and
composition across the full grammar. No rule has been promoted to
whole-language correctness on the strength of a native example.

