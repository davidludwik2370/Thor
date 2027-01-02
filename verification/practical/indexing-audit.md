# Independent indexing checks · 4.1 baseline

[Roadmap](../phase3/evidence-roadmap.md) · [Release panel](independent.md) · [Survey inputs and first stops](indexing-audit.jsonl)

## 4.8 comparison

The [release check](independent.md#release-audit) now includes every original
source. The old ledger stays frozen. On both paths all 21 earlier successes
held, 38 previous stops verified and the two mismatches disappeared.
The named constant keeps its reference in Odin. The compound update keeps
the address, the read and the write. Their native results are still
`2` and `[1, 3, 3]`. The table groups rows in ledger order.

| Sources | Total | Verified in 4.1 | Verified in 4.8 | Changed outputs |
| --- | ---: | ---: | ---: | ---: |
| Scalar guards, nested bounds and calls | 24 | 8 | 24 | 29 |
| Reads, discards, stores, updates and slices | 10 | 2 | 10 | 15 |
| Short-circuit guards and ordinary switches | 4 | 1 | 2 | 3 |
| Nested arrays, slice guards, immutability, fields and unsigned indices | 8 | 3 | 7 | 8 |
| Local fixed lengths | 4 | 2 | 4 | 6 |
| Generic results and locals | 7 | 2 | 7 | 13 |
| Reads inside generic bodies | 3 | 1 | 3 | 6 |
| Type alias and named constant | 2 | 1 | 2 | 4 |
| Comparison switches | 2 | 1 | 2 | 3 |
| **Total** | **64** | **21** | **61** | **87** |

The three stops are legal inputs. At `main.thor(5:10)` in `unsigned`,
the independent rule requires a native signed `int`. At `(5:23)` in
`switch i` and `(5:25)` in `switch i+j`, the reader reaches an ordinary
equality arm. The analogous comparison arms verify. These stops concern
the reader's model of the operand type or arm, even when the calculation
of the index itself is covered elsewhere.

The [runtime test](../../tests/test_indexing_audit.py) observes a value,
extent, modified array or branch in each example. To keep the comparison
in one build per profile, it renames conflicting top-level declarations
and makes discarded results visible. The original programs enter the
project checks unchanged. A native match adds no verified rows. The rest
of this page describes the historical 4.1 results and review plan.

## What Thor specifies

For a sequence of length `n`, a signed negative index denotes mathematical
`n + i`. Check the result before any lossy narrowing. Checked element reads
and writes require `0 ≤ j < n`. For a slice, evaluate the base first, save
the view, evaluate supplied bounds once in source order, and normalize each
against that view. Omitted bounds default to zero and length. The half-open
interval may end at `n`. Preserve addressability and read-only permissions.
Strings count bytes. Map keys, enum domains and pointer access keep their
Odin meaning. See [index-sequence and index-view](../../docs/semantics.json),
[permissions](../../docs/slice-access.md) and the separate
[migration policy](../../docs/odin-migration.md#native-policy-compatibility).

A fixed-array parameter `[$N]$T` infers a length and element type from the
argument. A reference to `N` in that specialization denotes the same length.
A result `[N+1]T` needs evaluation in that environment. An input of length
two should produce a length of three. Neither the original binder nor a
single observed result can stand in for the calculation.

## What the existing checks establish

* **Release panel.** All 28 inputs passed `thor check`. The linked project
  and saved certificate paths both verified 26, with the same two expected
  stops. Lean rejected 30 changed outputs against the original plans. The
  archived report passed its separate integrity check. These counts cover
  the entire [panel](independent_cases.py). Six successes explicitly cover
  `index-sequence`, one covers `index-view` and three test extent binding,
  reuse and specialization. The remaining successes cover other rules.
* **Two delivery paths.** [Project replay](independent.py) requires
  `ThorLink.project` and `ThorCertificate.preserve`, matching source and Odin
  bytes, accounting, resolution, interfaces and bindings. Both paths share
  reader and model code. Agreement alone cannot expose an error they share.
* **Independent rules for individual sites.** The
  [local reader](../../tools/translation_sites.py) can follow parentheses,
  unary signs, selected calls and binary integer operands. It checks actual
  helper text and operand placement. [ThorTranslation](../../proofs/ThorTranslation.lean)
  proves the access and normalization rules with each operand represented
  by an action at a source site. `validated_sim` requires related operand
  actions. This leaves the internal arithmetic and binding of `i+j` to be
  justified when connecting the whole program.
* **Earlier indexing work.** [ThorIndexExpressions](../../proofs/ThorIndexExpressions.lean)
  proves scheduling for typed reads, addresses, ranges, nested operations
  and stores. Its leaves can supply computations. The narrow
  [production pilot](../../tools/translation_index.py) projects a single
  returned index with an identifier or a restricted negative literal.
  Neither supplies general expression recovery for the project reader.

## Results on this Mac · 2026-12-31

The [64-source survey](indexing-audit.jsonl) includes both unsupported release
cases and 62 additional programs. All passed `thor check`. The live and
saved paths agreed on **21 verified, 41 unsupported and 2 mismatches**.
The sample deliberately concentrates on boundaries. Its success rate
cannot estimate general language coverage.

| Context | Verified examples | Stops or mismatches |
| --- | --- | --- |
| Fixed array guard | `1`, `-1`, `i`, `-i`, `i+1`, `i-1`, `-i+1`, `pick()` as indices | `(i)`, `1+i`, `1+1`, `i+0+1`, `i+j`, `i+i`, `i-j`, `i*2`, `i*2-1`, `i+(j-1)`, `i+j*2` |
| Bound sources | Immutable `i`, fixed array type alias | Field `p.n`, nested bound `a[a[i]]`, unsigned `i`, immutable sum, `pick(i)`, calls mixed with addition, named constant mismatch |
| Variable read | `x := a[i]`, lazy guard, comparison switch, `a[i][0]`, slice guard | Replacing `i` with `i+j` stops in each context |
| Other statements | `a[i] = 9` | Computed store, compound stores, `_ = a[i]` and `_ = a[i:]`. Both plain `case 2:` switch probes stop at the case syntax before testing the intended indexing rule. |
| Extents | Local `[3]int`, `[N]int` with `N :: 3`, generic `[N]T` result via a local or direct return | Local `[1+2]int`, `[N+1]int`, generic local `[N+1]T`, generic results `[N+0]T`, `[N+1]T`, `[1+N]T` and `[N*2]T` |
| Unspecialized generic body | `return a[0]` | `a[i]` needs a typed path for a symbolic extent. `a[N-1]` stops at operand coercion. |

Of the 41 stops, 24 first require a typed read path and seven stop at
`[` in a type or declaration. Three stop at an index expression, two at
indexed assignments and two at the switch arm. One each needs a type
witness, a checked integer or a coercion. The first stop can hide another.
For example, `sum-index` points at byte 69 (the receiver) while `i+j`
starts at byte 71. `extent-expression` reports line 2, column 9 (`proc`)
while the result bracket is at column 28. Both are verifier messages.
The unsigned-index and generic subtraction stops have no reported
location. Preserve those examples for the diagnostic review in 4.7.

### Two discrepancies to keep visible

1. **Named constant.** For `K :: 1`, the generated Odin keeps `a[K]`.
   The project plan expects a runtime access helper. Confirm the resolved
   constant and direct path before accepting it. Preserve a control that
   changes the referenced constant or its value.
2. **Compound assignment.** `a[i] = 9` has a dedicated fixed-array write
   plan. `a[i] += 1` passes through shared syntax, yet Thor emits an address
   helper and writes through its result. Token comparison fails at the
   helper before the initializer. Check destination evaluation, old value
   and write separately. Never treat a mismatch as an unsupported success.

For these two cases the native comparisons selected `2` and produced
`[1, 3, 3]` respectively. Other observed variants produced `2` for `i+j`
and `i*2-1`, `1` for `-i+1`, `[1, 9, 3]` and `[1, 3, 3]` for the computed
store and update, and length `3` for the generic result. All eight observations
matched under checked, assertion-disabled and unchecked optimized builds.
These tests used output or an explicit failure branch on valid inputs.
They found no incorrect runtime result in these examples.

## Where support ends

[Source flow](../../tools/translation_flow.py) distinguishes inherited text,
typed read paths, simple stores and special slice forms. A verified direct
`a[1]` can use inherited text without a `read-path` witness. In a computed
guard, `path_operand` starts with a named receiver and supports fields and
successive indices. A fixed dimension carries its count. A slice or dynamic
array header can end a path with an integer read. A fixed path can end in
an integer comparison or Boolean test. [Type inference](../../tools/translation_dispatch.py)
requires native `int` for ordinary sequence indices here, even though a
broader integer predicate exists. Enum domains have a separate rule.

The computed path accepts a canonical decimal literal with optional minus,
a name with optional minus and at most one literal addition or subtraction,
or a direct zero-argument procedure call. It checks constant fixed indices
against `-n ≤ i < n`. Successive steps `a[i][j]` differ from an expression
within the bound, such as `a[a[i]]`. The latter needs recursive parsing.
The parser for this path also treats parentheses inside a bound differently
from parentheses around the entire guard.

[Odin recovery](../../tools/translation_pair.py) follows value, address
and type-query helpers and finds the one stored bound. `path_operands` can
replace the leading capture and preserve a suffix. In `a[i+j]` the actual
helper saves the sum of **two** captures. Both must resolve to their
original bindings. [ThorFlow](../../proofs/ThorFlow.lean) represents a
literal, a call, or one reference with a sign and trailing tokens.
`read_steps` proves agreement on these paths, including traps, given the
context. `ReadStep.eval` delegates nonliteral evaluation to `Context.int`.
Merely accepting more tokens would leave the arithmetic unspecified.

For lengths, [type recovery](../../tools/translation_identity.py) separates
literal sizes, named constants, enum domains and a single symbolic binder.
`unify` binds a fixed argument length per call and checks repeated uses.
[ThorIdentity.sized_actual](../../proofs/ThorIdentity.lean) requires a
nonnegative ordinal and the matching canonical element type. Unknown sizes
have no fixed layout. The procedure header reader handles simple array
dimensions before inherited syntax checking. A computed extent survives
that filter and stops at `[`. The type reader and Lean `.sized` form also
lack a general extent expression. Fixing only the header cannot close this gap.

## What to reuse next

* **4.2** Start with typed integer syntax for grouping, repeated and
  distinct names, sign, addition, subtraction and multiplication. Recover
  every capture in the actual helper. Distinguish binding reuse from repeated
  evaluation. Compare arithmetic structure, including `i+j*2` versus
  `(i+j)*2`. Include the named constant discrepancy. Keep unsupported
  widths, coercions and calls explicit until their rules apply.
* **4.3** Handle the header, local array type, extent expression, binding
  and layout together. Distinguish `N+0` from an unrelated constant.
  Check multiple specializations, conflicting lengths and invalid results.
* **4.4–4.6** Use effects and skipped reads to check evaluation order,
  then test discards, slices, nested paths and updates. Include the two
  switch shapes separately. Revisit typed reads inside generic bodies.
* **4.7–4.8** Keep first-stop locations, original diagnostics and TLS
  ranges separate. Recheck every ledger row before changing its release
  expectation. Add negative controls that change the emitted calculation,
  capture, extent or destination.

## Reproduction

Use the [panel instructions](independent.md#running-the-panel). The survey
is the dated input to the current release gate. Each line carries the complete
`main.thor` source, shared verdict and either linked families or the first
reported detail. `saved_detail` records differing certificate wording.
Temporary source roots are removed. Target offsets may vary with paths.

To repeat a row, write its decoded `source` unchanged as `main.thor` in
a fresh temporary project. Run `thor check`, then run
`python3 -m tools.translation_matrix PROJECT --output LIVE.jsonl` and
repeat with `--certificates --output SAVED.jsonl`. Use the same compiler,
normal compile-time mode and new report files. Compare each status and
detail. A mismatch exits 1 and an unsupported input exits 2. For successes
apply the [panel checks](independent.py) to the two observations, including
the source digest, paired evidence and theorem names.

The local-site comparison used survey rows `i`, `-i+1`, `(i)`, `1+i`, `i+j`,
`i*2`, `i*2-1`, `i+(j-1)`, `i+j*2`, `a[i]`, `i+pick()`, `pick(i)`, `write i+j`
and `slice i+j`. Repeat each with `[1,2,3]` and `[3]int{1,2,3}` via
[extract, Unit.read and replay](../../tools/verify_translation.py).
Lean accepted all 44 local pairs across 28 variants, including 14 array
literal pairs. The two nested-index variants each contribute two accesses.
This result concerns individual sites only.

The targeted [reader and evidence tests](../../tests/test_independent_translation.py),
[Lean reductions](../../tests/translation_read_paths.lean) and
[native indexing tests](../../tests/test_index_general.py) passed.
Compiler SHA-256 for the survey was
`31206e4e4bab49a12e7dc0cb54d3ac457e165257b11a1f36c03834a27300e216`.
