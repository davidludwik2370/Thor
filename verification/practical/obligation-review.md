# Priority 5 · What the ownership proof establishes

[Roadmap](../phase3/evidence-roadmap.md) · [Per-rule review](../phase3/memory-inventory.md) · [Exact Lean statements](hardening.json) · [Production duties](../phase3/audit/obligations.json)

## The missing link

Consider a callback that creates two buffers, registers cleanup for one,
returns the other through a copied header, and then has a caller that
discards its result. The old [exit check](hardening/HDispatch.lean)
correctly accepts an internally consistent record saying the caller released
the result. It has no caller operations with which to check that assertion.
[The inventedReceipt control](hardening/HReturnChecks.lean) exhibits both
the accepted record and the rejection of the corresponding trace.

The stronger model takes operations as input. It computes which generations
the caller released and which it passed on. In particular, a successful
replacement retires the old generation and leaves a separate obligation for
the new one. Dropping the old generation cannot pay both debts.

| Result | What Lean proves |
| --- | --- |
| [Execution.safePrefix, frame, death and retirements](hardening/HExecution.lean) | Each checked access reads a live generation at that point. Releases and growth require a local generation. Entry generations keep their liveness. Retirement agrees with death for a previously live generation and cannot happen twice in a checked trace. |
| [Returns.survivors and restore](hardening/HReturn.lean) | Given a valid heap, a finite scan below its frontier accounts for every fresh survivor. The model saves result headers before unwinding in reverse order and reinstalls them at the caller's result positions. Other caller headers are restored. |
| [Returns.balance and derive](hardening/HReturn.lean) | The released and forwarded generations together are a permutation of the saved owners, with no duplicates. The proof **derives** this from legal transitions and exact survivor sets. It requires no supplied receipt or accepted dispatch record. |
| [Linked.selectedPaths and replay](hardening/HLinked.lean) | A successful check has a possible target, excludes nil and covers every modeled alternative of every selected target. It checks accesses on supplied stopping prefixes as well. After any finite modeled cache history, the result covers the current helper closure or the whole plan according to which decision passed. |

The [structured extension](hardening/HRoute.lean) now derives these paths for
modeled bodies. It adds 23 general results and 15 checked controls. The
remaining correspondence question is whether each source program produces
the right structured body and input facts.

### Exact premises and limits

* The entry frontier must bound all header references and all live generations.
  A read must find a live operand. Entry storage is borrowed throughout the
  modeled call and continuation. The caller contract still requires valid
  inputs. The proof does not establish how the real caller obtained them.
* A normal path supplies a finite body, actual pending registrations in
  registration order, result cells, caller operations and final result
  cells. The executable checks require legal accesses throughout, live
  saved owners, the declared shape, distinct fresh whole owners and coverage
  of all fresh live generations at both boundaries. The proof of accounting
  uses those checks. It does not presume the caller ran a particular release.
* Addresses are resolved buffer-header cells. Scalar result positions do not
  install headers. Generation IDs are unbounded mathematical naturals.
  Copies, inspection, release and retained or replaced backing are modeled,
  with creation in the body. The trace must supply the actual growth outcome.
  This layer does not establish byte bounds, object layout, interior views,
  nested ownership, arena or custom allocator semantics, shared mutation,
  implicit scratch cleanup or concurrency.
* Each selected target needs at least one normal path. A stopping prefix
  carries access and preservation requirements only. Proving that all
  branches, stop points, aliases, callback targets, substitutions and
  registered actions were extracted correctly remains open. No termination
  conclusion follows from checking finite traces.
* The cache proof requires an initially sound store and the stated return
  value of the modeled request. It uses the current graph, call data and
  complete read dependencies represented by that request. The real compiler
  must choose correct keys, supply all reads, and implement these transitions.
  The existing [edit theorem](hardening/HBridge.lean) remains a separate
  result about supplied records.
* The replay admits only Lean's `propext`, `Quot.sound` and
  `Classical.choice`. No proof placeholder or additional axiom was added.

## Reconciliation with the language and the shipped compiler

The 2026-12-31 review compared the clean and shared-import kernel exports.
They agreed byte for byte on 4,314 named theorems and 613 constructors.
Compared with the preceding release, 27 theorems and five constructors were
added. No entries disappeared. The only changed existing signature was
[ThorIdentity.sized_actual](../../proofs/ThorIdentity.lean), which now
requires a fixed length below 2⁶³ in the modeled machine.

The [index trace monitor](../../proofs/ThorFlow.lean) requires a labeled
event on a successful reference load, nullary call or resolved unary callback.
A stop permits a prefix. Those three premises were missing from the
[correspondence register](../../docs/validation/translation-correspondence.json).
They now have explicit links to binding, storage, dispatch and effect duties.
The release measurement compares the exported assignments, assumptions,
composition report and production duties with the reviewed inputs. Merely
matching the theorem signatures would miss a reassigned duty.

| Inventory | Reviewed result |
| --- | --- |
| [94 language rules](../../docs/validation/translation-coverage.md) | 437 of 626 scoped obligations proved. 294 have replay links and 206 have composition links, with overlap. The linked theorems number 1,608, of which 1,028 take a proposition as a parameter. A parameter can itself have a proof. |
| [189 open items](../phase3/memory-inventory.md) | Full extent and interaction for all 94 rules, plus sequence representation. The original first-work classifications are 18 extensions, 101 missing links or premises, 10 relation gaps and 60 outside the memory plan. These are broader than the trace proof. |
| [30 priority rules](../phase3/memory-audit.md) | 125 scoped results, 75 replay links and 48 composition links. 198 of 314 linked theorems have a proposition parameter. The new work addresses the resolved-path portion of `fn-named/interaction` and `fn-callback/extent`. It still needs complete source path and target discovery. |
| [Practical hardening](hardening.md) | 198 general theorems and 239 controls after [mixed early exits](hardening.md#mixed-early-exits). All earlier statements and axiom lists are unchanged. These counts are separate from the 437. |
| [Production statement](../phase3/production-inventory.json) | One observer to construct and 28 proofs open. The external interpretation is unset. No production proof was retired. |

### What must still be supplied

The [typed boundary](../../docs/validation/translation-boundary.json) lists
19 categories. The intended language is the specification. The external
ones cover the logic kernel, toolchain execution, platform and inherited
native operations. Selection, syntax, binding, types, static checks, host
evaluation, runtime, workers, dispatch, printing, cache and delivery are
12 temporary implementation assumptions to discharge. The observation
adapter and audit inventory are evidence obligations. The [54 more detailed
requirements](../../docs/validation/translation-correspondence.md) and
[their assignment](../../tools/translation_assumptions.py) retain all 189
open routes. A test or successful build cannot replace a required proof.

The [conditional production result](../phase3/conditional-step-b.md)
fixes independent deployment, Rust and Odin meanings. It relies on the
[external contracts](../phase3/audit/trust.md), fair attempts, finite
readable inputs, equipped profiles, adequate resources and termination of
mandatory compile-time work for delivery. Those meanings still need
independent justification. The [exact ledger](../phase3/audit/obligations.json)
requires one observer common to all four recipes, three environment proofs,
six revision proofs, one further observation proof, five domain proofs,
five source proofs and eight compiler proofs. These include standalone
output, ordinary build and run, mandatory diagnostics, vet decisions and
edits across configurations. The universal production theorem remains open.

## Reproduce

Run from the checkout root with a writable temporary directory for the
export. The release measurement consumes its own fresh export.

```sh
python3 tools/check_semantics.py
python3 tools/translation_gate.py check
(
    set -e
    review_dir=$(mktemp -d)
    trap 'rm -f "$review_dir/premises.json" && rmdir "$review_dir"' EXIT
    python3 tools/check_vet_proof.py --premises "$review_dir/premises.json"
    python3 -m verification.practical.memory_audit --premises "$review_dir/premises.json" --lean
)
python3 -m verification.practical.hardening_proof check
python3 -m unittest tests.test_practical_hardening verification.practical.test_memory_audit
```
