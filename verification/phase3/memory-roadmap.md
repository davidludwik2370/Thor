# Memory safety proof roadmap

[Progress](../../docs/validation/translation-progress.md) · [Previous campaign](core-assessment.md) · [Production statement](conditional-step-b.md)

The priority is to prevent a checked `fn` from causing a memory error and
to prevent vet from certifying a program with a reachable memory error.
Keep the existing caller contract, checking profiles and search limits.
Distinguish memory access, cleanup obligations and leak reporting. An
incomplete search may be replaced only by a justified proof for the whole
relevant entry and its inputs.

## Original plan

| Stage | Initial active hours | Work and completion test |
| --- | ---: | --- |
| 1 | 3–6 | Audit reusable proofs, missing premises and new definitions. Account for the whole inventory, check the safety dependencies against the actual statements and revise stages 2–7. |
| 2 | 12–25 | Share storage identity, lifetimes, aliases and views. Relate allocation, projection, overwrite, resize and invalidation in source and modeled execution. Show which aliases survive each operation. |
| 3 | 12–25 | Compose ownership transfer and cleanup. Establish surviving results, exactly-once cleanup, scope and deferred actions through branches, loops and early exits. |
| 4 | 15–35 | Lift those facts through calls. Cover input contracts, returned ownership, specializations, runtime callbacks and recursion without presuming that every invoked body is safe. |
| 5 | 15–40 | Prove a memory-safety theorem for checked functions in the model. Derive body safety from acceptance and valid entry, including intermediate states, with the outcome and trap boundaries stated explicitly. |
| 6 | 20–50 | Prove soundness of vet's safe verdict in the model. Connect evidence to reachable executions, handle gaps, summaries, joins and limits, and preserve feasible failure witnesses. Keep edits and leaks distinct. |
| 7 | 15–35 | Independently check correspondence with the shipped compiler. Exercise actual inputs, generated files, reports and executions against independently derived expectations. Record scope, failures and unobserved decisions. |

The original stages 2–7 total 89–210 active hours. Preserve that estimate
for comparison. Each stage should build on checked results from earlier
stages. At every handoff record the precise theorem, required premises,
the source of those premises and a negative control. Keep release evidence
separate from general proofs. Never treat an unsupported case as verified.

This work contributes to the long-term [production goal](production-inventory.json).
Even a complete mathematical safety argument requires a separate connection
to the actual compiler and external semantics before a universal claim about
the shipped executable is warranted.

## Post-audit forecast

[Detailed findings](memory-audit.md) · [All 94 rules](memory-inventory.md) · [Evidence checker](../practical/memory_audit.py)

Stage 1 covered both inventories and the actual hypotheses at the safety
boundaries. The 189 open items include 18 where the first step is lifting
an existing argument, 101 needing a connecting proof, ten likely needing
an additional relation or transition and 60 separate issues. See the
[per-rule classifications](memory-inventory.md). These are review judgments.

| Stage | Original hours | Revised hours | Reason for change and first checkpoint |
| --- | ---: | ---: | --- |
| 2. Storage | 12–25 | 5–12 | Existing resize, backing and row proofs cover the physical distinction. Derive the selected and nonselected alias facts before and after growth from one represented heap. |
| 3. Cleanup | 12–25 | 7–16 | Reuse the named ledger, row drain and return proofs. First derive all exits of a branch with opposite survivors and a conditional defer at a shared return. |
| 4. Calls | 15–35 | 12–28 | Reuse specialization, dispatch and guard lemmas. First derive both targets of a copied callback using one generic site with two substitutions. Recursive ownership still needs induction. |
| 5. Checked fn | 15–40 | 15–40 | Prefix proofs exist for completed linear runs. Establish safety from acceptance for a branching function with a non-returning edge before generalizing. |
| 6. Vet | 20–50 | 25–55 | Each independent success path needs source coverage. First validate one complete traversal and one alternative proof on the same source, then withhold a branch from each. |
| 7. Compiler comparison | 15–35 | 6–14 | Reuse the comparison harness, failure controls and proof inputs. First compare the same source, emitted operations, guards and verdict for one mixed ownership/callback example. |
| **2–7** | **89–210** | **70–165** | Estimate for the stated safety work. No production proof slot is forecast to close solely through these stages. |

The ranges are active engineering hours, not measured throughputs or a
deadline. They assume the existing source and heap semantics, the current
checked profiles and fixed search limits, and reuse of the local Lean and
compiler harnesses. The [earlier ownership pilot](practical-proofs.md#reassessment-after-91)
took about 35 minutes with its definitions available. Reusing that work
cuts time for individual operations. The pilot supplies neither general
step simulation nor target completeness. Confidence is higher for stages
2, 3 and 7 and lowest for 5 and 6. A substantial change of representation,
additional concurrency models, independent external meanings or full
native correspondence would require a new estimate.

**Original Stage 2 checkpoint.** Spend the first 1–2 active hours of stage 2 on
one proof from a typed state to the branch-aware read check, including
growth, reuse and refusal. Start with [the reserve frame](P3GeneralReserveFrame.lean)
and [existing row replay](P3GeneralTraceRowSource.lean). Require both old
and new header observations and the independently owned row. Derive
the [binding and layout facts](../practical/proofs/OwnSource.lean) that
apply rather than assuming them. If the checker lacks a necessary field,
record the smallest representation change before expanding to other
containers. Re-estimate at this checkpoint and after each stage.

Advance a stage only for a documented input domain. For each path in that
domain record what establishes entry, covers all transitions, and handles
success, failure or an incomplete check. Keep a separate list of accepted
compiler paths still outside the proof. A conservative refusal in the model
does not cover a path the shipped checker accepts.

## Stage 2 result and forecast

[Checked statements, premises and limits](storage-proof.md) · [Evidence](../practical/storage.json)

Stage 2 is complete for the storage domain described there. The 35
storage tasks assigned by the audit now have linked results and controls
across 27 rules. The checkpoint succeeded using the existing source heap.
An alias captures the generation and ownership ticket separately from
its offset. The existing ownership model can use this identity without
changing the Rust compiler or its search limits.

The storage proofs distinguish saved views of a moved backing from
independent rows, derive the whole-owner binding and layout after a legal
history, and establish the branch check for any supplied family of such
histories. Two fields within one object share a lifetime but can contain
different sets. The regression suite checks that updating one leaves the
other alone. The proofs also require a nonempty group at a requested
branch and complete matching of supplied call inputs to their demands.

The 35 rows record the first task on each route. They do not discharge
35 broader inventory obligations. Establishing which paths a checked
program can actually take is still essential. The wider inventory stays
at 437 of 626 and the production statement still has 28 open proofs.

| Remaining stage | After Stage 1 | After Stage 2 | Effect of the storage results |
| --- | ---: | ---: | --- |
| 3. Cleanup | 7–16 | 5–12 | Reuse whole-owner release, branch histories, arena drains and serialized destruction. Derive complete exits and the order of cleanup. |
| 4. Calls | 12–28 | 10–24 | Reuse input matching, loan conflicts, guarded transfer and origin checks. Derive targets, output witnesses and recursive invariants. |
| 5. Checked fn | 15–40 | 15–40 | Still need to derive legal histories from acceptance even on diverging paths. |
| 6. Vet | 25–55 | 25–55 | Each successful route still has to cover every relevant program execution. |
| 7. Compiler comparison | 6–14 | 6–14 | The modeled checks give expected results. Independent observation of actual compiler decisions remains. |
| **3–7, active hours** | **65–153** | **61–145** | The largest uncertainty is proving coverage from acceptance in stages 5 and 6. |

Stage 2 took roughly one active hour on this Mac. Existing source lemmas
and reusable proof imports supplied much of the work. The forecast allows
for substantially less reuse where whole control paths or verdicts have
to be derived. Revisit it after the first Stage 3 example.

**Original Stage 3 checkpoint.** Derive both exit histories for a procedure that
keeps opposite owners on its two arms, conditionally defers a release
and shares the final return. Prove which owner survives and which is
destroyed exactly once. Withhold one reachable arm, move a release
before its last use, and repeat a release as independent failure cases.

## Stage 3 result and forecast

[Proof, premises and limits](cleanup-proof.md) · [Statements and dependencies](../practical/cleanup.json) · [Replay](../practical/cleanup_proof.py)

Stage 3 is complete for the resolved activation and storage rules in the
linked scope. Its 39 handoffs span 30 rules. The shared return checkpoint
has a kernel proof of both reachable histories. Their surviving owners
are different, each branch releases exactly the other owner, and the
first branch alone needs a deferred release. The check refuses a missing
or repeated payment, a swapped owner and an access after release.

The proof now derives the return inventory, the private caller frame and
the obligation for every reached name. An inductive invariant also covers
functions without a uniform bound on iterations. The executable bounded
check remains conservative when it runs out of steps. The activation
proof does not supply the set of callees or prove that the Rust checker
produces the same evidence. The broader inventory stays at 437 of 626,
with 28 open production proofs.

| Remaining stage | After Stage 2 | After Stage 3 | Reason |
| --- | ---: | ---: | --- |
| 4. Calls | 10–24 | 8–20 | Reuse result paths, owned and borrowed handoff checks, and calling-frame settlement. Still derive the actual targets, inputs and recursive closure. |
| 5. Checked fn | 15–40 | 10–30 | The activation check already yields the body safety predicate. Show that every accepted body and entry are represented, including unresolved choices and loops. |
| 6. Vet | 25–55 | 25–55 | A proof for one activation does not supply project reachability, summary completeness or verdict coverage. |
| 7. Compiler comparison | 6–14 | 6–14 | The model now gives precise expected outcomes. Independent compiler observations remain. |
| **4–7, active hours** | **56–133** | **49–119** | Reassess after the first cross-call proof. |

Stage 3 took roughly 45 active minutes on the Mac. Much of the control,
heap and contract vocabulary already existed. These remaining ranges are
planning estimates with substantial uncertainty, particularly for stages
5 and 6. They exclude the universal production theorem.

**Original Stage 4 checkpoint.** Resolve a copied callback at one generic site with
two substitutions. Derive both reachable callee entries, check the
actual arguments, import the correct returned owner into each caller
continuation and settle it there. Withhold one target, change one
substitution and supply an expired input as separate negative controls.
Keep the existing search limits.

## Stage 4 result and forecast

[Checked statements, premises and limits](call-proof.md) · [Evidence](../practical/calls.json)

Stage 4 is complete for the call domain described there. The 34 items
across 27 rules each have a checked result and a control. Both instances
in the copied callback example reach an actual activation. The caller
releases the published generation for each. Independent negative cases
withhold the second target, change a specialization and expire the input.
The new proof also reconstructs earlier obligations from the caller's
prefix so an overwrite cannot hide an outstanding allocation.

The recursive proof covers every finite stack prefix once all local
moves, entries and continuations satisfy the induction rule. There is
a concrete instantiation with repeated ownership transfer on a changing
heap. A stable table with no row for the requested input, or no justified
return continuation, is insufficient. The worker model relates a fixed
registration to each completed slot, including fallback.

| Remaining stage | After Stage 3 | After Stage 4 | Reason |
| --- | ---: | ---: | --- |
| 5. Checked fn | 10–30 | 8–24 | Reuse the target, entry, caller ledger, continuation and recursive closure results. The main risk is representing every accepted expression, call history and branch in the chosen domain. |
| 6. Vet | 25–55 | 25–55 | The summary checks help at a call. Coverage of all safe-verdict routes and witnesses across joins, budgets and project roots is still separate work. |
| 7. Compiler comparison | 6–14 | 6–14 | The selected generation, branch outcomes and job records supply concrete predictions. Independent observation in the shipped compiler is still required. |
| **5–7, active hours** | **41–99** | **39–93** | Planning range for the scoped safety campaign, excluding the universal production theorem. |

Stage 4 took about 42 active minutes on the Mac including the local
import build. Extensive reuse of earlier definitions made the previous
estimate conservative. The remaining estimates have high uncertainty.
Revisit them after the first proof from acceptance of a whole function.

**Original Stage 5 checkpoint.** Begin Stage 5 with a checked function containing
a branch, a copied callback, a prior named owner and a path ending in
a trap. From acceptance and a valid caller entry, derive coverage of
all reachable choices, typed inputs and exact prefix ledgers. Carry
the attempted-access result across call and resume, and the cleanup
result through normal exits only. Remove a branch, a retained debt
and a callee continuation independently. Keep the limits fixed and
inventory accepted cases that lack a connection to the model.

## Stage 5 result and forecast

[Checked statements, premises and limits](function-proof.md) · [Evidence](../practical/functions.json)

Stage 5 is complete for the modeled domain. All 11 items across nine
rules have a general result and a separate control. Acceptance for a
specified nonempty domain now entails legal attempted operations at
every reachable finite prefix, even on diverging or trapping paths.
Only returning executions must publish a valid result and settle their
obligations. A loop with a bad read on its second visit provably cannot
pass, regardless of the proposed invariant.

The example with a copied callback preserves the caller's prior charge
through both specializations. The release logs distinguish a direct
return from a copy. The review caught two mistakes in the model. An
empty explicit return could be mistaken for fallthrough into a call.
Two uniform worker paths could agree while a mixed path produced a
different owner. The checker now requires the correct control edge
and agreement across all normal worker results.

| Remaining stage | After Stage 4 | After Stage 5 | Reason |
| --- | ---: | ---: | --- |
| 6. Vet | 25–55 | 16–40 | Reuse the attempted-step, loop invariant, callback and entry proofs. Still need to relate each verdict route to every selected root and configuration, including gaps and budget stops. |
| 7. Compiler comparison | 6–14 | 6–14 | The new tests give precise predictions for branch selection and release order. Which of those observations are available independently from the shipped toolchain remains uncertain. |
| **6–7, active hours** | **31–69** | **22–54** | High uncertainty. Excludes the universal production theorem. |

Stage 5 took about 40 active minutes on this Mac, including the local
import build. The shared proofs saved substantial work. Stage 6 needs
a new coverage relation across verdict methods, so extrapolating the
elapsed time directly would be unreliable. Revisit the estimate after
the first end-to-end verdict in the model.

**Next checkpoint.** Start Stage 6 with a project that has more than one
eligible entry, an inspected call and a configuration-dependent branch.
Require coverage from each accepted method. Remove a root, change the
configuration and exhaust a branch budget independently. A remaining gap
must prevent a safe verdict unless another proof covers the same paths.
Check a feasible failure witness and keep suppression, edits and leak
reporting separate. Leave the search limits fixed.

## Stage 6 result and forecast

[Proofs and limits](verdict-proof.md) · [Reviewed evidence](../practical/verdicts.json)

All five Stage 6 items across four rules have general results and
separate controls. For the fixed source machine a safe report covers
all startup inputs and all finite prefixes. This holds both for
exhaustion and for independent proofs, including those that reuse a
checked function body. The queue, structural proof and path limits
are unchanged. An incomplete input list can expose a witnessed fault
while remaining insufficient to establish safety.

The review added active import identities to the selection check,
required edits to be replayed against original bytes, and separated
malformed policy errors from suppression. A new control covers a
conditional caller continuation after a checked reader. The first
independent comparison also exposed a mistake in the Python reference
for a reissued ownership ticket. The corrected comparison agrees on
both the former and the new owner.

Stage 6 took about 38 active minutes including rebuilding the shared
dependencies on this Mac. The last fresh Stage 6 replay with those
imports took 43.57 seconds. This achieved the model milestone by using
existing source, function, replay and report rules. It leaves the
production theorem, external interpretation, one observer and 28
production proof obligations open.

**Stage 7 estimate** remains 6–14 active hours, with high uncertainty.
The expected verdicts and exact trace checks are clearer. The time to
obtain independent observations of the actual compiler is still unknown.
Start with a mixed callback and ownership case through the ordinary
commands. Compare the source, generated operations, active branch,
cleanup order, verdict and diagnostic sites. Include a negative case
and a changed configuration. Record any unobservable decisions separately.
Re-estimate after this first comparison. Keep Windows out of scope.

## Stage 7 result

[Compiler comparison](compiler-comparison.md) · [Reviewed evidence](../practical/correspondence.json) · [Replay](compiler-comparison.md#replay)

All five Stage 7 handoffs have a local comparison and a discriminating
control. The 79 requests include all 42 earlier cases, six paired controls,
15 additional cases and 16 extra profile checks. The Mac review and clean
replay agreed across 147 executions per pass, including ten cache states
and twelve allocation checks. Five compiler refusals and the unsafe caller
were deliberate controls. Of the other vet requests, 38 were safe and
19 were undetermined in the original review. The [deferred-read
replay](../practical/memory-differential.md) resolved both registration-order
controls, bringing the totals to 40 safe and 17 undetermined.
Keep the separate lifetime and possible leak
advisories visible.

The review took about 38 active minutes, considerably less than forecast.
Existing fixtures, theorem inventories and certificate readers covered
most of the setup. The fresh comparison took under two minutes. Most of
the elapsed validation time went to the Lean dependencies.

This closes the seven-stage memory campaign at its stated boundary.
The compiler comparisons are finite. The two branch selections do not
prove that Rust always enumerates the right choices or derives the right
lifetime facts. The most useful follow-up is to relate the exact branch,
borrow and cleanup sites in the independent lifetime pass to the already
checked entry and continuation, retaining warnings for unknown callers.
Nested dynamic rows need a separate proof of recursive destruction.
The full production claim still needs the observer, 28 production proofs
and external interpretation. The inventory still has 189 open model items.
