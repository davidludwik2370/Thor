# Conditional Step B

[Roadmap](practical-roadmap.md) · [Checkpoint](step-b-progress.md) · [Machine inventory](production-inventory.json) · [External rules](audit/trust.md)

## What is settled

The **statement** is ready for work relative to a fixed interpretation of
deployment, Rust and Odin. The [production proof](production-theorem.lean.in)
is open. The strict version of B additionally requires identifying that
interpretation with the shipped environment. This step adds no axioms,
extractor, alternative success condition or exemption for unsupported programs.

Take one set of [external inputs](b10/ProductionBinding.lean) `e`, selected
independently of Thor's revision, the answers we want and all proof evidence.
Lean checks these two results in [ProofHandoff](b10/ProofHandoff.lean).

```lean
-- exactSlots
(∃ o, Duties e o) ↔ ProductionStatement (documented e)

-- handoff, given o
Duties e o →
  Audit.Guarantee (deploy e.host) (Rust.language e.rust) (Odin.language e.odin)
```

The first result accounts for every field of the production statement in
both directions. The second derives the [independent user guarantee](audit/UserGuarantee.lean)
with the same three inputs. Both are checked without placeholders. The
observer and duties are **work to supply**. They are never external facts.
In particular, neither result constructs an observer or proves that the
shipped compiler fulfills those duties.

### Scope of the conclusion

* Cover every admitted source and configuration on an equipped host under
  fair compiler schedules, including permitted prior histories. Require
  successful delivery for valid inputs given the published resource and
  compile-time termination conditions. A timeout cannot stand in for a
  source judgment. Runtime divergence is observable behavior.
* Preserve the public interface, allowed host effects and every permitted
  client context. Each context has an execution, every target outcome is
  allowed, and every required alternative remains possible. Comparing
  printed output alone misses all three distinctions.
* For valid standalone output use the files actually returned with the
  requested settings and required collection paths. No source repair,
  retry or extra behavioral switches. Invalid standalone output may defer
  an error only with independent rejection and the required paired refusal.
* Include the original diagnostic causes, linked image at build exit, run
  arguments and outcome, vet verdict and evidence, and authorized edits
  across configurations including the second application and files at exit.
  Vet may report a genuine gap. A false safe result fails the claim.

### What is conditional

| Fixed external input | Permitted meaning | Still owed by Thor |
| --- | --- | --- |
| [Deployment](b10/HostRust.lean) | Installed bytes, tool availability, supported profiles, resources and the baseline site | Resolve the right workspace, satisfy prerequisites, build and actually load the right executable. |
| [Rust](P3RustOperations.lean) | Meaning of Rust and Cargo operations on arbitrary supplied inputs, including scripts, errors and required choices | Establish defined execution of Thor's own code, dependency selection, parser invocation, scheduling, caching and delivery. |
| [Odin](P3OdinOperations.lean) | Inherited operations, native typing, execution, linking and reports on the supplied files | Show that Thor's parser, runtime, generated helpers and output are correct and the actual job and files have the required behavior. |

Use the [six provider laws](P3ExternalContracts.lean) and [conditions on
invocations](audit/trust.md#conditions-on-invocations-and-providers). External
library contracts apply on their stated domains. Thor must establish those
preconditions. A successful Thor build, the correctness of a handwritten
model of Thor or a faithful third-party extraction of Thor is **not assumed**.

There is no claim that arbitrary records of type `Imports` satisfy the duties.
For example, [a reader that refuses paths containing a slash](b10/HandoffCases.lean)
can preserve the provider laws while refusing `rust/src/main.rs`.
Choosing an accommodating reader inside a proof would be equally unsound.
[Strict B10](b10/README.md) still needs an independently justified binding.
Keep `external_input.binding` unset, `proof_only` false and `proved` false.

## Proof inventory

The [draft](production-theorem.lean.in) needs **one construction and 28 proofs**.
All are open. The [audited ledger](audit/obligations.json) gives direct Lean
dependencies. The tables give a suggested way to divide the work. They do
not add hypotheses. One proof can cover all recipes by quantification.

### Shared construction

The [observer](P3RevisionObserver.lean) sees the request and the physical
prefix up to the current point. Choose it once, before the offline, source,
bundle and development recipes and before any choice of provider.

| Slot | What to establish | Useful first check |
| --- | --- | --- |
| `observer` | Construct the shared annotator for private selections and vet evidence. | Two identical prefixes with different future replies must produce the same annotations. |

### External existence

For each recipe establish [Live](P3ExternalContracts.lean) before assuming
any provider laws. These are the most directly blocked by unbound meanings.

| Slot | What to establish | Useful first check |
| --- | --- | --- |
| `live.consistent` | One provider obeys all six laws together. | Reject an empty provider class even when implications hold vacuously. |
| `live.rust` | Some resolved executable has defined Rust behavior on the baseline. | A reader rejecting every crate cannot qualify. |
| `live.odin` | A baseline Odin entry is accepted with normal service and a permitted caller. | A check-only result cannot witness an executable. |

### Revision and delivery

For **every** conforming provider, establish [Link and OrdinaryDomain](P3RevisionLink.lean).
The consistency witness above cannot select a preferred provider. Work on
trace and replay lemmas can proceed before binding the production toolchains.

| Slot | What to establish | Useful first check |
| --- | --- | --- |
| `link.built` | Resolve the exact pinned workspace and build on each equipped host. | Change the entry or omit one original file. |
| `link.defined` | The resolved Rust application has defined behavior on all covered requests. | Include invalid input and paired checks. |
| `link.loaded` | The loaded bytes are those actually built. | Swap in an executable from an earlier revision. |
| `link.observedRuns` | Preserve progress and all physical traces in both directions. | Detect a missing alternative or an invented public event. |
| `link.services` | Match dependency reads, attempts and replies using the right snapshots and limits. | Change a dependency between cache lookup and retry. |
| `link.emitted` | Connect actual jobs or the standalone receipt to the independent Odin result. | Reject dependence on a repair pass or extra flag. |
| `link.returned` | Check binaries and edits against the same physical exit. | Remove a published file or change an untouched source before exit. |
| `ordinaryDomain` | Exhibit valid and invalid requests for build, run and vet on one fair baseline attempt. | Require both outcomes in the source rules without presupposing compiler success. |

### Source interpretation

These [Coverage](P3FinalClaim.lean) fields are good candidates for shared
lemmas over the language rules. Their full statements still use the chosen
source interpretation and equipment. They do not depend on first obtaining
a successful translation.

| Slot | What to establish | Useful first check |
| --- | --- | --- |
| `coverage.read` | Every admitted entry has a reading. | Include malformed text and a missing dependency. |
| `coverage.grounded` | Every reading connects to original syntax, settings and justified locations. | Reject a diagnostic that points only into generated code. |
| `coverage.classified` | Every reading yields a decision or a derivation of static divergence. | Distinguish a runtime loop from a compile-time loop. |
| `coverage.faults` | Mandatory rejection cannot disappear. | Try a reading with a required error and an empty diagnostic list. |
| `coverage.agreement` | Every reading agrees with the selected decision including permitted host logs. | Reorder independent work while keeping effects paired with the right result. |
| `coverage.literals` | Derive the nested literal family from the input. | Vary nesting and the unselected arm rather than enumerating fixtures. |

### Commands

[Correct](P3Standard.lean) uses the decision derived from source. The first
seven fields and the nested local family need real implementation behavior.
The last three witness nonempty source cases for generation and paired
checking. They do not assume that the compiler delivers those cases.

| Slot | What to establish | Useful first check |
| --- | --- | --- |
| `commands.valid` | Deliver preserving Odin for every valid invocation. | Detect a repeated index expression even when its final value is unchanged. |
| `commands.invalid` | Refuse with original causes or meet both conditions on deferred rejection. | Supply a standalone refusal with the wrong paired outcome. |
| `commands.build` | Deliver the requested linked image with correct behavior. | Distinguish a matching filename from the right program. |
| `commands.run` | Start and wait for the right image with the requested inputs and outcome. | Change one argument or lose the child exit status. |
| `commands.vet` | Justify reports, traces and status from actual source behavior. | Separate an unknown case, an evidenced failure and a false safe report. |
| `commands.rejected` | Refuse mandatory errors without a binary, child or verdict. | Check effects as well as the diagnostic. |
| `commands.edits` | Justify permitted edits across configurations and stable reapplication. | Preserve an import used only by a different target. |
| `commands.locals` | Establish executable delivery for the whole nested local family. | Check an unused warning-only declaration inside a branch. |
| `commands.ordinary` | Provide the positive source example. | Check the original and paired request for the ordinary example. |
| `commands.warning` | Provide the warning-only source example. | Require a valid decision for the unused local. |
| `commands.mandatory` | Provide the mandatory rejection example. | Require rejection of the immutable write on both routes. |

## Where to spend proof effort

The slots above are the logical shape of the goal. They are not equally
sized tasks. For example, a fully general proof of `commands.valid` would
involve most language features. Prove smaller facts where a rule is
independently specified, then explicitly prove its connection to the
corresponding command before retiring a slot.

| Priority | Start from | Next useful generalization | Contributes to |
| --- | --- | --- | --- |
| 1. Ownership and safety | [Borrow validity](P3GeneralLifetime.lean), [custody](P3GeneralSpecCustody.lean), [report transport](audit/Transport.lean) | Follow the same owner through replacement, aliases and a call. Carry the failure site or surviving owner to the observed result. | `coverage.agreement`, `commands.valid`, `commands.vet` |
| 2. Evaluation order | [Argument order](P3GeneralOrder.lean), [indirect calls](P3GeneralIndirect.lean) | Relate the ordered trace to emitted temporaries even if evaluating an argument changes the saved destination or callback. | `commands.valid`, `link.emitted` |
| 3. Cleanup and exits | [Deferred control](P3GeneralControl.lean), [result packing](P3GeneralSpecEntry.lean) | Compare captured unnamed values and reloaded named values after cleanup, including early exits. | `commands.valid`, `commands.run` |
| 4. Compile-time work | [Staging](P3GeneralStage.lean), [scheduled tasks](P3GeneralSpecProgram.lean) | Preserve required host effects and the reconstructed value for every legal schedule. | `coverage.classified`, `coverage.agreement`, `commands.valid` |
| 5. Generic calls | [Specialization](P3GeneralSpecialization.lean), [calls and ownership](P3GeneralSpecContracts.lean) | Preserve actual bindings and callback identity through instantiation, defaults and return. | `coverage.grounded`, `commands.valid` |
| 6. Type selection | [Queries](P3GeneralQueryProofs.lean), [composed syntax](P3GeneralSpecComposition.lean) | Prove the selected candidate and its constraints correspond to the original use site, including ambiguous calls. | `coverage.faults`, `coverage.agreement`, `commands.invalid` |
| 7. Cache reuse | [Cache erasure](P3CacheErasure.lean) | Establish the real key and decoder premises for fresh answers after changes of input, options or dependency. | `link.services`, `commands.valid`, `commands.invalid` |
| 8. Expression lowering | [Typed translation scope](../../docs/validation/translation-gate.md) | Connect a bounded translation check to the matching source and output instead of extrapolating from passing samples. | `link.emitted`, `commands.valid` |
| 9. Delivery and deployment | [Exit checks](audit/ExitCases.lean), [binding limits](b10/README.md) | Connect the same invocation to the physical files for build and vet edits, then revisit the external interpretation. | `link.returned`, `commands.build`, `commands.edits`, `live.consistent` |

Start with a narrowly stated ownership lemma under explicit source premises.
For example, [oldBorrow](P3GeneralLifetime.lean) already rules out a read
with a stale ticket after reissue. A useful extension would connect
that changed owner to the evidence at a caller using a derived slice.
Vary the branch, cleanup and callback in executable tests. Even a proof
of this extension would still need a connection to actual vet reports.

### Accounting and recheck

Count fields from the production statement exactly once. The [revision
check](revision-bindings.lean.in) repeats the seven link fields for type
checking. The [older worksheets](worksheet.py) describe alternative
decompositions or restricted targets. Their placeholders do not add to
the 28. The [release checks](../../docs/validation/translation-gate.md)
also have their own scopes.

From the repository root use the reviewed Lean toolchain.

```sh
python3 -m verification.phase3.check --production-inventory
python3 -m unittest verification.phase3.test_workbench verification.phase3.test_definition_audit tests.test_assertion_hygiene
python3 -m verification.phase3.check
python3 -m verification.phase3.check --require-complete
```

The first command prints the recorded inventory. The second checks its
agreement with this plan and exercises invalid inventories. The third
elaborates the real declarations and the separate draft, checks the
[review records](b10/review.json), walks Lean dependencies and exercises
[negative controls](audit/Controls.lean). The expected outcome of the
fourth is **exit 1**, naming the missing external binding, observer and
proofs. Only the third command checks the Lean implication. The draft
does not export a theorem.

The [signature controls](completion_audit.py) first elaborate an unchanged
declaration. They then require a specific rejection for each of seven
changes. Four change the expected proposition by choosing a fresh observer
per recipe, dropping the existence proofs, reusing the offline service for
every recipe, or dropping the ordinary command domain. Three alter the
draft by swapping the fixed interpretation, assuming its own conclusion,
or supplying a dummy observer instead of recording an open witness.
The last check protects the inventory. It does not claim that Lean has
ruled out every possible constant observer. A syntax or import failure
alone gives no credit.

### Step 1 review result

Completed locally on 2026-12-26 with Lean 4.37.1. The focused run reused
completed units from the same clean Phase 3 rebuild and checked the
statement, its imports, all six binding reviews and the controls. It
matched 380 pinned compiler inputs and 374 statement modules. The kernel
walk covered 22,380 theorem declarations and their dependencies across
648 modules. The dependencies of `exactSlots`, `handoff` and `sufficient`
use only `propext`, `Classical.choice` and `Quot.sound` as axioms.

All seven altered statements were rejected and all 104 focused Python
tests passed. The strict guard returned 1 for the expected open items.
The longer general workbench was stopped before its unrelated examples
and surface comparisons finished. The focused run excludes those checks.
Local logs are in `dist/validation/phase3-proof-sheet/conditional/`
under `focus.log`, `tests.log` and `strict.log`.
