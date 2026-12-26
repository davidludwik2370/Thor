# Step B completion audit

Step B passes only if filling the existing proof holes, with the definitions
and agreed assumptions held fixed, proves the original user guarantee. A
proof about a freely chosen external interpretation does not settle which
interpretation describes the release.

**Complete for the conditional statement.** Step B still needs the
independent deployment and language definitions. See the [disposition](#disposition).

The five stages ran in order on the Mac. The terminal delivery gap below
was reviewed and the approved correction was included before sign-off.

1. State what a user gets independently of the proposed production theorem.
   Start with actual inputs, physical compiler processes, delivered files
   and command results. A valid program must have standalone, behaviorally
   correct Odin with dependency paths alone. Also account for mandatory
   errors, build, run, vet, edits, configurations and caching.
2. In Lean, derive that guarantee using the joint production statement as
   a hypothesis. No admissions or further hypotheses in the implication.
3. Check consistency and sensitivity. Exercise good cases and deliberately
   wrong outcomes, including vacuous domains, evaluation and cleanup errors,
   false verdicts and incorrect standalone output.
4. Trace the observer and all 28 proof fields back to definitions, existing
   proof obligations and the allowed external assumptions.
5. Automate the completion criteria and freeze the reviewed public statement
   only if the review succeeds. Keep production proof status separate.

## Stage 1 — independent statement

The guarantee must apply to each fair invocation at its original
source and configuration, including a warm cache. It must cover all
permitted executions and required behaviors, without requiring every
possible implementation choice to be exercised. Compile-time divergence
and runtime divergence are distinct. For invalid input, a standalone
translation may defer rejection to checking. For valid input the delivered
files themselves must work without repair, retry or extra behavior flags.

[Live estimates](step-b-progress.md)

### Checkpoint on delivery of a build

For an ordinary successful build the user needs the executable at the
requested path when the command returns. The property concerns that
instant, before any unrelated later filesystem change.

* [Client.Built](P3Client.lean#L91) checks placement, linking, publication
  and status. [Client.noStaleBuild](P3Client.lean#L156) relates each
  published image to the link product.
* [External.step](P3FinalStation.lean#L47) samples the disk on publication.
  A later internal step advances without a log entry. The exit step
  supplies a receipt. [Native.finalize](P3Native.lean#L209) checks this
  receipt for a generation with no launches. A linked build has a launch.
* The [physical trace](P3ExternalExecution.lean#L48) can distinguish the
  disks. Equality of observed and unannotated traces preserves those
  differences but does not say which disk is correct.

The [draft](audit/UserGuarantee.lean#L64) separates the proposed physical
exit requirement so it can be reviewed before integrating it with the
command laws. The requirement uses the actual terminal snapshot from the
same invocation. It requires a run and checks all its permitted traces.

### Finding and decision

[BuildExit.lean](audit/BuildExit.lean) establishes three local facts.

1. An ordinary build record with selection, invocation, linking and
   publication satisfies the existing command check. Finalization returns
   success for every possible receipt.
2. For every choice of final disk, the model can step from publication
   through internal work to the same successful exit with no extra log
   event. This uses the station's actual step definition.
3. A retained executable, a missing executable and one with different
   contents give different answers to the proposed delivery check.

This isolates insufficient evidence in the build postcondition. It does
not construct a countermodel of the whole production theorem, establish
that the current Rust code can take all three paths, or change the
standalone Odin requirement. The practical consequence is that a proof
using the public build record alone cannot establish delivery at return.

**Original recommendation, now implemented.** Require the exit snapshot for ordinary builds.
Connect it to the same invocation and the same verified bytes, using the
existing physical trace. Keep this as a production obligation. Do not
assume file retention in the external provider. Check for the same
distinction between recorded edits and the user's final files before
freezing the statement. Keep the original statement for the audit
comparison. A narrow update to the specification and tests is estimated
at 30–90 active minutes, excluding production proofs.

**Local validation.** Built the focused 704-module graph for
`P3FinalStatement` after matching 380 pinned inputs. The draft and the
witness both elaborated with warnings as errors. Lean's `#print axioms`
on `accepted`, `indistinguishable` and `differentDelivery` reported only
`propext`, `Classical.choice` and `Quot.sound`. The audit files are separate
from the production import graph. With its imports on `LEAN_PATH`, check
each file using `lean -DwarningAsError=true`. Stages 2–5 have not begun.

### Revision after review

The original six revision obligations remain unchanged. The seventh,
[link.returned](P3RevisionLink.lean), checks the same compiler image,
input, schedule and terminal status. There must be at least one physical
execution. Every such execution must reach a matching exit carrying
the verified build image or the edited source contents. In the edit case
this includes every written path and every original entry, even on an
empty apply. The separate edit policy still proves authorization,
semantic preservation across configurations and stability on reapplication.
Neither the host nor the Rust and Odin contracts assume file retention.
This brings the worksheet to one observer and **28 open proofs**.

### Stage 1 result

[Guarantee](audit/UserGuarantee.lean) starts with the deployment, language
rules and actual recipe. It does not import the production statement or
the correspondence record. It requires original source judgments for
every admitted fair attempt, with no premise that Thor has succeeded.
It compares the actual standalone files or final launch with an independent
Odin reading. It checks executable runs, the three vet verdicts, mandatory
diagnostics, edit preservation and the physical exit. It retains the
existing scope of ordinary CLI requests, fair schedules, adequate resources,
and terminating source-level static work. The source rules, OS observations
and external languages remain shared definitions.

The [exit controls](audit/ExitCases.lean) now distinguish a retained build,
a missing, replaced, ambiguous or misplaced executable, successful edits,
successful no-ops, lost edits, ambiguous files and changes to a companion.
Both inventory checks and the production signature passed with 28 proof
slots. All 98 existing focused Python tests passed.

## Stage 2 — sufficiency

[Lean proof](audit/Sufficiency.lean) · [observation transport](audit/Transport.lean)

For arbitrary fixed rules, the revised production statement implies the
independent guarantee. This implication has no other premises. The proof
recovers actual readings from the selected answers, carries every allowed
source interpretation through agreement, and uses a unique exit to tie
the command claims to the same execution. Reindexing the Cargo request
preserves every transition after loading. The proof uses no admissions.
Lean reports just `propext`, `Classical.choice` and `Quot.sound`.

This is conditional. The draft production theorem and real service
definitions are not imported as witnesses. In particular, the implication
alone cannot establish that its premise is consistent.

## Stage 3 — consistency and negative controls

[Kernel controls](audit/Controls.lean) check a successful executable
entry, an honest verdict of each kind and the expected sequence of
effects. They reject a wrong branch, duplicate evaluation, reordered or
lost effects, the wrong allocation generation, early or repeated cleanup,
extra or absent outcomes, divergence instead of return, lost required
choices, a missing entry, changed ABI, extra compile-time work, false
safe or unsafe reports, the wrong trace or exit status and an unexplained
undetermined verdict.

For each recipe the guarantee implies a provider and, on one fair attempt,
both a successful result and a mandatory refusal on the same processor
for each ordinary command. A compiler that always accepts or always
refuses cannot satisfy it. The proof also extracts nonempty external
domains, rules out an empty physical build history and excludes retries
on standalone output. The binding checks trace the external laws to
their declared inputs and reject a dependence on Thor success.

These controls establish necessary conditions and concrete local positive
cases. They do **not** construct a complete real-world provider or prove
simultaneous satisfiability of the production obligations. Those depend
on the missing external definitions and subsequent production proofs.

## Stage 4 — proof and definition inventory

[Machine-readable ledger](audit/obligations.json) · [Lean extraction](audit/dependencies.lean.in)

Every slot has a work description and a list of its direct project
dependencies. Lean reads each projection type after removing the record
parameters and self binder. It reads the bodies of the observer type
and ordinary domain directly. Standard library names are excluded.
The existing binding audits and the independent guarantee check the
transitive routes separately. A dependency list alone does not show
that a predicate has the intended meaning.

| Input | Count | Remaining work |
| --- | ---: | --- |
| External interpretation | 1 | Define `documented` with the three independent components below. |
| Observer | 1 | Supply a single function on physical prefixes, then justify its annotations. |
| External nonemptiness | 3 | Establish a provider and usable Rust and Odin domains per recipe. |
| Execution correspondence | 7 | Tie the pinned workspace, running compiler, emissions and final disk to actual services. |
| Ordinary command examples | 1 | Establish success and refusal domains at a common baseline. |
| Source coverage | 6 | Cover all readings and settle mandatory errors, static work, agreement and literals. |
| Command behavior | 11 | Prove translation, refusal, regular commands, edits and nontrivial examples. |

The unbound interpretation is the only **explicit external input** in
the checked signature. It requires a real deployed inventory, a Rust
meaning including build scripts and process operations, and an Odin
meaning including inherited operations, artifact production and replies.
The observer is an existential data witness, not a logical assumption.
The 28 proof slots include showing that those concrete rules admit an
implementation. External toolchain and OS correctness is represented
by the provider laws. Those laws do not discharge any of Thor's own
script, cache, transformation or command duties.

No further free input appeared in this review. This does not guarantee
the existence of those definitions or the truth of every open field.
A concrete interpretation or a proof attempt can still reveal a
mismatch. In particular, proving that these mathematical interfaces
describe the intended real services requires independent review.

## Stage 5 — conditional freeze and completion guard

The [review record](audit/review.json) pins the conditional statements,
not a production release. The [guard](completion_audit.py) is part of
`python3 -m verification.phase3.check`. It requires Lean to check the
implication against the independent guarantee, extract the observer and
proof dependencies, match their ordered ledger and check the source
fingerprint of all 374 modules reached by the two propositions. The
fingerprint includes referenced fixtures and the portable inventory
of the 380 compiler inputs. The proof implementation can be improved
without changing the public guarantee. A change in scope, assumptions,
controls or definitions needs explicit review before replacing the record.
The ordinary kernel audit covers the added proof and control modules.
The worksheet with admissions stays outside that import graph.

Local validation on the Mac used the focused graph, including the final
binding and audit cases, all six binding reviews, the draft signature and
the new guard. The kernel walk checked **27,085 theorem declarations in
719 modules** and their dependencies. All 101 tests in
`verification.phase3.test_workbench`, `verification.phase3.test_definition_audit`
and `tests.test_assertion_hygiene` passed. The full compiler suite and
unrelated proof modules were outside this audit.

Nine temporary negative variants were rejected. They introduced a
hidden admission, an extra axiom, a substituted observer, a missing
return obligation, the wrong side of the exit frame, stale source bytes,
an ignored edit batch, ignored publications or empty physical runs.
The checks use disposable files. The independent positive controls are
kept alongside the theorem. Logs are in the local validation directory
`dist/validation/phase3-proof-sheet/completion-audit`.

### Disposition

**The five audit stages are complete. Step B is open.** The sufficiency
proof establishes the implication under fixed reference rules. It cannot
select the intended deployment or external language semantics.
`python3 -m verification.phase3.check --require-complete` exits with
status 1 while that interpretation, one observer and 28 production proofs
remain open. A proof-only handoff still requires the external definition
and review of its assumptions. It does not require discharging the
production proofs during Step B.
