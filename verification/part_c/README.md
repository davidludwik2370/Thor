# 8.13 C and D proof handoff

This is the Phase 1 development outline. The release modules live in
[proofs](../../proofs/). Keep the draft out of their import graph. Read
the [roadmap](../../docs/validation/translation-813.md) for the claim and
[progress](../../docs/validation/translation-progress.md) for the latest
checked status. Use this checkout on the Mac. No remote access is needed.

## Instructions for Sol

Work through C1–C7, then the five independent D lemmas. Start here from
the repository root.

```sh
verification/part_c/sol next
verification/part_c/sol show blockSuffix
verification/part_c/sol check
```

* Write **only the tactics after** `:= by` in
  `verification/part_c/solutions/<theorem>.proof`. Use one file per
  theorem, beginning at column one. Keep indentation within cases. Do
  not include the declaration, `by`, imports or Markdown. Use local
  `have` statements for intermediate lemmas.
* `show NAME` gives the exact goal, permitted earlier tasks, relevant
  file and destination. Inspect the surrounding template for local
  notation and the definitions in the indicated module. All imported
  proved library results are available. Submit related lemmas in small
  groups. An earlier task used in a proof must also have passed.
* Use `check` after each group and fix errors before advancing.
  `next` and `status` look only at filenames and the pinned inputs.
  They never certify a body. `check --json` reports the current kernel
  dependencies, axioms and status for each declaration. The first
  uncached run compiles 366 imports. Their contents are checked on reuse.
  `--fresh` forces a rebuild. Each check elaborates the full draft in
  a new temporary directory, then reads back the declarations in a
  second Lean process.
* If a statement appears false or needs a new definition, record its
  name, the shortest reproducer, relevant hypotheses and what needs
  review in the progress file. Leave its slot **empty**. Continue with
  independent proofs. Do not edit the plan, inputs, checker, release
  files or review fingerprints. Never add a hypothesis, change a
  definition, increase a limit or add an axiom to finish a task.
* Update the progress file after each group. Record which checks ran,
  remaining blockers and actual proof counts. Keep any personal scratch
  work outside this directory. There is no need to read the large
  machine-generated review file into the conversation.

Three checked examples are included. [traceDeterministic](solutions/traceDeterministic.proof)
uses an imported fact, [composeSemantics](solutions/composeSemantics.proof)
composes the preservation relation and [noEmptyBehavior](solutions/noEmptyBehavior.proof)
uses progress. Keep them. They leave **63 C and four D bodies** to write.
Only registered leaf names are accepted.

### Completion checks

| Command after `verification/part_c/sol` | Required result |
| --- | --- |
| `check` | All submitted terms pass. Untouched holes and conditional joins are reported. |
| `require-c` | All 65 C proof bodies pass, including supporting lemmas outside the current root. |
| `require-proofs --fresh` | All 70 writable bodies pass after rebuilding imports. |
| `require-complete` | Intentionally fails throughout this handoff. The independent production and D5 review is still required. |

Run `python3 -m unittest verification.part_c.test_check` and
`python3 tools/translation_gate.py check` before handing back to Astra.
Keep the 189 open obligations on the release ledger. Only an independent
review can change the release claim.

## What fits together

The [work list](work.json) has a proof direction and production
requirements for each of the 44 C steps and five D steps. The C1.5
header work starts with [the shared physical input](plan/01-Header.lean.in).
Its closed counterexample distinguishes interleaved tags even when the
legacy reader cannot. The independently usable support work continues
in [frontend](plan/04-Frontend.lean.in), [lowering](plan/05-Lowering.lean.in),
[emission](plan/06-Emission.lean.in), [storage](plan/07-Cache.lean.in)
and [physical input and delivery](plan/08-Request.lean.in).

The [boundary](plan/02-Boundary.lean.in) separates a valid source,
mandatory rejection and unconstrained inputs. A pass must produce a
result on valid inputs. Mandatory rejection can propagate to a later
phase only if appropriate diagnostics map back. A failed build, timeout
or empty diagnostic cannot be a mandatory refusal. A target must have an
execution in every permitted context, preserve the public interface,
avoid new behaviors and retain required choices. Silent divergence and
an infinite stream of effects are distinct observations.

The [machine](plan/03-Machine.lean.in) uses a separate invariant and
decreasing rank for each pass. Prove a rank for each terminating
compilation from the independently stated domain. Never assume that a
model fuel value suffices. This imposes no termination requirement on
the compiled program. The [case split](plan/10-Cases.lean.in) consumes
five entry proofs and 31 local transition proofs in actual pipeline
order. The [replay argument](plan/09-Replay.lean.in) allows later
lookups to depend on earlier answers. Physical publication and recovery
must still be related to those operations.

The [audit](plan/11-Audit.lean.in) indexes each proof by its exact
obligation and companion. The [delivery argument](plan/12-Delivery.lean.in)
uses the independent request and target meanings to recover
`ThorBoundary.Correct` and `ThorBoundary.Rejects`, required outcomes,
host effects and diagnostic origins. The [instantiation](plan/13-Instantiation.lean.in)
makes the remaining dependencies of `production` and `releaseRoot`
explicit. Both terms still depend on admissions.

### What must come back for review

The current release root reaches **15** of the 70 open lemmas before
the production proofs are filled. The other 55 give specific facts for
the pending steps. A support lemma can prove something about a parser
fragment, a list of events or a storage projection without proving that
native code executes those operations. The checker reports real term
dependencies. It does not invent links to give supporting lemmas credit.

Four definitions are reserved. Each requires independent source work.
A tactic that gets to choose these definitions could make the goal empty.

| Definition | Evidence required before opening its proofs |
| --- | --- |
| `published` | Fix the source and Odin meanings, valid and invalid requests, platform and resource assumptions, original locations and the shipped invocation separately. Include startup, callbacks, termination, errors, traces and externally observable identities. Never select the domain from successful builds. |
| `implementation` | Give the effective semantics of the actual compiler, including native parsing and binding, all dispatch paths, helpers, physical reads, cache hits and retries. A supplied successful report cannot define the machine. |
| `inductionPlan` | Supply the invariants, ranks, real cache operations and continuations for those machines. Derive the two cache interpretations from real reads and writes. A transcript containing only the already known result is insufficient. |
| `justifiesTicket` | Independently state what closes each reviewed rule, companion, combination and production assignment. Neither a test name nor a boolean saying a proof ran establishes its claim. |

The 47 reserved proof statements comprise the 36 machine fields,
target semantics and two cache connections, seven independent boundary
checks, and the register proof. Freeze each definition as it becomes
available, then replace its dependent reserved proofs with reviewed
subgoals. Review the term dependencies and old scopes again after C1,
C3, C5 and C7. D1 audits the register, D2 the definitions and D3 the
premises. D4 requires a closed `Universal published`. D5 requires the
actual release process to reject a missing, altered or conditional root.
None of these steps is waived by a passing development check.

## Review mechanics

The [review](review.json) fixes the input hashes, per-task statement
fingerprints, dependency lists, 54 production requirements and routes
through all 30 B requirements and seven remaining combinations. The
1,190 register entries comprise 626 obligations, 416 companion uses,
126 production assignments and 22 cross-feature inputs. The scope digest
also covers the B13 exclusions. These entries are bookkeeping, not
1,190 independent theorems.

The launcher pins the checker and review. Compare its review digest with
the separate progress checkpoint. The driver has no mode to accept a new
baseline. Use Lean 4.37.1 in this worktree. The term parser accepts one
tactic sequence in each registered hole. The importer checks the
elaborated type, dependencies through private helpers and transitive
axioms. Completed proofs may use only `propext`, `Quot.sound` and
`Classical.choice`. The only tolerated admissions belong to unfilled
slots, reserved obligations and their explicitly conditional dependents.
The runner is for trusted local proof development. Lean tactics can
execute code, and neither this check nor the local cache isolates
untrusted code. The launcher's fingerprint is a review aid, not a
signature from an independent build service.
