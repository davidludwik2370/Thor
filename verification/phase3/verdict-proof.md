# Project memory verdicts in the model

[Roadmap](memory-roadmap.md) · [Source judgment](P3Verdicts.lean) · [Function proofs](function-proof.md) · [Lean files](../practical/verdicts) · [Evidence](../practical/verdicts.json)

## Stage 6 handoffs

Each row connects a [memory inventory](memory-inventory.md) item to general
Lean results and a separate control. These are results for resolved programs.
The production obligations remain open.

| Item | Class | Lean results | Control | Boundary |
| --- | --- | --- | --- | --- |
| `program-selection/interaction` | P6 | `Selection.selected Selection.origin Selection.same Startup.complete Guarantee.project` | `InputChecks.duplicate` | Import traversal, effective files and a unique conventional main from a loaded executable request. |
| `phase-switch/interaction` | P6 | `Selection.active Selection.provider Startup.noMissing Startup.runtimeMatch Separation.changed` | `InputChecks.providerSwitch` | Resolved phase answers, active declarations, source bytes and the configuration of this review. |
| `attr-ignore/interaction` | P6 | `Separation.advice Separation.compulsory Separation.mandatory Separation.compileError Separation.malformed Separation.localEdit Separation.independent Separation.original` | `PolicyChecks.protectedEdit` | Original declaration policy, compulsory errors and syntax-checked edit proposals. An edit conveys no execution proof for the changed source. |
| `vet-verdict/extent` | D6 | `Probe.inspected Queue.meaning Queue.capped Search.full Search.sampled Region.everyChoice Table.sound Routes.paid Alternative.independent Guarantee.prefixComplete Guarantee.noFailed Guarantee.feasible Report.delivered` | `PathChecks.afterGap` | Every admitted start and all finite prefixes of the fixed source machine. Faults require a replayable attempt. |
| `vet-verdict/interaction` | P6 | `Composition.fromGraph Composition.permits Composition.checkedStep Composition.safe Alternative.keepFailure Decision.noIncomplete Advisory.observed Advisory.separated` | `ProjectChecks.activeContinuation` | Checked function prefixes, concrete continuations, remaining work and cleanup observations from one analysis. |

## The theorem and its assumptions

Fix an interpretation of the project as a [source machine](P3Flow.lean)
before choosing the analysis. For any review indexed by that machine,
[Report.sound](../practical/verdicts/VtReport.lean) proves the existing
`Vetting.Sound` judgment. [Report.delivered](../practical/verdicts/VtReport.lean)
also proves that the reported visits replay, the command is respected
and the counts and displayed reasons agree. The review supplies no
premise asserting the final safety or failure of the project.

| Memory result | Status | What follows |
| --- | ---: | --- |
| Safe | 0 | At least one admitted entry. For every admissible argument vector and byte stream, every possible finite prefix has legal memory operations, including the next attempted operation. No reached instruction ends in a missing semantics step. No displayed trace or remaining safety gap. |
| Unsafe | 3 | At least one real startup and sequence of choices reaches the offending operation. The prefix is legal, the last access is identified and illegal, and the reported sites are in order. A different unresolved path may remain. |
| Undetermined | 0 | At least one reason, no violation trace. There is no claim of safety, failure or nontermination. |

These are ordinary memory verdict statuses. Mandatory compile errors
produce no verdict. Escalation of advice to a command failure is a
separate policy. A trap, return or process exit ends that path after
checking the preceding operations. A missing semantic rule blocks it.
The claims cover the modeled memory accesses and authority checks.
They do not assert absence of leaks, progress or general race freedom.

[Guarantee.project](../practical/verdicts/VtGuarantee.lean) specializes
the result to the effective project collected from a world, platform,
prepared command and resolved phase answers. The import frontier must
be empty. The entry must be unique in the selected main package with
the conventional signature. One entry declaration can admit many
initial machine states. Inspection binds the selected file contents,
active declaration sites, active import sites and providers, root, host
and normalized command. A change to a guarded import alone was missing
from the initial model key. The regression holds the pages and globals
constant and switches just that import.

A required runtime review must match the supplied dependency manifest
and the modeled profile. Both a failed preflight and a failed late
check withhold definite conclusions, including a tentative violation.
The model takes the required manifest, resolved phase answers, machine
interpretation, primitive operation semantics and accepted program as
inputs. It does not establish that the Rust frontend supplies those
exact inputs, discovers all runtime dependencies, or implements the
analysis. That is the separate correspondence question.

## Why the evidence suffices

1. [Search](../practical/verdicts/VtSearch.lean) derives states from
   startup arguments and stdin. A finite enumeration needs a proof of
   coverage of **all** initial states. A partial list can demonstrate a
   fault. The missing class of inputs is an explicit blocked arm that
   consumes budget. A successful sample cannot establish safety.
2. [Probe](../practical/verdicts/VtProbe.lean) reduces arbitrary choices
   to one or two only with a proof about the actual next instruction.
   A fork owes both arms and retains the remaining depth. The
   [queue](../practical/verdicts/VtQueue.lean) preserves these obligations
   and replays the existing visit semantics. The limits are 32 visits
   and 16,384 steps per path. A pending path at the limit or the final
   blocked branch prevents exhaustion.
3. [Alternative](../practical/verdicts/VtAlternative.lean) may replace
   incomplete search with a whole new proof over the same machine.
   It cannot replace a confirmed violation. All four structural methods
   must validate actual operations against the current heap. A
   [table](../practical/verdicts/VtTable.lean) checks every represented
   state at each join, including distinct heaps at the same instruction.
   [Routes](../practical/verdicts/VtRoutes.lean) charges even a failed
   candidate's full state count against a shared 4,096-unit ceiling.
   This model cost is conservative per submitted table. It does not
   measure the number of Rust instructions.
4. [Rights](../practical/verdicts/VtRights.lean) checks direct windows,
   live copy roots, nonoverlapping supplied sibling ranges, or
   parameter-relative actuals. A consuming operation also requires the
   full live owner and no conflicting loans or pins. These are local
   access checks. Completeness of a copy graph or of a partition is
   never inferred from hints. All reachable operations still need
   coverage. Symbolic alternatives require proofs for every represented
   state and every transition, even for infinite state spaces.
5. [Composition](../practical/verdicts/VtComposition.lean) reuses
   Stage 5 only at a checked body prefix or visited invocation. The
   heap, site, attempted access, effect and resulting heap must agree.
   The caller must still justify the successor. In the reader example
   the loop accepts arbitrary bytes and any number of visits. A variant
   that reads the released view on return cannot have a safe proof.
6. A proposed trace is checked from its input and choices, independently
   of its description. The last attempted operation must actually fail.
   An opaque operation, an impossible branch or an invalid byte stream
   cannot provide that witness. A candidate never supplies its own
   machine state.
7. [Separation](../practical/verdicts/VtSeparation.lean) retains
   compulsory checks even when advice is muted. Malformed policies
   block delivery. Proposed edits are lexed and replayed against the
   original bytes. This checks edit eligibility only. Applying a batch
   across configurations requires the separate edit policy. A new
   snapshot needs its own review. [Advisory](../practical/verdicts/VtAdvisory.lean)
   keeps definitive leaks, possible leaks and cleanup budget stops
   separate. Removing an optional owner finding needs covered sites
   and a nonempty history of successful releases. A later success
   cannot erase a missed release. The completeness of supplied cleanup
   observations is outside the memory verdict.

## Reproduction

Run these commands from the repository root.

```sh
python3 -m verification.practical.verdict_proof recorded
python3 -m verification.practical.verdict_proof check
python3 -m unittest tests.test_practical_verdicts
```

The first checks the saved results and their inputs. The second rebuilds
the proof chain, checks the Lean declarations with warnings as errors
and compares the generated results with independent Python expectations.
The selected release check runs this stage after the function proofs.
The tests also reject missing controls, changed statements, unsupported
axioms, altered sources and incomplete or reordered comparisons.

## Reviewed run

The clean replay checked 27 modules with 127 general theorems, 14
fixture or control theorems and 54 named guard groups. The dependency
audit allows only `propext`, `Quot.sound` and `Classical.choice`.
The [saved statements and dependencies](../practical/verdicts.json)
are pinned by the [release driver](../practical/verdict_proof.py).

| Independent comparison | Rows | Distinguishing cases |
| --- | ---: | --- |
| Paths | 4,096 | 102 exhaustive successes, 57 independent proofs, 1,876 witnessed faults and 2,061 unresolved results. The sequence of fault sites and any prior gap must match. |
| Joined regions | 1,024 | All subsets of five states under four methods and eight hint combinations. Only 20 close. |
| Access rights | 216 | Nine checks per row, including transfers and relocation. Reissuing an owner changes the valid ticket without moving the bytes. |
| Project reports | 256 | 18 safe, 56 unsafe and 182 undetermined. Compare status, trace length and reason count under early and late review outcomes. |
| **Total** | **5,592** | All matched. |

These finite comparisons check the executable definitions. The
general results also cover paths beyond these examples. For instance,
[ProjectChecks](../practical/verdicts/VtProjectChecks.lean) resolves a
conditional declaration and uses its presence to choose between two
manually specified caller behaviors. [CallChecks](../practical/verdicts/VtCallChecks.lean)
establishes the successful reader's invariant for all byte streams
and loop counts. The fixture does not translate arbitrary procedure
bodies into machines.
