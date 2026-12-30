# Checked function safety in the model

[Roadmap](memory-roadmap.md) · [Caller contract](../../docs/fn-memory-safety.md) · [Call proofs](call-proof.md) · [Evidence](../practical/functions.json)

## Stage 5 handoffs

Each row names a general result and a separate control. The classification
comes from the [memory inventory](memory-inventory.md). The proof concerns
the resolved operations described below. These rows do not change the
production verification counts.

| Item | Class | Lean results | Control | Boundary |
| --- | --- | --- | --- | --- |
| `program-migration/interaction` | P5 | `Policy.perFile Profile.location Profile.interval` | `PolicyChecks.declaringFile` | Selected pages, retained occurrence and original package marker. |
| `eval-order/extent` | P5 | `Kernel.attempt Kernel.ledger Segment.reached Whole.checked` | `SiteChecks.exactReceipts` | Every attempted prefix of the given control machine, including generated slots and the three call phases. |
| `eval-choice/extent` | L5 | `Control.selected Control.registered Control.elision` | `SiteChecks.selectedRegistration` | The executed arm registers cleanup on its own cursor. An omitted assertion skips its operands. |
| `eval-trap/extent` | P5 | `Kernel.outcome Guards.bounds Guards.shortage Guards.excess Splice.nilStops` | `JoinChecks.beforeTrap` | Distinguish guarded stops from unsupported operations. Size, service failure, nil dispatch and bounds are separate from assertions. |
| `eval-trap/interaction` | L5 | `Control.guarded Control.stopped Segment.prefixSafe Whole.normal` | `LoopChecks.cannotHide` | A stopping prefix must be legal. Only a normal exit has settlement duties. |
| `index-sequence/interaction` | P5 | `Profile.exactWindow Guards.storedHeader Control.rebound Guards.issuedRead` | `PolicyChecks.savedAlias` | Evaluated sequence headers, fresh reserved place, signed index and exact byte projection through rebinding. |
| `optional-panic/interaction` | L5 | `Guards.orPanic Guards.noContinuation Control.stopped` | `PolicyChecks.abortStops` | The status is a resolved Boolean. The failed arm stops before pending cleanup or the next operation. |
| `fn-input/extent` | P5 | `Coverage.whole Coverage.normal Entries.universal Entries.stale Reader.universal Project.reachable Whole.checked Teams.prefixSafe Launch.dispatch` | `JoinChecks.conditionalRead` | Nonempty input families, aliasing, checked targets, all choices of inspected helpers and separate independent worker entry. |
| `phase-policy/interaction` | P5 | `Project.staged Project.required Policy.demand Policy.skipped` | `PolicyChecks.phaseChoice` | Scheduling of an already resolved call under an exact transitive effect summary. |
| `emit-policy/extent` | P5 | `Emission.inherited Emission.projection Emission.protectedAccess Emission.certified` | `SiteChecks.localOverride` | Effective command, file, procedure and statement settings in ordinary profiles. Local bounds omission requires all possible operands to fit. |
| `emit-policy/interaction` | P5 | `Policy.checkedBody Policy.noUnchecked Policy.fixedBounds Emission.projection` | `SiteChecks.noSyntheticEffects` | Checking-only projections never execute. Global bounds opt-out is outside the theorem. |

## What acceptance guarantees

Fix a resolved machine, its source labels, input predicate, entry states
and publication rule. For every valid input to an accepted function, every
attempted access on every reachable finite prefix is legal in the current
heap. The caller keeps its prior storage and the function can mutate only
private storage. A normal return must publish a valid result and settle the
recorded ownership obligations. A trap ends execution with its prefix checked.
There is no promise of termination or successful allocation.

The input domain comes from the specification before checking. It must
contain at least one entry. A list of tested inputs suffices only with a
proof that it covers precisely this domain. The caller supplies initialized,
live arguments of the declared types and keeps borrowed storage stable.
A non-nil callback satisfies its declared contract. No concurrent writer may
invalidate a borrow.

### From checks to all reachable states

1. [Kernel](../practical/functions/FnKernel.lean) uses the execution
   machine's instruction selector. A plan proves that every choice selects
   the same instruction as one of its checked alternatives. The review
   checks each step, the caller frame and the ownership ledger. A finite
   search that runs out of steps fails. An invariant may end a search at a
   loop head only if every represented configuration and ledger has its
   own check extending at least one step. `derive` constructs the closed
   invariant from these checks.
2. `Kernel.Prefix` follows attempted moves without requiring legality.
   `recorded`, `attempt` and `ledger` recover the legal history, current
   aliases and exact outstanding obligations. This includes the next
   access before any terminal observation. An illegal read followed by
   a trap still refutes acceptance.
3. [Coverage](../practical/functions/FnCoverage.lean) derives
   `Functions.PureBody` and lifts that argument over the whole domain.
   `normal` proves existence of a publication and correctness of every
   allowed publication. `noScratch` shows that any surviving new object or
   owner is reachable through the returned values. `refused` and
   `unsupported` rule out acceptance for a reachable illegal operation or
   unsupported stop. These are distinct from a language trap.
4. [Project](../practical/functions/FnProject.lean) requires the checked
   profile, resolved slot signatures, graph validation and entry checks
   for every catalog row. It derives the body obligations and prefix
   result at every reachable specialization. The graph and source
   interpretation must accurately represent the intended project.
   [Entries](../practical/functions/FnEntries.lean) specializes the entry
   rule to arbitrary lists of eligible borrowed byte views, allowing
   overlap. Its universal premise requires the checks for every admissible
   heap and argument list. An inspected helper accepting a retired header
   must avoid accessing that allocation through **any** alias.
5. [Reader](../practical/functions/FnReader.lean) instantiates the
   invariant for an unbounded counter and any current ticketed subview
   of a well-formed heap, including an empty subview. The reader can
   return at any visit or continue reading forever. The heap must have
   a valid entry and earlier owner tickets below its next generation.
   [LoopChecks](../practical/functions/FnLoopChecks.lean) separately proves
   that no certificate can accept a loop whose second visit reads beyond
   the view. An omitted head or altered ledger fails the finite table.

### What crosses a call

[Whole.checked](../practical/functions/FnWhole.lean) covers three parts
of one resolved call. The caller evaluates its arguments, a chosen body
executes and the caller resumes with the published result. None of the
three operational paths assumes that the attempted access is legal.
[Splice](../practical/functions/FnSplice.lean) reconstructs the entry heap,
argument handles and outstanding charges from the actual argument trace.
Every runtime choice of a copied callback corresponds to an inspected
alternative. A known closed nil target is refused. A runtime nil requires
a guard and stops before entry. `Whole.normal` accounts for both the earlier
charges and the imported generation on normal exit.

The [example](../practical/functions/FnJoinChecks.lean) allocates owner 2
and can trap before invoking either of two generic specializations.
[The actual release logs](../practical/functions/FnSiteChecks.lean)
are `[3, 2]` for direct publication and `[4, 2]` for a copied result.
The trap path produces no return. The argument block must reach genuine
fallthrough. An explicit return with an empty result list had the same
value shape. The checker now distinguishes those edges and declines
this call decomposition for the explicit return.

### Policy and independent workers

[Emission](../practical/functions/FnEmission.lean) uses the original
source site and the effective global, file, procedure and statement
settings. The sequence must fit its backing and the site must have a
known dialect. An ordinary out-of-range access traps. Local bounds
suppression requires a proof covering all possible operands. The
finite adapter takes a separate coverage premise. Global
`-no-bounds-check` is outside this theorem. A saved header uses a fresh
reserved slot. Rebinding the source retains the captured window. A
release or relocation cannot justify reading through an expired handle.

Disabling assertions omits their operands and leaves mandatory checks
active. The size test checks the mathematical byte product against a
supplied limit and models failure of the allocation service. Optional
failure uses an already evaluated Boolean status. The staging result
uses a complete transitive effect summary. Inactive work is omitted and
an active required call must execute or be rejected.

[Teams](../practical/functions/FnTeams.lean) checks all send orders,
remote or inline execution, and completion orders for independent
read-only jobs in a fixed registry. There are two events per job and a
final state check. Each launch checks its body before any wait. Normal
completion accounts for each job once and permits closing the owned
results once in any order. A single scheduling successor for a job
requires [agreement](../practical/functions/FnConsensus.lean) across
**all** its normal callback returns on the published heap and owner
slots. The [mixed-choice test](../practical/functions/FnTeamChecks.lean)
shows why looking only at the two uniform paths was insufficient.
A trapping arm has no normal successor. Lane assignment uses successful
worker selection and equal logical extents.

## Remaining correspondence work

These results apply to the specified machines. The following facts still
need independent evidence when comparing them with the compiler.

* The Rust frontend must recover every relevant specialization, input,
  effect, alias, guarded instruction and choice. The model takes the
  resolved catalog, interpretation and correct labeling as inputs.
  The byte-view adapter does not provide extraction for arbitrary
  aggregate, string, SOA, container, big-number or pointer layouts.
* The combined call example has one invocation between two fragments.
  The general graph and Stage 4 recursion rules still need concrete
  transitions and continuations for nested calls, recursive changes of
  ownership, escaping callbacks and arbitrary dynamic dispatch.
* Source locations, generated temporaries, actual guard emission, machine
  arithmetic, external allocation and host `#run` behavior must agree
  with the model. A generic trap in the control machine does not certify
  the native diagnostic or its location.
* Worker completion is atomic in this scheduler. Shared writes, moved
  inputs, locks, cancellation, different normal storage outcomes and
  general interleavings need other arguments. A declined certificate
  alone establishes no program error.
* A model proof cannot grant a production vet verdict. Stage 6 concerns
  verdicts in the model. Stage 7 compares observable compiler behavior
  with independently derived expectations.

## Reproduction

Run at the repository root. The first command checks the reviewed record.
The second rebuilds the proof chain and regenerates the observations.
The selected release check also replays this stage after the call proofs.

```sh
python3 -m verification.practical.function_proof recorded
python3 -m verification.practical.function_proof check
python3 -m unittest tests.test_practical_functions tests.test_assertion_hygiene
```

The Mac replay checked 26 modules, 105 general theorems, 13 control
theorems and 27 labeled guard groups. The declaration audit checks
signatures and dependencies, allowing only `propext`, `Classical.choice`
and `Quot.sound`. The [independent expectations](../practical/function_proof.py)
matched the [Lean output](../practical/functions/FnGrid.lean) in order.

| Grid | Cases | Observations |
| --- | ---: | --- |
| Index and policy | 2,592 | 540 projections, 392 traps and 1,660 excluded configurations or operands |
| Callback and resumption | 512 | 51 accepted across target choice, input lifetime, continued use, cleanup and budget variations |
| Aliases and exits | 256 | 73 accepted across publication, immediate or deferred release, assertions and stops |
| Allocation size | 480 | 107 supplied sizes and 373 stops including failed service, negative counts and excess products |

The 3,840 comparisons exercise the definitions. The general results
above come from the Lean proofs. No new search budget or runtime work
is imposed on Thor.
