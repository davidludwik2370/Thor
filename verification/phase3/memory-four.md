# Four steps for memory safety

[Progress and current ETA](../../docs/validation/translation-progress.md) · [Earlier proofs](memory-roadmap.md) · [Generated comparisons](../practical/memory-differential.md) · [Caller contract](../../docs/fn-memory-safety.md)

## Plan saved 2026-12-29

The priority is to detect a bad acceptance of a checked function or an incorrect safe verdict, including errors that only appear after lowering. Work in order. Baseline estimates are active engineering time. Reassess after the first proof in each step and after 10–15 hours. Count completed, reviewed tasks against the work below. Keep the overall percentage separate from existing model inventory counts.

| Step | Existing basis | Additional work and completion check | Estimate |
| --- | --- | --- | ---: |
| 1. Checked functions | [Function soundness](function-proof.md), [storage](storage-proof.md), [calls](call-proof.md) and [cleanup](cleanup-proof.md) | 1a. Interpret aggregate, string, container and SOA storage. 1b. Prove nested call, recursive ownership and callback composition. 1c. Connect recent safety rules to these proofs. 1d. Audit assumptions and check positive and negative controls, including traps and bad intermediate accesses. | 4–8 h |
| 2. Project verdicts | [Verdict soundness](verdict-proof.md) and the seven extensions in the tracker | 2a. Arena generations, map aliases and borrowed set keys. 2b. Dynamic growth, relocation and nested storage. 2c. Returned owners, specialized helpers and callbacks. 2d. Loop summaries, branch merging and deferred operations. 2e. Inventory every independent route to a safe verdict, check the evidence it owes and exercise missing coverage. | 6–12 h |
| 3. Independent comparisons | [Python model and production runs](../practical/memory-differential.md), existing Lean grids | 3a. Pass shared cases through Lean, Python and production Thor. 3b. Expand independently generated, held-out combinations. 3c. Enforce regression checks for disagreement, including deliberately incorrect observations, and rerun the campaigns. | 3–6 h |
| 4. Lowering | [Selected proofs](../practical/selected.md), [checked-function certificates](../../docs/validation/vet-checked-functions.md), [compiler comparison](compiler-comparison.md) | 4a. Allocation, cloning and transfer. 4b. Aliases, slicing, growth and relocation. Reassess after 4b. 4c. Deferred cleanup, early exits and named results. 4d. Calls, generics and callback dispatch. 4e. Temporary storage, staged execution and generated helpers. 4f. Compose the preservation arguments and independently check the emitted Odin, including incorrect transformations. | 12–30 h |

Initial total **25–56 active hours**. High uncertainty, especially at the interface with emitted code. Track each result against its actual domain and record unsupported inputs, rejected evidence and external assumptions.

## Local review on 2026-12-29

The four steps cover the resolved model plus separate comparisons with the shipped compiler. The model shares primitive operations with earlier proofs. The estimates above were for planning and do not measure how much of the Rust implementation is proved.

| Evidence | Result |
| --- | --- |
| Clean rebuild of these 40 Lean modules | 134 declarations including 17 controls, 29 guard groups and 10,698 grid rows matched the reviewed record |
| Independent storage traces | Lean and Python agreed on 20,236 path observations |
| Four rounds and the additional seed | 38,840 command results for 29,538 generated programs matched. Vet identified all 8,222 expected unsafe procedure cases. Both commands refused all 5,491 expected invalid checked functions. |
| Earlier baseline rerun | 3,000 more command results matched, including 876 unsafe procedures and 264 refused functions |
| Native and staged paths | 1,992 observations in the expanded rounds and 2,496 in the baseline matched |
| Separate lowering fixtures | 12 native runs matched. The output checks rejected all 36 mutations. Both static commands rejected seven invalid sources at the expected sites. |

The path comparisons overlap the generated programs. A command count includes both vet and transpile on each checked function. The local compiler used for these comparisons had SHA-256 `0577f1e5b6536bfc84c28687d9bacb284131c35f7c34ad4408463e2b48faca85`.

## Evidence standard

* Reuse the same resolved semantics and checked theorems where possible. A mathematical step needs a general proof with all required premises visible. Distinguish a new proof from an executable check of a particular input. Check Lean dependencies for admissions and unreviewed axioms.
* For checked functions require valid live caller storage, stable borrows, compliant callbacks and checked bounds. Include all attempted accesses before traps, publication on normal exits and the obligations of each resumed caller. For vet, require evidence for all relevant entries and paths or withhold safety. Keep witnessed errors, uncertainty and leaks distinct.
* Preserve search limits of 32 executions, 16,384 steps, 4,096 structural steps and depth 80. Preserve optional advice and mandatory checks. Keep the proof work offline. Use local Mac validation only. Keep the Windows PC out of scope.
* Check each significant rule with controls that distinguish an omitted operation or wrong result. Compare real compiler output and diagnostics where observable. For executable changes exercise checked, assertion-disabled and unchecked optimized builds with explicit result checks. Preserve failures as regression cases and track any remaining uncertainty.
* Universal correspondence to the shipped Rust implementation and native toolchains remains separate. Neither counts of passing tests nor assumed extraction, omitted branches or a supplied safe outcome can discharge that claim.

## 1. Checked functions

The additional [Lean modules](../practical/safety) reuse the existing storage, cleanup and function proofs. [Checked.safety](../practical/safety/MsChecked.lean) takes a resolved signature, a closed local certificate and membership for every fresh, shape-valid input. It derives permissions at every visited point, continuing caller borrows, publication of surviving owners and settlement of named debts on return. This includes arbitrary recursive depth. [DepthChecks.anyDepth](../practical/safety/MsDepthChecks.lean) and `terminates` construct successful calls through every finite sequence of the two example specializations. The certificate checks the base, both targets, all possible outputs and both continuations. Its local segment fuel does not limit call depth.

* [Image](../practical/safety/MsImage.lean) describes resolved finite values. The caller supplies correct types, layout, counts, stable storage and tickets. The model checks backing references and projects read-only handles. A slice can expose less than the allocation. The normalized header sizes are independent of host ABI verification. Cyclic inputs require separate graph evidence.
* [Cells](../practical/safety/MsCells.lean) distinguishes a unique write from an imprecise update and requires a valid read in each covered branch. Placement alone never settles an owner. [Install](../practical/safety/MsInstall.lean) reconstructs published edges. Unseen rows can expire with scratch storage. Naming one charges it, including after resumption. [Debt.imported](../practical/safety/MsDebt.lean) proves its fate.
* The source supplies the complete block choices, specialization keys, saved arguments, callback environment and destinations. The checked table requires coverage of every choice. The proof quantifies over finite prefixes including traps. It makes no termination or stack-resource guarantee. Correct extraction from Rust and machine execution stay outside these claims.

The [release replay](../practical/safety_proof.py) checks sources, statements and kernel dependencies, plus independent comparisons for all 64 nested cleanup combinations and 324 pairs of offsets and lengths. Controls include an omitted target, resume, output or edge, a stale epoch, a lost runtime slot, and an invalid access before a trap.

## 2. Project evidence

[Methods.allRoutes](../practical/safety/MsMethods.lean) characterizes every safe model report, independently of the cleanup findings. A supported project must pass startup and win through a complete search or a complete independent alternative. `independent` derives safety and rules out approval from samples or supplementation of a partly checked path. The [offline checks](../../tests/test_practical_safety.py) flag changes to the Rust decision sites for review. They do not prove the extraction of each Rust method.

| Actual path to the decision | Required evidence in the model | Failure control |
| --- | --- | --- |
| `memory_verdict::analyze` via `execution.main` | All starts covered and queue exhausted. Check each attempted operation, including prefixes ending in a trap. | Missing command line, opaque step or second arm |
| `memory_scalar::main` via `clone_graph` | Each copy has a current owned root and the accessed window fits in it. | Missing root, transferred or retired root |
| via `closed_partition` | Every covered piece disjoint from its siblings, operation local to its piece, no release through a piece | Overlap, wrong extent, consume |
| via `stmt` | Every actual statement on every represented path satisfies the corresponding access rule. Helper claims need the actual invocation and caller continuation. | Lost arm, iteration, callback target or deferred read |
| via `ownership::verify` | Fresh obligations for the complete project with the remaining structural budget. Bind each right to the actual parameter and current heap. | Wrong argument, move through a borrow, reset budget |

Both structural entry sites (execution gap or branch budget) use the same alternatives. The subsequent optional cleanup review can refine warnings only. The final decision also requires one entry point, successful startup checks and no witnessed failure. [Guarantee](../practical/verdicts/VtGuarantee.lean) handles selection and witnesses. The composed evidence constructor in Lean represents reuse within these methods, not an extra production verdict.

* [Inspect](../practical/safety/MsInspect.lean) proves exactly when inspection survives an arena drain. [Table](../practical/safety/MsTable.lean) models maps and sets using resolved key equality classes, complete slot coverage and shallow header aliases. Removing the slot leaves independent payload aliases live until the backing expires. The original borrowed key survives replacement, so an expired key cannot be justified by equal live bytes.
* [Growth](../practical/safety/MsGrowth.lean) separates refusal, in-capacity growth, relocation, unrelated storage and reloading a packed row through the replacement. [Lift](../practical/safety/MsLift.lean) permits reusing a checked call only at a matched move and heap. Publication establishes authority on the returned heap. Each later access needs evidence at that later heap.
* [Cut](../practical/safety/MsCut.lean) proves closure across joins and any number of loop iterations, with a positive-length checked segment from every cut. [Fragment](../practical/safety/MsFragment.lean) interprets defers on the resolved control machine, including assignment before scope exit, pending releases, saved aliases and the current value of a deferred name. Its zero-length case is only a request for separate loop evidence.
* These results require a faithful project machine, correct layout and stable lexical identities, complete dispatch and entry coverage, modeled library effects and the caller contract. They do not infer all such inputs or decide every program. The production limits are unchanged.

## 3. Comparisons on shared inputs

The release proof gate runs [a second interpretation](../practical/safety/MsMirror.lean) of the generated [action sequences](../practical/memory_cross.py) and [container operations](../practical/safety/MsContainers.lean). Packets carry syntax choices and operands. They contain no expected verdict. Both branches of each packet are evaluated independently of the Python memory oracle. For the action machine, success implies coverage of the visited fragment. A [reported fault](../practical/safety/MsFault.lean) requires a prefix of permitted steps and a failing access of the reported kind. A missing interpretation cannot earn credit as a matching fault.

The comparison covers 5,760 product cases in ten families and 4,358 mixed sequences (3,334 original plus 1,024 with seed 940277). That gives 20,236 path observations. The products have 392 distinct normalized descriptions because several source spellings and reader forms have the same storage effect. The mixed sequences all have distinct packets. Keep checking every concrete spelling separately in Thor. Reader dispatch, layout and syntax extraction remain separate obligations. Seed 940277 was added after development of the previous seven improvements. It is now permanent regression data.

To reproduce the compiler comparison after the proof replay, use a single local compiler, a fresh results directory and the commands below. The five campaigns include 29,538 generated sources and 38,840 static observations. Only positive examples are executed natively. The [earlier baseline](../practical/memory-differential.md) is an additional independent regression run.

```sh
mkdir -p dist/validation/memory-four
d=dist/validation/memory-four
for round in one two three four; do
  python3 -u -m verification.practical.memory_campaign --round "$round" --native --jobs 3 \
    --out "$d/$round.jsonl" >"$d/$round.log" || exit 1
done
python3 -u -m verification.practical.memory_campaign --round four --count 1024 --seed 940277 \
  --native --jobs 2 --out "$d/held.jsonl" >"$d/held.log" || exit 1
python3 -m verification.practical.memory_cross "$d"
```

The last check verifies input fingerprints, compiler identity across runs, order, completeness, result classes, diagnostics and safety traces against the same plans used for the proof grid. It requires complete decisions on this corpus. These are finite comparisons. A new example can still need an undetermined verdict.

## 4. Lowering and composition

The modeled transformation starts with resolved storage actions, lexical slots, full callee keys and control edges. The target uses helper groups with explicit registration order, temporary values and address changes. Both models share the primitive heap, byte and provenance rules. The projection retains the attempted operation, including attempted access to a dead object, before deciding whether the access is legal.

| Area | What the proofs establish |
| --- | --- |
| 4a. Allocation | [Buffers](../practical/safety/MsBuffers.lean) separates acquiring a generation from filling the object. A clone copies the requested bytes and full-width pointer fields to fresh storage. A transfer changes the ticket in place. |
| 4b. Views and growth | [Relocation](../practical/safety/MsRelocation.lean) relates remaining-length tests to the range rule. With a live current generation and a fresh heap, acquiring and filling before retirement agrees with replacement even on address reuse. The result distinguishes refusal, existing capacity and movement. |
| 4c. Exits | [Unwind](../practical/safety/MsUnwind.lean) relates a chronological log of cleanups to the stack of pending source actions at every control step. [Helpers](../practical/safety/MsHelpers.lean) commits a batch from a snapshot. Frozen expressions and named result slots are kept distinct through cleanup, including on early exits and labeled loop transfers. |
| 4d. Calls | [Dispatch](../practical/safety/MsDispatch.lean) lowers target expressions to register operations, including push and pop for shadowing. Every target and the restored environment agree in both directions. An unknown value cannot supply a valid target list. A possible nil requires a guard at a checked call. |
| 4e. Scratch and staging | [Bundle](../practical/safety/MsBundle.lean) assembles objects and tickets together. [Staged](../practical/safety/MsStaged.lean) constructs a fresh relocation table and patches the image for a checked single-result publication. The same serialized image can be restored twice without sharing a returned allocation. |
| 4f. Composition | [Target](../practical/safety/MsTarget.lean) transfers every safe report to the projected target operations. [Chain](../practical/safety/MsChain.lean) proves equality of reachable attempts and completed returns, including nested calls and resumptions. [Assurance](../practical/safety/MsAssurance.lean) derives prefix safety, result ownership, borrow preservation and scratch cleanup. [LowerChecks](../practical/safety/MsLowerChecks.lean) gives a concrete recursive example that reaches staged reconstruction at every finite nesting depth. |

### Checking the real compiler

[Native regression tests](../../tests/test_practical_memory_lowering.py) check the important helper groups in the generated Odin, separately from the model. Expected specialization, source offsets, storage operations, loop effects, values and cleanup order come from the test inputs. The tests exercise each of four programs in checked, assertion-disabled and optimized unchecked configurations with explicit output comparisons. Allocation tracking is enabled on this Mac. Negative inputs and altered outputs are never executed.

* Callback and slice views with early returns, promotion into the caller allocator and independent staged copies.
* A named result changed twice by deferred code. Two exit paths must yield the final values 257 and 357.
* An allocating generic callback, append, reserve and another append. Both branches run at compile time and at runtime.
* A saved view into an independent clone, capacity growth, overlapping writes, simultaneous assignment and loop cleanup.

The controls include 128 model exit combinations, 36 altered Odin groups and seven invalid source variants checked through both static commands. The one-byte observation model now rejects zero-width and multi-byte observations, including an empty span at a valid address. An unrecognized operation tag gives a gap.

Helper declaration order depends on the generated names. The regression checks both possible name orderings for two helpers and separately rejects switching the helpers at their call sites. Testing in different temporary directories caught an incorrect source-order assumption in the original test.

### Follow-up on whole-project verdicts

These four additional programs are outside the 29,538-source comparison. All four originally returned `undetermined`. The [composed vet regressions](../../tests/test_vet_composed_calls.py) require a safe verdict on their original sources and exercise the limits of each rule.

| Fixture | How vet checks it | Where the rule stops |
| --- | --- | --- |
| `BORROW` | A checked function can borrow a resolved constant slice with a statically known initializer. | The argument gains no write or cleanup rights. Runtime immutable bindings still need lifetime evidence. |
| `NAMED` | At a `#runtime` call, vet checks the inner function and its arguments. A materialized `#run` sequence can use a single named result after cleanup. | A named variable alone does not establish a fresh result. Each call still needs the matching checked specialization or a known folded value. |
| `GROW` | A capacity change in checked private scratch storage does not need a second warning solely because it occurred inside a call. | Independent aliases, uncertain storage, ordinary procedures and configurations without a checked proof retain their obligations. |
| `SWAP` | Vet snapshots integer slots, copies the selected elements of `core:slice.clone` into fresh storage, then follows the views through writes and deferred reads. | Indexed writes need distinct stable destinations. A shallow clone preserves child identities. Unrecognized allocators and unproved operand orders can still stop verification. |

The alias tests vary both initial views, which binding is read at exit, zero to two swaps, and whether the original buffer may move. This gives 48 cases. The expected owner follows from the parity of the swap count. A deferred read through the old buffer can fail after growth, while the independent copy stays live. Static negative controls are never run as native programs.

### Allocators, shallow copies and checked stops

The [additional regressions](../../tests/test_vet_allocator_copies.py) exercise the production verifier. They extend the test evidence independently of the Lean grid.

* Slice creation and cloning resolve an omitted or explicit `context.allocator` and direct `core:mem/virtual` arena selection. A clone uses the generation selected for its destination. Destroying or resetting an arena ends that generation. The source can belong to another allocator. Individually releasing an arena slice needs a separate contract.
* A clone copies its source view into fresh outer storage. An ordinary `copy` updates the destination range in overlap-safe order. References in copied pointer slots, slice headers and supported record fields keep their backing identities. Inline records get independent field slots. Missing entries replace existing slots with zero values. Each visited slot consumes the existing work budget. Growth can invalidate an earlier dynamic row view.
* For simple integer slots, the reviewed Odin LLVM backend at revision `8169255b9` collects destinations in `lb_build_assign_stmt`, then evaluates right-hand sides in order before stores in `lb_build_assignment`. Vet checks the existing toolchain version probe. Competing traps and invalid reads on an unreviewed backend stay undetermined. The same applies to expressions whose effects or order are unsupported.
* A pending write to expired storage and a bounds trap before the store leave the assignment undetermined. On the reviewed backend, a read after that trap is unreachable and cannot establish an unsafe path. The regression exercises both destination positions and reverses the order of the reads.
* A stale index warning in `main` can be retired when every completed execution reaches a known bounds stop before the read. Vet checks the enclosing syntax, including short-circuit operands. This rule preserves the bounds warning and does not apply across calls, loops, deferred actions, incomplete proof paths or unchecked configurations.

### Remaining assumptions

The proofs concern the specified representation. They share the primitive meaning of writes, releases, labels, call frames, library effects and the initial extraction of reachable storage. They do not establish that Rust always supplies the corresponding layout, project domain, callback environment, ownership certificate or Odin instructions. The generated-code checks exercise particular translations. They do not certify all compiler paths. Native execution also relies on the toolchains, allocator contracts and valid environment. Unchecked tests are regression evidence only. The memory guarantee assumes enabled bounds checks. Project memory safety and absence of leaks remain distinct.

The Phase 3 selected-proof gate rechecks [the reviewed record](../practical/safety.json) from the Lean sources. The following local tests check the record, the independent oracles and emitted code.

```sh
python3 -m unittest tests.test_practical_safety tests.test_practical_memory_lowering tests.test_vet_composed_calls tests.test_vet_allocator_copies tests.test_memory_campaign
```
