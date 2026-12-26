# Step 9.1 · What ownership analysis can preserve

[Proof targets](../phase3/practical-proofs.md) · [Theorem names and dependencies](ownership.json) · [Regression tests](../../tests/test_practical_ownership.py) · [Production obligations](../phase3/conditional-step-b.md#proof-inventory)

A branch can keep one array, free another and pass a slice of the survivor
to a callback. Both allocations might be dead on *some* path. The useful
question is whether each allocation is alive on every path **that selects it**.
Permission to read through that slice still gives no right to delete it.

The pilot proves that reasoning for one selected header, arbitrary lists of
branch exits, known finite iteration counts and chains of projected views.
The [composed proof](proofs/OwnComposition.lean) starts with local simulation of
the body before cleanup. It derives coverage through cleanup and iteration,
then establishes the read using the [existing source rules](../phase3/P3GeneralLifetime.lean).
A separate chain follows a displaced owner through a release and a failing
callback read to the exact final site of a [vet report](../phase3/P3Verdicts.lean).

## What Lean checked

The [inventory](ownership.json) has 72 kernel-checked declarations. Of these,
48 are general lemmas, including definitions' consequences and proof helpers.
The other 24 establish concrete instances, supporting facts and counterexamples.
The audit accepts only Lean's standard `propext`, `Quot.sound` and
`Classical.choice` dependencies. Thirteen declarations use none. No proof uses
an admission or native code evaluation as a proof rule. Executing the finite
grid is a separate test.

The names below are relative to `Practical.Own`. The inventory gives all fully
qualified names. The Rust links identify the implementation being compared.
They are still outside the proofs.

| Claim | Lean entry points and premises | Compiler counterpart and checks |
| --- | --- | --- |
| 1. Every input has a representative in its own continuation | [`grouped`, `all_paths`, `return_key`, `group_read`](proofs/OwnBranches.lean) work for arbitrary separation choices and a join preserving representation. A return key includes its site and ordered outer stack. [`widen_covers`](proofs/OwnJoin.lean) proves that join for one header. | [`join_results`](../../rust/src/fnsafety_flow.rs#L10) and [`join_values`](../../rust/src/fnsafety.rs#L373). `Witness.dropped_third` distinguishes retaining the third arm from dropping it. `Witness.loop_edges` distinguishes two pending stacks. |
| 2. Selected reads and whole-owner operations differ | [`permits_live`, `issued`, `transfer`, `whole_live`, `cannot_replay`](proofs/OwnJoin.lean) need a represented path. A selected owner may be dead, never absent. [`released`, `borrow`, `cleanup_step`, `final_owner`](proofs/OwnEffects.lean) use non-future tickets below the saturation value and a resolved cleanup target. | [`mark_alternatives` and `joined_reads`](../../rust/src/fnsafety.rs#L163), [`set_released`](../../rust/src/fnsafety.rs#L362), [`check_live`](../../rust/src/fnsafety.rs#L1528) and [`release`](../../rust/src/fnsafety.rs#L1602). [`Witness.permissions`, `distinctions`, `invalid_evidence`](proofs/OwnWitness.lean) cover missing, forged, conditional, stale, unknown and saturated evidence. |
| 3. Iteration retains earlier obligations and all final exits | [`after_cleanup`, `unwind_simulates`, `scan_all`, `checked_walk`](proofs/OwnIteration.lean) require local simulation, corresponding registrations and coverage-preserving joins. [`Composition.route_iff`, `callback_after_loop`](proofs/OwnComposition.lean) derive the callback read from those operations with resolved releases. `two_steps` supplies a nonempty instance with two continuing paths. | [Block unwind](../../rust/src/fnsafety_flow.rs#L970) and [known-count loop](../../rust/src/fnsafety_flow.rs#L1385). `Witness.cleanup_order` and `loop_edges` exercise zero trips, prior heads, final exits, stop, continue, labeled breaks, early return and LIFO. [Source cases](../../tests/test_practical_bounds.py#L113) reverse the arms. |
| 4. Concrete heap, authority and reports | [`Source.selected_read`, `whole_end`, `forwarding`, `callback_read`, `revoked_read`, `old_ticket`](proofs/OwnSource.lean) require a physical binding, range and, for ending storage, layout and loan evidence. [`Custody.removed`, `outstanding`, `returned`](proofs/OwnCustody.lean) use the displaced range and caller receipts. [`Source.safe_report`, `failed_report`](proofs/OwnVerdict.lean) require respectively an inhabited invariant covering each attempted operation, or a reachable attempted read after an actual end. | [Call entry](../../rust/src/memory_execution.rs#L2204), [lifetime diagnostics](../../rust/src/lifetime.rs#L1318) and [verdict choice](../../rust/src/memory_decision.rs). [`Examples.safe`, `failure`, `no_fake`, `physical_controls`, `stale_distinct`](proofs/OwnExamples.lean) check wrong status, gaps, missing and misattributed sites, loans, width, reticketing and relocation. `Custody.caller_cases` and `displaced_case` test lost debts. `Composition.alias_failure` and `observed_failure` connect the saved owner, derived alias, real release, failing use and final site. |

## Where the proof stops

* An owner ID stands for one allocation generation. A summary represents
  the selected header, including may-live, may-dead and absent alternatives.
  Read certificates are local to that header. Unknown effects need a separate
  check. The model allows the checker to withhold a certificate. A successful
  cleanup proof also requires a whole owner on the live path. An old ticket
  can be invalid while the same bytes remain physically readable.
* The local simulation premise covers **every** concrete body edge and its
  registrations. A summary may include extra edges. The scan treats stopped
  paths as terminal and makes no claim about diverging bodies. Its list of
  heads records proof obligations. It does not assert that the compiler
  stores that history. The concrete cleanup instance models unconditional
  releases of resolved generations. Deferred expressions with effects of
  their own need their own simulation. Unknown trip counts, fixed-point
  convergence and precision of the separation heuristic remain open.
* Structural removal with no heap action leaves the whole displaced owner
  outstanding. The report theorem additionally requires a justified end and
  an actual subsequent access. Losing track of a loan, a leak, or a stale
  ticket alone cannot establish that access. Callback projections may be
  nested arbitrarily. Resolving all possible callback targets is separate.
* The bridge uses `Vetting.Sound` for the memory verdict, trace and exit
  status. It does not certify unrelated report fields or prove that a
  particular JSON packet came from the modeled source graph. In the live
  comparison, vet proves the direct view read safe before release, and gives
  an unsafe trace and status 3 after release. For the same stale argument
  passed into a checked helper, the lifetime diagnostic identifies the call,
  but the [entry check](../../rust/src/memory_execution.rs#L2204) can stop
  before executing the helper. The project verdict is then undetermined.
  The regression rejects false safety and accepts a future evidenced failure.
  An array of slice headers can also exceed the executable vet model.

| Parent obligation | Contribution here | Work still required |
| --- | --- | --- |
| `coverage.agreement` | All modeled alternatives and loop heads survive abstraction. | Derive the actual path relation for resolved programs, heap cells, all value fields and effects, including host work. |
| `commands.valid` | A selected read and the surviving whole owner have separate proofs. | Show the actual frontend, generated Odin and runtime implement those steps and admit every valid program. |
| `commands.invalid` | Lost owners, bad transfers and invalid uses have distinct counterexamples and tested locations. | Connect mandatory diagnostics, spans and refusal behavior for arbitrary compiler inputs. |
| `commands.vet` | Sufficient conditions for sound safe and unsafe verdicts under the existing semantics. | Derive the invariant or witness, exact source graph and report transport from the shipped implementation for all supported programs. |

All four parent obligations stay open. There is no change to the search
limits, the external assumptions or the strict production gate.

## Independent comparisons on macOS ARM64

* The [Lean observations](proofs/OwnGrid.lean) matched the [concrete-path
  calculation](ownership_grid.py) on all 2,789 rows. These comprise 1,089
  pairs from 33 two-owner states, 512 ordered triples, 64 read combinations,
  100 return combinations and 1,024 joins with an intervening release.
  The last set shares its finite domain with the [native regression](../../rust/src/fnsafety.rs#L1774).
  The checker and the Python oracle use different algorithms.
* The 64 and 100 rows project onto all [1,224 generated programs](bounds.md)
  after varying callback form, cleanup and return style. The projection
  compares acceptance. The separate compiler replay checks output and
  diagnostic locations. All 380 cold/warm batch pairs passed across five
  profiles. That is 288 distinct accepted and 936 distinct rejected programs,
  repeated for 2,880 and 9,360 observations respectively.
* The [isolated variant campaign](mutations.md) caught both `drop-loop-path`
  and `widen-too-soon` on cold and warm runs. All eight behavioral changes
  were detected after the existing repetition retest. The comment control
  remained equivalent. No inconclusive variants were counted as successes.
* The new [compiler controls](../../tests/test_practical_ownership.py) compare
  both outputs after replacement, read versus release through a borrowed
  view, lost cleanup, opposite defers on break and continue, and original
  file, line and column on refusals. Invalid programs are compile-only.

## Reproduction

Run from the repository root with the reviewed Lean toolchain, a current
local release compiler and Odin. The first command builds the required
Phase 3 modules in a disposable directory and checks the theorem inventory.
The ordinary test module can run the smaller executable comparison without
that dependency build. Use a fresh report directory for each native replay.

```sh
python3 -m verification.practical.ownership
THOR_TEST_PREBUILT=1 python3 -m unittest tests.test_practical_ownership tests.test_practical_bounds tests.test_fn_safety_branches
CARGO_INCREMENTAL=0 cargo test --locked --offline --manifest-path rust/Cargo.toml --lib nested_joins_and_intervening_releases_match_concrete_paths
D=$(mktemp -d)
python3 -m verification.practical.bounded run "$D/bounded.json" --jobs 4
python3 -m verification.practical.bounded verify "$D/bounded.json" --raw "$D/bounded.jsonl"
python3 -m verification.practical.mutations run "$D/mutations.json"
python3 -m verification.practical.mutations verify "$D/mutations.json"
```

The optional `--write` on the proof command updates the reviewed inventory
after intentional changes. Reading a saved report alone does not rerun Lean.
