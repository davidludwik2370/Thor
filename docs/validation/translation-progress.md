# Translation verification progress

Start with the [memory safety roadmap](../../verification/phase3/memory-roadmap.md).
The [nine-step roadmap](../../verification/phase3/practical-roadmap.md) records the wider verification work.
See the [earlier roadmap](translation-core.md), the [model review](translation-model.md) for assumptions and the [rule inventory](../semantics.json)
for executable evidence. This file is a restart checkpoint. Keep existing work
in the checkout, including untracked proof modules and tests. The current
validation scope is this Mac and its local Ubuntu ARM64 VM. Leave the Windows PC offline.

## Current checkpoint

<!-- vet-copies -->
### Six stages for allocator, shallow copy and ordering support

2026-12-29 19:12 UTC · **100%** · ETA complete, 0 remaining.

Completed [allocator selection, shallow copies and checked stops](../../verification/phase3/memory-four.md#allocators-shallow-copies-and-checked-stops) on macOS arm64. Explicit current allocation and direct live arenas share generation tracking. Copies preserve child storage identities while separating outer slots. Ordered indexed assignments on the reviewed backend stop at a checked trap. A pending write to expired storage combined with an earlier trap remains undetermined. Unrecognized allocators and unsupported orders retain their obligations. The 32-path, 16,384-step, 4,096 structural-step and depth-80 limits are unchanged.

Release 976afe9207cf passed all 557 distinct targeted Python tests and 10 Rust tests. Two native tests timed out during concurrent work and passed sequentially in 3.134 seconds combined with the original timeouts and configurations. Both new native fixtures passed checked, assertion-disabled and unchecked profiles. All 41,840 static results across 32,034 generated programs matched the previous records byte for byte. The shared model comparison, 4,488 positive native or staged observations and 100 cache replays passed. The 79 reviewed compiler requests, ten histories and twelve tracked-allocation checks reproduced, and the translation and memory gates passed. These are bounded checks and leave the scope of the Lean proofs unchanged.

Alternated 7b5d0e476510 and 976afe9207cf with separate caches on the 30 bundled and 22 local projects. All 624 reports matched with 52 safe verdicts in every pass, zero leak findings and zero cleanup budget stops. Cold totals were 76.80 s before and 76.08 s after. Five warm passes gave medians of 23.44 s and 23.40 s. Both differences are below 1%. Installed the tested binary under the existing ~/Thor launcher. The ordinary shell command returned the expected verdicts in eleven project directories, with traces and exit 3 for all four unsafe controls. The final/ subdirectory contains the release results. Earlier candidate logs are development checkpoints.

Sequence: explicit current allocator, shared allocator resolution, arena-backed clones, shallow clones of slices, other supported reference collections, ordered stops and lifetime diagnostics. Keep the existing search limits. Use only this Mac. Local evidence in `dist/validation/vet-copies/`.
<!-- /vet-copies -->

<!-- vet-six -->
### Six stages for composed memory checks in vet

2026-12-29 11:32 UTC · **100%** of this follow-up · ETA complete, 0 remaining.

All six stages complete on macOS arm64. Release 7b5d0e476510 verifies [all four additional fixtures](../../verification/phase3/memory-four.md#follow-up-on-whole-project-verdicts) that were undetermined on 0577f1e5b653. The 48 combinations of deferred reads, aliases, swaps and growth matched. All 488 targeted tests passed, including the groups rerun after reviewing the six changed compiler inputs. Compiler outcomes reproduced for 79 requests, ten histories and twelve tracked-allocation checks. The translation and memory review gates passed with unchanged proof statements. No search limits changed.

The 41,840 generated command results reproduced byte for byte. The 100 cache replays and 4,488 native or staged observations matched across applicable profiles. The shared model comparisons passed. No false safe verdict or incorrect fn acceptance was observed in this corpus. This is bounded evidence. Custom allocators, nested clone contents and competing trap orders can still be undetermined.

All 30 bundled examples and 22 local projects remained safe. All 624 reports matched with zero leak findings and zero cleanup budget stops. Alternating the two releases with separate, initially empty caches took 75.19 s before and 74.71 s after for the cold pass. The median of five warm passes was 22.79 s before and 22.73 s after. Both differences are below 1%. Installed the tested release at the existing shell command’s binary path. Running `thor vet` in fresh project directories gave four safe verdicts and an unsafe trace with exit 3 for the stale view. Local source edits and PATH are preserved.

The plan covers, in order, static slice borrows, checked results through directives, relocation evidence, indexed stores, clone and alias lifetimes through defer, then generated tests and the paired 52-project benchmark.

Mac-only evidence in `dist/validation/vet-six/`. Preserve all search limits and existing edits. No Windows access.
<!-- /vet-six -->

<!-- memory-four -->
### [Four steps for memory safety](../../verification/phase3/memory-four.md)

2026-12-29 10:53 UTC · **100%** of this follow-up · ETA complete, 0 remaining.

Completed the four steps at the resolved-model boundary. A clean rebuild of all 40 new Lean modules reproduced the reviewed 134 declarations, 29 guard groups and 10,698 grid rows. The two independent models agreed on 20,236 path observations. Production comparisons matched for 41,840 command results and 4,488 native or staged observations including the baseline. No false safe verdict or incorrect fn acceptance was observed.

Corrected the new byte-read oracle’s handling of invalid widths and the staged-output test’s assumption about declaration order. Thirty transpiles across ten temporary directories passed after the repair. The 123 targeted regression tests passed in 162.443 s. All 36 deliberately altered Odin outputs were rejected and both static commands diagnosed the seven invalid sources at the expected locations. Four extra fixtures passed 12 native runs but their whole-project vet verdicts remain undetermined. The roadmap records each reason.

The regular thor command uses the tested compiler and reported safe for examples/pure_calls. No production or search-limit changes. Proving the Rust implementation always extracts these models and emits corresponding Odin remains outside this follow-up.

Mac-only evidence in `dist/validation/memory-four/`. Preserve all search limits and existing edits. No Windows access.
<!-- /memory-four -->

<!-- vet-seven -->
### Seven extensions to vet’s storage analysis

2026-12-29 04:57 UTC · **100%** · ETA 0 active minutes.

All seven stages completed in order on macOS arm64. The 18,188 generated procedure cases now have 10,806 safe and 7,382 unsafe verdicts. All 6,209 previously undecided cases were resolved (3,801 safe, 2,408 unsafe). Every earlier definite verdict was preserved and unsafe traces ended at the modeled first fault. See [results by family and limits](../../verification/practical/memory-differential.md).

Passed 443 regression tests, 34,744 static checks on 26,466 generated sources, 2,048 checks with a second seed, 100 cache replays and 4,356 native and compile-time checks. All 3,000 earlier static records matched byte for byte. This is bounded evidence. Ordinary `thor` now runs the tested release (SHA-256 prefix `0577f1e5`), verified in project directories.

All 30 bundled examples and 22 local projects stayed safe in 624 interleaved baseline and candidate runs, with identical memory reports and no reported leaks or cleanup budget stops. Total vet time for the 52 projects went from 75.23 s to 75.49 s with fresh caches (+0.34%) and from 22.66 s to 22.63 s warm (median of five passes, −0.13%).

Local Mac results go in `dist/validation/vet-seven/`. Keep the 32 executions, 16,384 steps, 4,096 structural steps and depth 80 limits. No Windows runs.
<!-- /vet-seven -->

<!-- vet-four-rounds -->
### Four rounds of differential memory checks

2026-12-29 03:04 UTC · **100%** · ETA 0 active minutes.

Completed all four rounds on macOS arm64. The [11-family breakdown and commands](../../verification/practical/memory-differential.md) match the saved records. The 26,466 new sources produced 34,744 static checks with zero false safe or false unsafe verdicts. Both commands agreed on all 3,365 valid and 4,913 invalid functions. Of 18,188 procedure inputs, 7,005 were safe, 4,974 unsafe and 6,209 undetermined. The model predicts faults in 2,408 unresolved inputs. This is finite evidence only.

The prior binary refused 96 valid growth cases, 84 small loops and three mixed cases with conditional replacement. All 183 now pass. All 366 affected input paths matched the model in three native profiles, with six additional staged checks. All 1,860 sampled checks, 100 cache replays, 3,000 original static records and 2,496 original native and staged observations passed. The original static records match byte for byte.

Passed 674 distinct focused tests, including 20 new campaign tests, and the existing evidence checks and separate 79-request comparison with 10 histories and 12 tracked executions. Updated the ordinary Mac command and checked seven project cases through vet and five through build. Installed and tested binaries match. PATH and the five existing edits in ~/Thor are unchanged. See review-results.log, previous-valid.log, added.log, native_all.log, baseline.log, fn-final.log, vet-final.log, campaign-final.log, pins.log, gates.log, live.json and cli-after.log in the directory below.

Local Mac results go in `dist/validation/memory-rounds/`. The existing 2,496-source comparison and analysis limits remain fixed. No Windows runs.
<!-- /vet-four-rounds -->

<!-- vet-scope-swaps -->
### Vet shadowing and simultaneous assignment

2026-12-29 02:14 UTC · **100%** · ETA 0 active minutes.

Vet now resolves the 112 remaining shadowing cases, 72 view assignments and 72 callback table assignments. The same 1,992 procedures yielded 1,116 safe and 876 unsafe answers. Every unsafe trace ended at the expected first fault. All 504 checked functions agreed through both commands. The [independent model and comparison](../../verification/practical/memory-differential.md) had zero disagreements across 3,000 static checks, with no previous definite record changed. The model, generated inputs and search limits stayed fixed. This is complete for these finite inputs only.

All 2,496 native and staged path checks, 420 additional standalone runs with allocation tracking, 514 focused regression tests and the separate 79-request compiler comparison passed. The three-worker static pass took 68.24 s versus 66.62 s previously, one run each. The ordinary Mac shell resolved `~/Thor/thor` and verified three safe and four unsafe project entries that were previously undetermined. The installed binary matches the tested build. Local evidence is under `dist/validation/vet-scope-swaps/` in `before.log`, `final.log`, the JSONL records, test logs and `cli-after.log`. No Windows runs.
<!-- /vet-scope-swaps -->

<!-- vet-deferred-reads -->
### Deferred reads in vet

2026-12-29 01:33 UTC · **100%** · ETA 0 active minutes.

Completed on local macOS arm64. [Comparison and limits](../../verification/practical/memory-differential.md) · [Scope-exit regressions](../../tests/test_project_deferred_reads.py). No search limit changed.

* Vet evaluates deferred reads against the current binding in reverse order as scopes exit. It tracks saved views, array header copies, checked readers and callback forwarding. Returns save their outgoing headers before cleanup. When an actual read cannot be proved, the call-entry explanation points to the stale input, including reordered named arguments.
* Two runs agreed on all 3,000 static checks over 2,496 sources. All 288 dedicated deferred procedure checks were decided (192 safe and 96 unsafe). Across 1,992 procedures the totals were 976 safe, 760 unsafe and 256 undetermined. There were 608 new safe and 412 new unsafe verdicts with zero disagreements or lost decisions. Shadowing and swaps account for the 256 remaining unknowns, including 116 with modeled faults. All 240 valid functions passed and 264 invalid functions were refused by both commands.
* Both runs matched 2,496 valid input and mode combinations, including 192 deferred entries in each native profile and 480 function inputs each in checked, assertion-disabled, unchecked optimized and #run modes. Final run took 89.57 s for static checks and 358.54 s overall.
* Passed 478 focused tests, the translation and proof inventory gates, 79 compiler requests including the two newly safe order controls, 10 cache histories and 12 tracked runs. No new formal proof claim. The ordinary ~/Thor/thor command was updated and verified in project directories on six checks without changing PATH or source edits.
* Local evidence in dist/validation/deferred-reads/entry/ includes final.jsonl, final.log, live.json, checks.log, cli-after.log and the test group logs. Initial comparison and pre-install results are in the parent directory.
<!-- /vet-deferred-reads -->

<!-- ownership-differential -->
### [Generated fn and vet comparisons](../../verification/practical/memory-differential.md)

2026-12-29 00:27 UTC · **100% complete** · ETA 0. Local macOS arm64 only.

* The previous compiler rejected 144 valid functions (96 saved views and 48 conditional cleanups). Preserve a repeated stable Boolean parameter across the existing two alternatives. No increase to search limits.
* Two final runs agreed on all 3,000 static checks over 2,496 distinct sources. Both transpile and vet refused all 264 invalid functions at the read. All 240 valid functions compiled and received safe verdicts. The 480 concrete inputs matched expected values in each of four configurations including #run.
* Of 1,992 procedure projects, 368 were safe and 348 unsafe with traces to the modeled site. No wrong definite verdict observed. 1,276 remained undetermined, including 528 with a modeled fault. All 288 deferred-read procedure projects remain undecided.
* Passed 446 distinct focused regressions including TLS, model controls, proof inventories, project verdicts and assertion hygiene. Replayed 79 compiler requests, 10 cache histories and 12 tracked runs. Refreshed source review identities with unchanged mathematical statements and dependency lists. Translation floor and recorded checks passed. This campaign adds bounded evidence, with no new claim of a production proof.
* Updated the regular ~/Thor executable only. Verified build, rejection and vet from a disposable project. Evidence is in `dist/validation/ownership-differential/` including `final.jsonl`, `values.log`, `live.json` and `after-cli.log`. The final static comparison took 70.34 s with three jobs.
<!-- /ownership-differential -->

<!-- correspondence-proof -->
### [Stage 7 · Compiler correspondence](../../verification/phase3/memory-roadmap.md)

2026-12-29 00:01 UTC · **100%** · complete for the local comparison · ETA 0 active minutes.

[Findings and limits](../../verification/phase3/compiler-comparison.md) · [Reviewed evidence](../../verification/practical/correspondence.json) · [Roadmap result](../../verification/phase3/memory-roadmap.md#stage-7-result)

All five comparison items passed. The pinned pass (118.16 s) and clean
replay (112.66 s) covered 79 requests and 147 executions each, including
ten cache states and twelve tracked runs. Vet gave 38 safe, one deliberate
unsafe trace, 19 undetermined and five expected compiler refusals. No
change on the earlier 42. All 63 explanations matched their original
operations. The ordinary shell compiler matched on five vet and three
run checks. No compiler discrepancy was established. Two branch selections
retain four lifetime advisories each. Both nested results have a possible
leak advisory. The intentional omission left three tracked allocations,
and the positive tracked controls ended cleanly.

The final 79 focused tests, 15 Lean boundary examples, selected 230
declarations, stages 2–6 proof chain (985.22 s), 94-rule gate and saved
measurement checks passed. Logs are under `dist/validation/memory-comparison/`.
Temporary projects and proof builds were removed. No full release suite,
compiler or search-limit changes, or Windows access. This completes the
local campaign. The general inventory remains at 437 of 626 proved.
External interpretation, one observer and 28 production proofs remain open.
<!-- /correspondence-proof -->

<!-- verdict-proof -->
### [Stage 6 · Vet verdict soundness](../../verification/phase3/memory-roadmap.md)

2026-12-28 23:10 UTC · **100%** · complete for the documented verdict model · ETA 0 active minutes.

[Results and limits](../../verification/phase3/verdict-proof.md) · [Evidence](../../verification/practical/verdicts.json) · [Next checkpoint](../../verification/phase3/memory-roadmap.md#stage-6-result-and-forecast)

All five Stage 6 items across four rules have a general result and a
separate control. In the model, safe requires complete coverage of all
admitted starts and finite prefixes. Unsafe requires a feasible trace.
A sample can expose a fault but cannot establish safety by itself.
The review added active import identity, checked caller continuations,
edit replay against original bytes and handling of malformed policies.

The local chain through Stage 5 passed. The final fresh Stage 6 replay
with those rebuilt imports matched in 43.57 seconds. It covered 27
modules, 127 general theorems, 14 control or fixture theorems, 54 guard
groups and 5,592 independent comparisons. All 57 focused tests and
15 earlier Lean boundary examples passed. The 94-rule gate matched
and the saved measurement checks passed. Logs are in
`dist/validation/verdict-proofs/`. Removed the temporary build tree.
No native release run, compiler or vet changes, raised search limits
or Windows access.

Stage 7 is the independent comparison with the shipped compiler.
Estimate 6–14 active hours, to be revisited after the first mixed
callback and ownership comparison. The general inventory remains at
437 of 626 proved. External interpretation, one production observer
and 28 production proofs remain open.
<!-- /verdict-proof -->

<!-- fn-proof -->
### [Stage 5 · Checked function safety](../../verification/phase3/memory-roadmap.md)

2026-12-28 22:31 UTC · **100%** · complete for the documented function model · ETA 0 active minutes.

[Results and limits](../../verification/phase3/function-proof.md) · [Evidence](../../verification/practical/functions.json) · [Revised forecast](../../verification/phase3/memory-roadmap.md#stage-5-result-and-forecast)

All 11 Stage 5 items across nine rules have a theorem and a separate
control. Acceptance and valid entry imply safety for every attempted
operation on every finite prefix. A trap has no normal return duties.
The callback example releases the delivered owner and then the earlier
caller allocation. The model distinguishes empty returns from fallthrough
and checks all normal worker outputs, including mixed branch choices.

The local proof chain and the fresh Stage 5 replay passed. The latter
took 39.7 seconds with rebuilt imports. All 26 modules, 105 general
theorems, 13 control theorems, 27 guard groups and 3,840 independent
comparisons matched. All 50 focused tests, the 15 earlier Lean boundary
examples, the 94-rule coverage floor and the saved measurements passed.
Logs remain in `dist/validation/function-proofs/`. Removed the temporary
build directory. No native release run, compiler or vet change, search
limit increase or Windows access.

Next is Stage 6, relating each modeled safe verdict to all relevant
executions under the selected configuration. Estimate 16–40 active hours
for Stage 6 and 6–14 for Stage 7, with high uncertainty. The broader
inventory remains 437 of 626 with 28 production proofs open.
<!-- /fn-proof -->

<!-- call-proof -->
### [Stage 4 · Calls, callbacks and recursion](../../verification/phase3/memory-roadmap.md)

2026-12-28 21:50 UTC · **100%** · complete for the documented call domain · ETA 0 active minutes.

[Results and limits](../../verification/phase3/call-proof.md) · [Evidence](../../verification/practical/calls.json) · [Revised forecast](../../verification/phase3/memory-roadmap.md#stage-4-result-and-forecast)

All 34 Stage 4 items across 27 rules have a theorem and a control. The
copied generic callback reaches both specializations. Actual entry,
prior caller obligations, callee accesses and resumed ownership are
checked for the represented calls. Recursive induction covers every
finite prefix under locally checked transitions. Traps differ from
normal returns. The model now rejects missing result values, mismatched
call histories, empty recursive certificates for a requested entry
and unregistered or duplicate worker results.

Rebuilt the prerequisites locally and replayed the release call check
in 33.3 seconds with fresh imports. All 24 modules, 86 general theorems,
15 control theorems, 24 guard groups and 2,256 independent comparisons
matched. All 39 focused tests, 15 earlier Lean boundary examples, the
94-rule translation floor and recorded measurement checks passed.
The temporary build directory was removed. No full native release run,
compiler or vet change, search-limit increase or Windows access.

Next is Stage 5, starting with proof of coverage from whole-function
acceptance and valid entry. Allow 8–24 active hours with high uncertainty.
The wider inventory remains 437 of 626 with 28 production proofs open.
<!-- /call-proof -->

<!-- cleanup-proof -->
### [Stage 3 · Ownership, cleanup and exits](../../verification/phase3/memory-roadmap.md)

2026-12-28 21:07 UTC · **100%** · complete for the documented cleanup domain · ETA 0 active minutes.

[Results and limits](../../verification/phase3/cleanup-proof.md) · [Evidence](../../verification/practical/cleanup.json) · [Revised forecast](../../verification/phase3/memory-roadmap.md#stage-3-result-and-forecast)

All 39 handoffs across 30 rules have checked results and controls. For
each normal return from a covered activation, every named generation
is followed through relocation to one physical release or a whole
surviving result. Both shared-return histories are proved reachable.
Checks protect the caller throughout execution and distinguish traps,
unbounded iteration and exhausted search. The model now rejects a
deferred redirect of a frozen result, substituted destination records
and repeated receipts.

The release tier rebuilds 29 modules and checks the printed statements
and dependencies. The local replay matched 105 general results, nine
concrete proofs, 25 executable controls and 1,984 independent outcomes.
Stage 2 replay took 44.8 seconds and the final Stage 3 replay took 43.8
seconds with earlier imports present. All 33 focused tests, 15 Stage 1
Lean boundary examples, the translation floor and the recorded coverage
check passed. No full native release run. Removed the temporary build
directory after the comparison. Logs remain in
`dist/validation/cleanup-proofs/`.

**Remaining forecast** · 49–119 active hours for stages 4–7. Start with a
copied callback at a generic site, two substitutions and separate
caller continuations. This is a model result. The wider inventory
remains 437 of 626 with 28 production proofs open. Compiler, vet and
search limits are unchanged. This stage ran locally on the Mac only.
<!-- /cleanup-proof -->

<!-- storage-proof -->
### [Stage 2 · Storage, aliases and views](../../verification/phase3/memory-roadmap.md)

2026-12-28 20:12 UTC · **100%** · complete for the documented storage domain · ETA 0 active minutes.

[Proofs and limits](../../verification/phase3/storage-proof.md) · [Stage 3 checkpoint and forecast](../../verification/phase3/memory-roadmap.md#stage-2-result-and-forecast)

Covered all 35 Stage 2 handoffs across 27 rules. A saved view now
has the same lifetime test through allocation, projection, stores,
transfer, growth and branch joins. The model distinguishes an update
to a table field from an update to another field of the same allocation.
The whole-owner proof derives binding and layout from an initially
releasable title. A successful read alone cannot grant release.

The Mac release check for storage replayed 166 Lean declarations,
including 31 regression theorems, plus ten executable guards. All
2,952 observations agreed with the independent reference. Lean rejected
five deliberately wrong claims. The 27 focused tests, 15 Stage 1
boundary checks, translation inventory and recorded coverage check
passed. Logs are in `dist/validation/storage-proofs/`. No native release
suite rerun, Windows access, compiler changes or search-limit changes.

The proof requires valid entries and the supplied histories. The wider
437/626 count and 28 open production proofs are unchanged. Next derive
both exit histories, opposite survivors and a conditional defer at one
shared return. Stage 3 estimate **5–12 active hours**. Stages 3–7
combined **61–145 active hours**, with most uncertainty in stages 5–6.
<!-- /storage-proof -->

<!-- memory-proof-audit -->
### [Memory safety proof roadmap](../../verification/phase3/memory-roadmap.md)

2026-12-28 19:15 UTC · Stage 1 of 7 · **Audit 100% complete** · **0 hours remaining in Stage 1**.

[Findings and evidence](../../verification/phase3/memory-audit.md) · [All 94 rules](../../verification/phase3/memory-inventory.md) · [Revised estimates](../../verification/phase3/memory-roadmap.md#post-audit-forecast)

Classified all 189 open obligations. The first missing steps are 18 extensions
of existing proofs, 101 connections or premises, and ten likely definition
gaps grouped into five relations. The other 60 belong to separate work.
The existing 437 of 626 scoped results stand. The shared observer, 28
production proofs and independent external binding remain open.

Local validation passed on this Mac. The Lean audit inspected 4,283 named
theorems and 604 structure constructors. All four Rust tables and the Odin
guards matched. The practical run checked 230 declarations. All 405 compiler
comparisons agreed, and 15 Lean examples and 19 focused tests passed.
Coverage and saved measurement checks passed. No compiler or runtime changes.
No Windows run.

**Stages 2–7 ETA** · 70–165 active hours, previously 89–210. The greatest
uncertainty is deriving safety for every checked function and every way vet
can report safe. The estimate excludes full production correspondence.

**Next checkpoint** · Stage 2, 5–12 active hours. Reassess after the first
1–2 hours on a view of an array of independently owned rows. Derive the
branch-aware read facts for reuse, relocation and refused growth from the
same heap. Distinguish the old backing from a row that remains live.
<!-- /memory-proof-audit -->

## Previous checkpoints

<!-- core-campaign -->
### [Five-stage verification and repair campaign](../../verification/phase3/core-assessment.md)

2026-12-28 09:15 UTC · Stage 5 of 5 · **100%** of the campaign · Complete locally. **ETA 0**. This percentage measures the five-stage campaign only.
Milestones measure the work plan, separately from universal proof coverage. Local Mac only.

Stages 1–4 complete in local development checks. [Register](../../verification/practical/disagreements.md) freezes 42 original cases. Lean checked grouped query placement, owner epoch change, view identity and named pair return through unwind under the modeled premises. Six query cases and the 16 original contract refusals now match. Checked caller traces against 48 combinations of aliases, bounds and cleanup including stale, live and leaking controls.

Corrected named column order, import precedence, spread witnesses, option interpretation, invalid layouts, nested defer exits and diagnostic coordinates. Five focused pilot groups and six command-boundary groups passed, including standalone Odin, cache edits, multiple profiles and repeated vet fixes. No change to analysis limits. The release compiler matched all 42 build expectations (41 valid, one required error). Vet reported 35 safe, six undetermined and the one required error. All 36 focused tests passed.

Reproduced the prior 374-module conditional fingerprint and reviewed the revised 381 compiler inputs. Preserved the original measurement hashes separately from new runs. Kept the 332 old case contracts and added native/zip. The independent inventory, proof manifest and review checks passed (118 tests). New branch and lifetime controls passed after distinguishing a definite entry violation from an executed read. Updated and checked the ordinary ~/Thor command, preserving existing edits and PATH.

One live editor run retained an unexpected interval diagnostic after an edit. Twelve CLI sequences and twelve direct TLS edit cycles passed, as did the next live run. The native pass then caught stale checks for the fixed-capacity result validator and runtime sources. Require the exact new arm in its unique position, retain the existing target-specific checks on the remaining bytes, and track the reviewed eval, pure and typeinfo implementations. The five focused tests passed with missing, duplicate, moved and malformed controls. Restarted the guarded release in dist/validation/core-campaign/release6 after reviewing the new inputs. Pending the complete run including the ten Lean variations and project replays.
The next run cleared the helper checks but found stale Lean tokens for the nonconstant visit binding used in inferred comprehension types. Checked actual range and slice output and shared their witness definition. Added six independent deletions of the wrapper, retaining the outer query. Restarted with fresh imports in dist/validation/core-campaign/release7. The additional 90 ordinary-command view checks agreed, including 20 stale reads and ten stale arguments with out-of-range indices.

Both comprehension replays and all six altered visits checked. The broader run exposed additional issues in deferred comprehensions, address-taking in reference visits, generic diagnostic notes and an obsolete layout diagnostic expectation. Two other models still spell the comprehension witness as a constant. Collect the remaining failures in release7 before applying the candidate repairs and rechecking the production fingerprint. The original 374-module fingerprint reproduced.

Repaired the extra resolver build, deferred comprehension scope, reference visit addressability and generic call notes. Checked the revised diagnostic at the recursive type use. Kept direct and wrapped call traces for proved reads and unresolved entry diagnostics for header-only calls. Bounded the size of individual Lean byte declarations without changing limits. Exact byte round trips and both owner replays passed. Updated the remaining service and pass witnesses.

Eight targeted debug and nine release tests passed. Reproduced the original statement inputs before checking the two revised Rust files. The new 42-case report matches the preceding outcomes exactly. The user's ordinary shell compiler now matches the tested binary (9299e068) and passed the command checks. Fresh guarded run in dist/validation/core-campaign/release8.

Release8 caught an Odin src/array.cpp assertion in test_shadowed_result_slot. Three isolated repeats passed with unchanged flags. Retain that failure and use explicit full-module replay for the reviewed sample. The Finder and both fish integration checks passed separately using a temporary local Homebrew fish with its required library paths resolved. No persistent shell changes.

Initial native result 7,584 passed, 20 skipped and three failures. In addition to the Odin stop, two audit checks required review. Compared all kernel premise records with the prior release. Only the counts in ThorGrammarCoverage.spellings changed (333 cases, 743 members, 618 links). The decision inventory changed in exactly the two repaired Rust files (109,183 sites). The compiler, proof sources, assumptions, selection and test limits are unchanged since release8. Retained first results. Started the guarded three-module repeat (65 tests), Lean and release checks in dist/validation/core-campaign/replay8. The coverage capture takes the first result and its explicit rerun separately.

All 65 repeated tests passed. The independent pilots continue in replay8. The first Lean run stopped at a build input count. Verified the additional product module in the source list, then required the exact new path in the watch list and rejection of a missing library module. Fresh guarded proof and campaign logs in dist/validation/core-campaign/proof8.

The system compressed-memory growth limit stopped both concurrent runs at 05:25 UTC. Swap remained zero. Continuing in dist/validation/core-campaign/finish9 with fresh imports, three proof workers and three pilot workers under one monitor. The same limits, roster, floor and compiler apply. Reuse the 65 successful repeat outcomes after reconciling with the initial native report.

Fresh imports matched the original key. RustRevisionScript passed the revised check. Complete the remaining rule checks, 1,072 pilots, generated campaign and project replay before closing the register.

The ordinary command repeated all 90 view checks on the release8 binary. All agreed, including 20 unsafe traces and 20 separate leak findings. Lean rejected all four altered publishPair applications in preflight. Zero swap after the largest single reduction so far. No pilot failures among the first 300 methods.

The pilot run found a contract diagnostic pointing to a checked index rather than its drained collection and an obsolete switch span expectation. The former needs a compiler fix and fresh revision checks. The latter now checks the exact immutable write and its declaration separately for all four commands and passed in isolation. Preserved the pre-repair evidence and reproduced the 374-module statement fingerprint. Lean preflight rejected all seven query and publication variations so far.

Finish9 passed the combined Lean audit including three applications, ten altered statements and the missing module control. 1,069 of 1,072 pilots passed. Two failures concerned the same drained-row diagnostic on reads or cleanup. The third was the obsolete switch expectation. The repair preserves the index check and marks the base only after that check passes. Test aliases, nested and computed indexing, an unresolved index, initialization and parameter diagnostics. Reviewed the four added decision sites (the diagnostic match and its three arms) only in memory_ownership.rs. The 374-module review reproduced before the change, then updated only the revision-dependent statements. Rebuild and repeat under the same memory limits.

All three failed pilots, including the new controls, and the six assertion hygiene tests passed on 3a4f91f2. The 42 comparisons matched the previous post-repair answers exactly. Updated and checked the ordinary command on live, stale, unknown and rejected programs. The Finder and fish checks passed separately. Started dist/validation/core-campaign/release10 with seven lanes, fresh imports and persistent Lean disabled. No prior results will be substituted into that run.

Release10 passed all setup gates, live editors and debugger, 189 Rust compiler and 16 installer tests, runtime suites and 1,180 TLS tests in each of three profiles. The previously interrupted Odin result-slot test passed. Native tests continue with zero swap.

Release10 native first pass had 7,587 passes, 19 skips and one failed direct Odin build in test_multiple_runtime_names_retain_optional_status. The Mac recorded an Odin backend crash during type generation. Three unchanged isolated repeats passed. The full module is being repeated separately in dist/validation/core-campaign/complete10, under the same compiler and coverage inventory. It is outside the measured native selection. The one skipped fish login case passed separately on the new binary. The other 18 skips require Windows or Linux.

Complete10 repeated all 15 methods with no failures. Across release10 and that module repeat, 7,588 native methods passed and 19 skipped, including the separately successful fish case. The monitor stopped concurrent proof and pilot work on system compressed memory growth during a large Lean reduction. Peak test footprint 7,334 MiB and zero swap. Split11 runs the Lean audit on its own first under the same guard. The remaining pilots then run alongside the generated campaign. Keep all earlier logs.

Split11 completed all three of the largest Lean reductions with the original memory bounds, peak test footprint 8,123 MiB and zero swap. Remaining work includes statement inspection, fresh verification pilots, generated cases and the measured project replay.

Fresh Lean audit passed with 374 statement modules, three checked applications and ten rejected controls. Generated runs passed 7,680 positive checks and rejected 600 invalid cases as expected. Differential comparison recorded zero mismatches, including 24 unsafe observations, 48 safe, 216 undetermined and 192 unsupported. These are observations across settings, not distinct projects. Pending remaining pilots, generated comparisons, mutations and project replay.

Split11 passed all generated comparisons and the deliberate compiler variations, including the repetition retest. Native Odin exited on a signal in the standalone byref-guard run, leaving 1,071 pilot passes and one failure. The Mac report points into Odin type generation as in the previous direct build. All three unmodified isolated repeats passed. Reports12 repeats the whole 28-method batch and runs the independent coverage and project checks. The original two failed direct Odin invocations on 3a4f91f2 remain in their first reports.

**Final result.** [Assessment and limits](../../verification/practical/disagreements.md#what-the-five-stages-established) · [Coverage](../../verification/practical/baseline.md). Reports12 completed under the guard, including all 28 repeated pilots. The final Mac compiler passed 7,588 native methods after the 15-method repeat, plus the separately verified fish case. All 1,072 pilots passed with the batch repeat included. Retain both standalone Odin failures. No platform substitution for the 17 Windows and one Linux skips. All 1,462 selected native methods passed on the first attempt. The fresh matrix has 40 run, 40 build and 32 vet passes. Vet rejects -o in eight unsupported configurations.

The 30 examples and 22 local projects all returned safe and zero leak findings via the ordinary command (vet52-latest.jsonl). Fresh and saved translation results agree on 17 verified and 35 unsupported. Checked all 405 Rust and Lean comparisons, the 42-case register and the separate 90-case view matrix. All 128 final audit and hygiene checks passed. The installed shell command resolves to ~/Thor/thor and reproduced the alias diagnostic and expected safety results. No Windows connection. All runs have ended. The full production theorem remains open.
<!-- /core-campaign -->

### Guarded macOS release scheduling · 2026-12-28 UTC

The 90-minute target remains open. On the M1 Pro the guarded eight-worker
schedule reduced the sampled peak by 15.5%. Its phase total was 36 seconds
slower than the prior run. The ten-worker experiment moved the generated
campaign alongside the native tests, but contention offset the time saved.
Eight remains the default cap. Fresh Lean processes were used throughout.

| Measurement | Prior eight | Guarded eight | Guarded ten |
| --- | ---: | ---: | ---: |
| Setup, live editor and native tests | 41m 59s | 42m 16s | 50m 49s |
| Lean audit | 39m 23s | 40m 33s | 39m 41s |
| Verification pilots | 39m 43s | 40m 30s | about 45m |
| Generated campaign | 12m 04s | 12m 11s | 49m 10s |
| Comparable elapsed phases, excluding retries | 94m 25s | 95m 01s | 95m 51s |
| Peak sampled test footprint | 10,713 MiB | 9,055 MiB | 9,378 MiB |

Phases overlap. The two guarded runs also move the extra TLS profiles,
demo and packaging into setup. The previous run had those as a separate
phase. Both guarded runs used the same prior timing history, local fish,
live editor checks and fresh proof builds. System pressure stayed normal
and swap usage was zero. The largest individual Lean process reached
8,009 MiB. The permanent supervisor records pressure, swap, compressor
growth and process footprints. See [local tiers](../../DEVELOPMENT.md#local-test-tiers).

Neither guarded timing represents an uninterrupted green release.
The local Odin compiler stopped on an internal assertion during a
`#run` helper build at eight workers. The original native run failed.
All 19 methods in the affected module passed separately with unchanged
flags. The continuation verified the compiler, roster, import key and
inventory and rebuilt the disposable imports. It checked the original
coverage sample, which contains none of the repeated methods. Repeated
setup and the module rerun ran together and added 3m 20s, bringing the
two measured invocations to **98m 21s**. At ten workers Odin stopped
during a different helper build. The full type-argument profile test
passed separately in 4m 02s. The runner still fails on a backend crash.
No automatic retry or change to Odin flags was added.

After reconciliation the native results were 7,563 passes and the same
18 platform skips. All 1,072 verification tests passed at eight workers.
The original rosters were preserved and nine runner tests added. Both
fish checks and 1,180 TLS tests in each of three profiles passed.
All 1,485 cold/warm pairs matched, as did the mutation classifications,
reduction evidence, 120 CLI results and 52 project classifications.
Lean checked 40,002 theorem declarations, 230 selected declarations
and 412 protocol comparisons. The fixture review changed no selected
claim, generated proof index or compiler input.

Two earlier attempts exposed a wall-clock timeout in the full vet demo,
an in-place mock executable rewrite and a mutation test rewriting double
underscores inside a source path. The timeout change leaves vet's analysis
budget intact. The mutation regression now uses a filename with double
underscores. Local evidence is in `dist/validation/guarded-release/`.
See `benchmark.json`, `release/` for the native attempt, `after-native/`
for reconciliation and completion, and `ten/` for the overlap experiment.

### Full macOS release with fresh Lean processes · 2026-12-27 UTC

The local suite passed with replay reuse disabled. Successful phases took
**94m 25s** including the live editor tests, 4m 25s above 90 minutes.
Actual elapsed time was 114m 11s including two protective stops and restarts.
The table compares phase measurements on this M1 Pro. The last row excludes
the primary live VS Code test to match the earlier baseline. Parallel phases
overlap and should not be added together.

| Phase | Previous | Fresh Lean rerun |
| --- | ---: | ---: |
| Fresh imports, included in native | 3m 21s | 3m 15s |
| Native with setup, excluding live editor | 41m 35s | 40m 59s |
| Lean audit | 40m 21s | 39m 23s |
| Verification tests alongside the audit | 42m 26s | 39m 43s |
| Generated release campaign | 29m 00s | 12m 04s |
| Comparable phase sum | 114m 18s | 93m 55s |

All 7,562 previous native outcomes matched and ten added tests passed.
The totals are 7,554 passes and 18 platform skips, including 17 Windows
or Windows SDK cases and one Linux layout case. Both fish PATH tests passed.
All 1,072 verification tests passed. Lean checked 40,002 theorem declarations,
230 selected declarations and 412 protocol comparisons. The CLI matrix and
all 52 project classifications matched. The translation checker still covers
17 projects with 35 outside its supported subset.

The 1,485 generated pairs preserved the earlier 2,140 pairs' observations.
The comparison included command and flag combinations, cold and warm results,
ordered outputs, rejection locations relative to each function, mutation
outcomes and reduction evidence. Campaign timing includes overlapping work
and depends on system load.

An external monitor sampled every quarter second. A 4 GiB single-process
threshold stopped the first attempt. A 5 GiB system-wide compression threshold
stopped the second. The final run measured compression growth from its starting
level, with the same 11 GiB group ceiling and pressure and swap guards. It
staggered nine large audit modules through a temporary launcher. This run
predated the permanent scheduling and monitoring changes above.
Both retries validated the completed native results, compiler, roster and
imports, then restarted all later stages. Peak sampled group footprint was
10.46 GiB, with normal system pressure and zero swap use across all attempts.
Logs and the comparison are in `dist/validation/fresh-lean-release/` locally.

### Generated programs and worker memory · 2026-12-27 UTC

**The full release benchmark was interrupted.** During the first parallel
worker experiment, a macOS memory report at 04:04 local time attributed
155.9 GiB of accounted pages to six Lean processes in the app's group.
The largest accounted for 76.8 GiB, mostly compressed. The first trial
was stopped. A second trial reached the native tests after all 17 setup
checks passed. The Mac ran out of application memory and was restarted.
The earlier report cannot explain the exact later figure in the dialog.
Keep the previous 1h 54m 18s phase sum as the baseline. There is no new
full-suite result against the 90-minute target.

Fresh Lean processes are the default. The optional experiment is limited
to one shard per library and eight requests per worker with identical
imports. Lean receives a 1 GiB budget and an independent monitor samples
footprint during requests. A stopped or unmeasurable worker cannot supply
a passing verdict for an unfinished replay. The ordinary CLI checks it again.
Ten small `Init` proofs took 10.21s fresh and 3.54s with the first two fresh
and eight on one worker. The largest footprint sampled between requests was
516 MiB. This small measurement does not establish a safe parallel workload.
The persistent Rust prototype saved only about 4% on eight small builds.
The normal Thor CLI still starts a fresh process.

The default generated release plan has 1,485 cold/warm pairs, down from
2,140. Plan tests compare ordered output rows, flags, configuration, probe
counts and individual diagnostic locations. Vet packages, single-fault cases
and the independent 420-pair generation plan retain their boundaries.
The original grouping remains available via `--original-groups`.

Sequential samples on the same compiler after the restart checked every
output row on cold and warm runs. Each sample used the first combined
group under the normal checked policy.

| Sample | Rows per run | Separate | Combined |
| --- | ---: | ---: | ---: |
| Bounded ownership | 96 | 10.10s | 6.25s |
| Differential | 96 | 11.28s | 7.15s |
| Rewrites | 110 | 15.27s | 7.85s |

Separately, 16 ownership probes with concrete top-level pure callback
arguments went from 32 helper compilations to one. Checked cold execution
fell from 15.04s to 1.20s and warm execution took 0.49s and 0.50s. The
ordinary shell command compiled three calls with one helper, then zero.
The 64 targeted tests, three review checks and translation gate passed.
The full campaign, proof audit and remaining native tests still require
fresh execution. No Windows host was used.

### Compile-time helpers and Lean throughput · 2026-12-27 UTC

Independent global, non-generic pure calls returning compatible flat scalar
slices or dynamic arrays can now share a native helper. The helper writes
each value to the existing packet format before releasing that call's
scratch storage. The 32-call limit, per-value cache validation, finite
deadlines, resource checks and fallback to the original requests remain.
Eligible adjacent explicit `#run` declarations in one block with literal
arguments can also share a helper. Tests cover separate ownership, changed
arguments, aliases, dynamic lengths, source positions, control flow and
cache boundaries, including no-assert and unchecked builds.

On this M1 Pro, the first 16-seed differential fixture contains one
explicit `#run` and automatic calls. The following means are seconds for
two runs of each compiler in opposite orders. Each pair had a fresh project
and cache, followed by an unchanged rebuild. Both executables ran and
their full output was checked.

| Build | Cold before | Cold after | Warm before | Warm after |
| --- | ---: | ---: | ---: | ---: |
| Checked | 5.377 | 2.367 | 1.140 | 1.158 |
| Assertions disabled | 5.356 | 2.453 | 1.128 | 1.119 |
| Optimized | 19.108 | 7.187 | 3.788 | 3.703 |
| Unchecked | 17.790 | 6.698 | 3.484 | 3.417 |

Cold helper compilations fell from 11 to 3. Both warm builds still
compile one helper for the remaining calls through a generic dependency.
The ordinary shell command also ran three adjacent explicit owned calls
with one cold helper and none on the unchanged rebuild.

Release builds all 513 Lean imports in one dependency graph, then publishes
the verified common subset for Part C. The main proof graph includes the
76 audit modules, with long chains of kernel reductions prioritized. The proof
requirements are unchanged. On a 51-module sample, the default
thread settings took 83.4s and 82.9s, versus 84.8s for `-j1` and 85.0s
for `-j2`. Keep the default.

| Local release benchmark, eight workers | Previous | This run |
| --- | ---: | ---: |
| Fresh shared imports, included in native | 4m 02s | 3m 21s |
| Native suite with setup | 42m 34s | 41m 35s |
| Lean audit | 42m 58s | 40m 21s |
| Verification tests, concurrent with audit | 42m 41s | 42m 26s |
| Generated release campaign, six workers | 43m 19s | 29m 00s |
| Comparable phase sum excluding the primary live editor test | 2h 10m 10s | 1h 54m 18s |

This estimates a 15m 51s saving (12.2%) and leaves roughly 84 minutes
above the 30-minute goal. The live editor test also passed this time and
adds 26s. The parallel verification phase is limited by the longer of the
audit and the test run. These are phase measurements, not a single
uninterrupted passing run. They exclude failed attempts and reruns.
The successful generated campaign overlapped less with coverage than the
previous campaign, so the measured difference also includes scheduling
and machine load. The resumed coverage check rebuilt temporary imports
and took about 20 minutes, still shorter than the campaign.

All previous native outcomes matched, with 21 additional passing tests
since the native baseline (7,544 passed and 18 skipped). The verification
suite matched all 1,072 outcomes. All 2,140 generated cold/warm pairs matched
the previous raw observations. The mutation controls and fresh replay passed.
Lean checked 40,002 theorem declarations, 230 selected declarations and 412
protocol comparisons. The 52-project replays retained the same coverage
(17 verified and 35 outside the translation checker). The 120 CLI cells
retained the same statuses, including eight unsupported vet modes. The
ordinary shell command ran the updated compiler with the existing PATH.

The first native run exposed outdated runtime and branch inventories. After
reviewing the new operations, the complete native rerun passed. One dependent
review digest required a further update and its entire 78-test verification
batch passed on rerun (86s). An internal Odin assertion in a vet fixture
passed twice in isolation and on the full rerun. Separately, native Odin
exited without diagnostics on the warm debug reference for `odin-16`.
Three isolated pairs passed, then the complete generated campaign passed
with unchanged flags. The cause of these intermittent backend failures
remains unconfirmed. No failures are automatically ignored or converted
to passes. See `dist/validation/helper-lean` on this Mac for timings,
both failures, the rerun reports and the comparison against the previous run.

### Native Odin compilation in paired tests · 2026-12-27 UTC

The [test tiers](../../DEVELOPMENT.md#local-test-tiers) now share a single
native image between matching positive observations in a disposable workspace.
The first build exports its Odin dependency list. The second checks the source
bytes, including siblings omitted by build tags, package links, toolchain,
environment, flags and image. A mismatch falls back to Odin. Both Thor commands
and program executions run. The wrapper preserves backend signals so Thor
can still perform its normal serial retry after a silent Odin crash.

| Apple M1 Pro, eight workers | Previous | This run | Duplicate compiles avoided |
| --- | ---: | ---: | ---: |
| 1,072 verification methods | 54m 06s | 42m 41s | 3,777 |
| Lean audit, concurrent with those methods | 41m 57s | 42m 58s | 0 |
| Generated campaign, concurrent with coverage | 42m 26s | 43m 19s | 406 |
| Elapsed for both phases, excluding import setup | 1h 36m 34s | 1h 26m 16s | 4,183 |

The 10m 18s reduction includes the scheduling changes described below.
To isolate native reuse, a separate comparison on the same schedule ran
16 pilot fixtures and 57 generated cases with reuse off and on. Avoiding
93 compilations cut wall time from 226.58s to 217.04s (4.2%) and CPU time
from 1,269.49s to 1,193.49s (6.0%). These are single runs.

All verification outcomes, all four generated reports (2,140 pairs) and
the coverage report matched the previous run. The mutation controls and
fresh reduction replay passed. All 53 focused tests passed, including
14 native-pair regressions. The coverage check reused the prior native
sample and reran the project and CLI checks. Combining the new phases
with the previous native and editor measurements projects **2h 10m 10s**
for the same scope as below. The full tier and live editor were not retimed.
The benchmark, raw logs and comparison scripts are in
`dist/validation/odin-timing` on this Mac.

### Local suite timing · 2026-12-27 UTC

Use the [three test tiers](../../DEVELOPMENT.md#local-test-tiers). The
release tier rebuilds the 513 proof imports once and shares them across
processes. It checks the 230 selected declarations in the same workspace
as the full Phase 3 audit. Replays, negative controls and generated
programs still run. Timings influence scheduling only.

| Apple M1 Pro, 10 cores | Earlier run | Measured this round |
| --- | ---: | ---: |
| Quick, 407 methods | — | 1m 17s |
| Native suite, including fresh Lean setup | 1h 50m 15s | 42m 34s |
| Kernel dependency and table test within that suite | 30m 37s | 1m 19s |
| 1,072 verification tests | 1h 37m 11s | 54m 06s |
| Generated campaign | 1h 41m 01s | 42m 26s |

The earlier suites overlapped and used different worker counts. The new
full-tier time includes tool builds, Cargo, runtime, checked TLS and editor
unit tests. The 41m 57s combined audit overlapped the verification tests.
The campaign overlapped the coverage checks. The tier runner now schedules
large fixture matrices earlier and can use timings from both suites.
These scheduling refinements passed roster checks after the timed batches.

The completed release phases total **2h 20m 28s**, measured separately.
The interactive VS Code test stopped on bracket navigation while macOS was
locked. Standalone Run and CodeLLDB passed separately. The release runner
now starts with the live editor tests and still requires them to pass.
There is no green end-to-end release timing for this round. The local
benchmark and logs are under `dist/validation/tiers-dev`.

All 7,533 existing native methods and eight new runner tests were present.
7,523 passed, including Finder and fish. Seventeen required Windows or its
SDK and one required Linux XDG. All 1,072 verification methods passed.
The [fresh coverage report](../../verification/practical/baseline.md)
matches all 1,462 sampled outcomes, 120 CLI cells and both sets of 52
project results. The 420 generation, 1,170 differential, 170 rewrite and
380 bounded pairs matched the prior reports. All non-equivalent mutations
were detected by the end of the retest. The proof scope is unchanged.

### Release review · 2026-12-26

The Rust compiler is the only compiler in this checkout. The retired Python
implementation and its implementation-only suite remain available at
`python-reference-2026-11-21`. Python still drives tests and checks results.
The review corrected standalone Odin for package-level `when`, checked live
selective imports, preserved read-only alias diagnostics through `#runtime`,
and fixed TLS highlighting for multiple immutable bindings.

Of 7,533 native test methods, 7,516 passed after reruns, including the
macOS Finder, fish and Ubuntu ARM64 XDG checks. The other 17 require Windows
or its SDK. The [coverage report](../../verification/practical/baseline.md)
records all 1,462 reviewed methods and the repeated scope check. The release
replay and 1,072 verification tests passed after corrections.

The Phase 3 review checked 1,373 modules, with independent modules built in
parallel after a clean start. Its dependency audit now checks how the written
header determines result promotion before specialization. The audit covered
40,002 theorem declarations and matched all 412 diagnostic decodes. The
[conditional statement](../../verification/phase3/b-completion-audit.md)
still has an open observer and 28 proof obligations. Passing these checks
does not establish an unconditional production theorem.

<!-- practical-9-rest -->
### Practical verification · Step 9.2–9.10

2026-12-26 18:33 UTC · [Step 9 proof list and completion criteria](../../verification/phase3/practical-proofs.md) · **100%** of Step 9 · Estimated active time remaining **0 minutes**.

[Practical Step 9 is complete](../../verification/phase3/practical-proofs.md#reassessment-after-910). A clean Lean rebuild reproduced [168 general lemmas and 62 concrete checks](../../verification/practical/selected.json). The ownership oracle matched 2,789 finite rows. The [extended replay](../../verification/practical/release.json), [375 extra cold/warm pairs, 83 direct observations and four new altered compilers](../../verification/practical/selected-runs.json) passed. All 101 focused regressions and 30 final inventory and replay tests passed, with overlapping coverage. The [scope and reassessment](../../verification/phase3/practical-roadmap.md#reassessment-after-step-9) leave the 189 model obligations, external interpretation, observer and 28 production proofs open. This is the final practical milestone.

The percentage measures ten equal milestones, with partial credit for checked subclaims. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-rest -->

<!-- practical-9-1 -->
### Practical verification · Step 9.1

2026-12-26 16:56 UTC · [Step 9 proof list and completion criteria](../../verification/phase3/practical-proofs.md) · **100%** of the pilot · Estimated active time remaining **0 minutes**.

[9.1 results and limits](../../verification/practical/ownership.md) · [Checked inventory](../../verification/practical/ownership.json) · [Reassessment](../../verification/phase3/practical-proofs.md#reassessment-after-91). Lean checked 48 general lemmas and 24 concrete declarations. All 2,789 finite comparisons, 380 cold/warm compiler pairs over 1,224 programs, both altered joins and the focused regressions passed. No search limits changed. A stale input can still stop vet at a checked helper’s entry before it has a trace for the actual read. No production slot was closed.

The initial 9.1 estimate of 20–50 more active hours is historical. See the latest Step 9 checkpoint above.

The percentage measures pilot milestones. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-1 -->

<!-- practical-4-8 -->
### Practical verification, Steps 4–8

2026-12-26 07:59 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **Step 8 · 100%** · Estimated time remaining **0 min** for this step and **0 min** through Step 8.

4. [Independent comparisons](../../verification/practical/comparisons.md) passed 1,170 cold/warm pairs before and after the fixes. All 23,040 Thor output rows and 1,920 independent Odin rows matched. Unsupported flags and undetermined vet results are counted separately. The earlier optimized diagnostic failure reproduced.
5. Complete. [Equivalent programs and controls](../../verification/practical/comparisons.md#step-5--rewrite-side-conditions) passed 170 pairs and 6,640 expected observations, including all 21 pairs of rules and four counterexamples.
6. Complete. [1,224 bounded ownership cases](../../verification/practical/bounds.md) passed on all five profiles with both cache histories. Of the distinct cases, 288 must execute both routes and 936 must be rejected. No search limits changed. The ordinary Mac shell command confirmed both compiler fixes.
7. Complete. [Mutation controls](../../verification/practical/mutations.md) caught four of the initial five incorrect compilers. Added repetition probes caught the survivor. All three reserved changes were detected, the comment control matched and no change was unbuildable or inconclusive.
8. Complete. [Fast and release checks](../../verification/practical/replay.md) passed, including fresh diagnostic and value replays. [Six reports](../../verification/practical/release.json) were reconciled with raw observations. All 1,462 selected native tests passed without retries or skips, including 1,123 release methods. The mode matrix has 112 passes and eight expected option rejections. The Lean audit checked 4,283 theorem entries. All 405 comparisons agreed. Fresh and saved project replays agreed on 17 verified and 35 unsupported. [Next step and limits](../../verification/phase3/practical-roadmap.md#reassessment-after-step-8). No universal proof claim or change to proof counts.

Estimates cover implementation and local validation. Percentages refer to the current task, never a share of language correctness. This run uses macOS ARM64 only.
<!-- /practical-4-8 -->

<!-- practical-step-3 -->
### Step 3 — compositional program generation

2026-12-26 06:19 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

1. Scoped generation to typed calls, ownership and aliasing, evaluation order and early returns.
2. Implemented deterministic trees, both input routes, finite effect traces, lifetime checks, native allocation tracking, seed replay and a batched compile-time observer.
3. Classified missing cleanup, released reads and results, type errors and scope errors independently. Seed 0 exposed an optimized build diagnostic mismatch. A hand reduction and direct Odin comparison isolated an unsupported build flag passed to the auxiliary check.
4. Corrected the auxiliary option filter. The original seed and its six-line reduction now report the scope error under optimization. All 82 focused tests and 84 audit tests passed. Verified both failure and success from a project with the ordinary `~/Thor/thor` command. Fresh and saved replays agree on 52 projects (17 verified, 35 unsupported).
5. All 7,680/7,680 route observations and 600/600 expected rejections matched across 40 Mac configurations. [Results and reproduction](../../verification/practical/generation.md) · [Machine evidence](../../verification/practical/generation.json). Lean checked 4,283 theorem entries and 604 structure constructors. All 405 compiler comparisons agreed. All 1,462 selected native methods passed on the first run. Of 120 command cells, 112 passed and eight were expected unsupported vet options. Two captures of the refreshed [baseline](../../verification/practical/baseline.md) matched byte for byte.

The original test draft placed one cleanup diagnostic one line too early. Corrected the expected line against the source and verified that the diagnostic survives alongside the scope error. The Part C review digest is now `8f3f10afd23adbd70c40d2bef3cfc5dae6f40a0b8b08b8d8dbccddbbac744e06`. The initial Step 2 capture remains under `dist/validation/practical-step2/first-baseline.*`. Raw Step 3 evidence is under `dist/validation/practical-step3/`. This run covers macOS ARM64 only. Step 4 is next.

Progress measures this task only. The conditional statement and strict production gate remain unchanged.
<!-- /practical-step-3 -->

<!-- practical-step-2 -->
### Step 2 — measurable verification coverage

2026-12-26 05:14 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

1. Reconciled 94 rules in 41 families, 332 contexts and 614 links.
2. Linked 51 joint exercises across all 41 families and seven interaction areas. Selected 1,462 native methods plus 11 archival exclusions.
3. Fresh and saved replays agree on all 52 projects (17 verified, 35 unsupported). All 17,280 runtime observations matched. Of 120 command cases, 112 passed and 8 were expected unsupported vet requests.
4. All 1,462 selected methods have passing outcomes. The initial run had one stale extension count, followed by a complete 7/7 module rerun. All 84 audit and accounting tests passed. Lean checked 4,283 theorem signatures and 604 constructors. All 405 compiler comparisons agreed.
5. Published the [baseline](../../verification/practical/baseline.md), [machine evidence](../../verification/practical/baseline.json) and [query instructions](../../verification/practical/README.md). A second capture reproduced both files byte for byte. Negative checks rejected a missing mode, a changed outcome and a missing project explanation.

All 94 rules have a passing linked test. The dedicated command matrix targets 20 rules in 12 families. Joint exercises cover 67 rules in 35 contexts. Of 626 scoped model obligations, 437 are proved and 189 remain open. Every rule has open work. No release approval or universal production proof follows.

The review corrections cover the qualified builtin pointer, output filename selection and runtime rendering projections. Updated Part C review digest `7d93226b53362b577737792f8796fd72d572bd4daed56ea3a66890134bb028fe`. Raw Mac evidence is under `dist/validation/practical-step2/`, including the original native report and `repeat.json`. Only macOS ARM64 was exercised.

Progress measures this task only. The conditional statement and strict production gate remain unchanged.
<!-- /practical-step-2 -->

<!-- practical-step-1 -->
### Step 1 — conditional Step B

2026-12-26 04:08 UTC · [Nine-step roadmap](../../verification/phase3/practical-roadmap.md) · [Proof inventory](../../verification/phase3/conditional-step-b.md) · **Step 1 complete, 4/4 review checkpoints (100%)**. Estimated active time remaining for Step 1 **0 min**.

1. Reused the checked implication for one fixed set of external meanings. No new trust or Lean axioms.
2. Saved the revised roadmap, scope, acceptance criteria and restrictions.
3. Mapped the shared observer, 28 open proofs and nine priorities. All 104 focused tests passed.
4. Rechecked 380 pinned compiler inputs, six binding reviews, 374 statement modules and 22,380 theorem declarations with dependencies across 648 modules. Seven altered statements rejected. Strict gate refused production approval as expected. Focused Mac validation only. The longer general workbench was stopped before finishing unrelated example checks.

Local evidence for Step 1 is in `dist/validation/phase3-proof-sheet/conditional/{focus,tests,strict}.log`.

Strict B10 stays open at 3/5 milestones. No production proof or ETA. The previous investigations below are historical.
<!-- /practical-step-1 -->

### B10 — minimum proof-only handoff

<!-- ir-review -->
2026-12-26 03:14 UTC · [Lower-level assessment](../../verification/phase3/b10/lower-level.md) **5/5 (100%)**. Estimated active time remaining **0 min**. Finished before the 06:53 UTC cap.

1. Identify usable models and preserve exact inputs — done.
2. Inspect the actual release representation — done.
3. Test scalar parsing and vet classification — done.
4. Test effectful code and coverage limits — done.
5. Reassess strict B and check the evidence — done.

Completed in about 21 minutes, below the cap. The optimized parser and vet region support focused checks. The whole release and host effects still lack adequate semantics. Replayed 29 checks and four negative controls, checked 90 native builds and passed 102 focused tests. The production gate still refuses completion. Strict B10 remains 3/5 by milestones. No full Step B ETA.
<!-- /ir-review -->

<!-- extraction-review -->
2026-12-26 02:51 UTC · [Extraction assessment](../../verification/phase3/b10/extraction.md) **5/5 (100%)**. Strict B10 still **3/5**. C remains on hold.

| Step | Progress | Estimated active time left |
| --- | --- | --- |
| 1. Trust boundary | Done | 0 |
| 2. Rust extraction on Thor | Done | 0 |
| 3. Unsupported constructs | Done | 0 |
| 4. Minimum Odin contracts | Done | 0 |
| 5. Step B reassessment | Done | 0 |

Assessment complete. Six selected Rust definitions elaborated together. The parser and vet trials exposed missing translation support. All 33 Odin checks and 102 focused tests passed. The production gate still refuses completion. No reliable strict Step B ETA. Recommended next experiment, if approved, is capped at 2–4 active hours.
<!-- /extraction-review -->

### Earlier B10 checkpoints

2026-12-25 00:19 UTC · **B10 remains 3/5 (60% by milestone count). C is on hold.**

The [call and exit review](../../verification/phase3/b10/rules.md#rust-call-and-exit-rules) is complete.
Lean connects finite call derivations and checked source receipts to
the existing execution judgment under a proposed independent rule.
It preserves definedness and both possible and required traces across
matching source machines. A kernel check now derives a concrete exit
from the program bytes. The previous missing-step interpretation fails
for that example. An interpretation can still withhold execution of
the pinned application while meeting the pilot rules. The main wrapper
is recognized in isolation. Its effectful callee and the surrounding
crate still require independent semantics.

Local Mac verification checked 775 modules, 27,956 theorem declarations,
336 Lean controls and the same 29 slots. All 102 focused tests and
46 native cases passed. The 112 static comparisons matched rustc and
all seven altered call checkers failed controls. The release check
correctly refused completion. No compiler changes, new assumptions
or Windows connection.

**Earlier plan, since assessed** — carry the same independence check to the installed tool and
Odin job in B10.3. Require independent facts for actual input selection
and execution before applying a source rule. B10.2 still needs the full
Rust source and host behavior. The [artifact assessment](../../verification/phase3/b10/rules.md#artifact-assessment)
rules out relying on a build record alone. No reliable full B10 ETA.

2026-12-24 22:13 UTC · **B10 audit completed for fixed external meanings. Step B remains open.**

The [checked handoff](../../verification/phase3/b10/README.md) recovers
the original guarantee from the same observer and 28 proof obligations
for fixed host, Rust and Odin meanings. A [counterexample](../../verification/phase3/b10/HandoffCases.lean)
shows why selecting those meanings is still necessary. The
[minimum rule plan](../../verification/phase3/b10/rules.md) precedes C.

The final inspection checked 38,908 theorem declarations and their dependencies. All 102 focused tests passed. The later focused check covered 724 modules and 27,137 theorem declarations.
See the [roadmap](translation-phase3.md#b10--minimum-proof-only-handoff)
and [Step B tracker](../../verification/phase3/step-b-progress.md).

### Step B completion audit

2026-12-24 21:01 UTC · Five audit stages complete · Local Mac only. Estimated remaining active audit time 0 minutes, excluding repairs and production proofs.

| Audit stage | Complete | Estimated work left |
| --- | ---: | --- |
| 1. Independent user guarantee | 100% | Done |
| 2. Sufficiency proof, no admissions | 100% | Done |
| 3. Consistency and negative controls | 100% | Done |
| 4. Observer and proof dependency inventory | 100% | Done |
| 5. Automated check and specification freeze | 100% | Done |

The conditional sufficiency theorem passed without admissions. The corrected exit requirements, 374-module statement review, 719-module kernel check and 101 focused tests passed. Nine incorrect variants were rejected. The production declaration still requires an independent deployment, Rust and Odin interpretation before a proof-only handoff. No ETA is assigned to that separate work.

[Audit record](../../verification/phase3/b-completion-audit.md). Step B remains open.

### B9.4 — external definitions and final audit

2026-12-24 05:52 UTC · Local Mac only. Estimates cover remaining active work on each substep, excluding proofs.

| Substep | Complete | ETA |
| --- | ---: | --- |
| a. Deployment and Cargo | 100% | 0 min |
| b. External operations | 100% | 0 min |
| c. Integration and audit | 100% | 0 min |

B9.4a–c finished in about 56 active minutes on this Mac. The audit checked 38,701 existing theorem declarations and their dependencies, matched 380 pinned inputs, passed 98 tests and rejected 27 deliberate changes. **Step B is still open.** The standalone declaration requires `documented : ReferenceRules` independently of its observer and 27 proof slots. The next task is to identify or define the intended deployment and external language primitives. No reliable ETA for that separate work yet.

[Roadmap](translation-phase3.md#b94--external-definitions-and-final-audit). Proof work remains open.

### B9.3d — final statement audit

2026-12-24 04:41 UTC • **100% of the B9.3d integration and audit**. About 16 active minutes on this Mac, 0 remaining for this review. All 380 inputs matched. Checked 26,928 declarations across 710 modules, passed 98 tests and rejected 32 deliberate changes. Step B still needs an independent external interpretation before only the observer and 27 proofs remain. No reliable ETA for that binding yet.

[Revised roadmap](translation-phase3.md#b9--final-statement-before-the-proof). Production proofs are open.

### B9.3c — production correspondence

2026-12-24 04:24 UTC • **100% of the B9.3c statement**, 0 minutes remaining. About 15 active minutes on this Mac. The six correspondence duties elaborated with sorry in a separate worksheet. Verified all 380 inputs, checked 26,928 theorem declarations and dependencies in 710 modules, passed 97 tests and rejected all 21 deliberate changes. B9.3d still needs to integrate and audit the statement for the fixed external interpretation. Estimate 15–30 active minutes for that review if it reveals no additional definition gap.

[Revised roadmap](translation-phase3.md#b9--final-statement-before-the-proof). B9.3d remains. Production proofs are open.

### B9.3b — independent external contracts

2026-12-24 03:48 UTC • **100% of B9.3b**. 0 minutes remaining for this stage. About 16 active minutes spent locally. The revised roadmap and service contracts are saved. Lean checked 26,903 theorem declarations and dependencies across 708 selected modules. All 380 inputs matched, 97 tests passed and all 13 deliberate changes were rejected. The three nonempty-domain proof slots were checked separately with `sorry` and remain open. B9.3c must fix the external meanings independently and link the actual revision. No reliable ETA yet for the full handoff.

[Revised roadmap](translation-phase3.md#b9--final-statement-before-the-proof). B9.3c and B9.3d remain. The 21 draft proof obligations are open.

### B9.2 — production theorem statement

2026-12-24 03:21 UTC • **100% of the draft and signature checks complete**. 0 minutes remaining for that scope. Independent production binding remains open with no reliable ETA. The B9.3 review remains.

About 12 active minutes on this Mac. Lean checked the joint declaration with two temporary data parameters. The 97 selected tests passed, eight incorrect variants failed and the focused kernel audit covered 26,678 declarations in 699 modules. Without the temporary parameters Lean rejects both missing names. The next check must establish independent reviewedRust and reviewedWorld definitions before a proof-only handoff.

[Revised roadmap](translation-phase3.md#b9--final-statement-before-the-proof). All 21 proof duties remain open.

### B9.1 — trusted environment

2026-12-24 03:08 UTC • **100% complete**. 0 minutes remaining for B9.1. B9.2 and B9.3 remain.

B9.1 took about 19 active minutes. The pinned build, loaded image, defined Rust execution and Thor-specific observation correspondence are four new goals alongside the original 17. Checked 380 inputs, 96 tests, ten rejected mutations and 26,678 theorem declarations in 698 selected modules on this Mac. B9.2 must use the independently fixed external interpretations for both Contact and Shipped. The generic Odin law alone cannot identify a real Rust toolchain.

[Revised roadmap](translation-phase3.md#b9--final-statement-before-the-proof). All 21 proof duties remain open.

### B8 — compatibility and assumptions audit

2026-12-24 02:26 UTC • **100% complete**. B8 complete, 0 minutes remaining. This estimate covers B8 only. The 17 proof obligations remain open.

Finished the scoped compatibility repairs and external assumption review on this Mac in about 49 active minutes. 519 distinct tests passed. Lean checked 27,915 theorem declarations and their dependencies across the selected 795 modules. The binding check rejected all five deliberate changes. The ordinary ~/Thor/thor command passed the project checks. Full Phase 3 replay and the production proof remain separate.

[B8 review, results and remaining scope](../../verification/phase3/b8-audit.md). The revised Part C digest is
`6a8e9cdcbab2f0bd339373bff275e64403e65fa86f58952cc54dcb8a3d68bb74`.

### B7 — compiler discrepancies

2026-12-24 01:27 UTC • **100% complete**. B7 complete, 0 minutes remaining. This estimate covers B7 only. The 17 proof obligations remain open.

Finished the five B5 and B6 compiler repairs on this Mac. The optimized build passed 196 selected tests. Two independent historical compatibility probes still fail for read-only arguments through `#runtime`, negative exponents and a compound predicate span. The public statement is unchanged.

[B7 changes, validation and remaining issues](../../verification/phase3/compiler-repairs.md). The B7 Part C review digest was
`11b8bbc64568e66200ed6a11e0332971d65e6a7521bfd9bf0b89c4c17a446160`.

### B6 — definition repairs

2026-12-24 00:45 UTC. **100% of B6** by work estimate. B6 review finished. **0 minutes remaining for B6.** All 17 proof fields remain open.

B6 took about 40 active minutes. All six definition changes and the final audit are complete. The 125 selected tests passed. The combined Lean audit covered 878 modules. The compiler counterexamples remain open, including a misplaced diagnostic for `x y`. No production code changed.

See the [B6 results and remaining limits](../../verification/phase3/claim-repairs.md) and [step tracker](../../verification/phase3/step-b-progress.md).

### B5 — statement audit complete, proof-only handoff blocked

2026-12-23 23:02 UTC. **5/5 statement checkpoints**, **B5 audit 100%**.
No B5 work remaining. The [tracker](../../verification/phase3/step-b-progress.md)
distinguishes this milestone from proof completion. All 17 proofs are open.

The [audit](../../verification/phase3/claim-audit.md) maps each obligation
to the original goal. Updated installation resources, early syntax and
dialect diagnostics, and procedure reference selection. Lean checked
the dependencies, both worksheets and the selected theorem audit. The
380 inputs matched. All 27 deliberate negative checks failed as expected.
104 supporting and 10 focused characterization tests passed on this Mac.

Resume with general compound assignment, temporary interpolation lifetimes
and positive grammar errors. Check generic library callers, static choice
correlation and errors before linking. The standalone output, collection
path and observable vet edit counterexamples remain open. The release gate
remains closed. No compiler changes or remote validation in B5.

### B4 — specialize the statement

2026-12-23 22:39 UTC. **B4 complete (100%)**, **4 of 5 Step B checkpoints complete**.
Allow **40–120 active minutes** for B5 if the audit finds no substantial
new definition gaps. See the [tracker](../../verification/phase3/step-b-progress.md).

[Shipped i](../../verification/phase3/P3FinalShipped.lean) uses the same
external installation for both inputs. The draft leaves all 17 proofs
open. Lean checked both worksheet forms and the 380 pinned compiler
inputs matched the checkout. All 17 omissions and five weakened statements
failed as intended. The 104 supporting tests passed locally.

The B4 handoff called for an audit of the domain, [external assumptions](translation-boundary.md#external)
and observations against the original goal. See B5 for the result.

### B3 — bind the two inputs of the statement

2026-12-23 22:08 UTC. **B3 complete (100%)**.
See the [weighted tracker](../../verification/phase3/step-b-progress.md)
and [bindings and assumptions](../../verification/phase3/claim-dependencies.md#b3-result).

Both definitions type-check for the same installation. Lean checked 200
regression conditions, both inventories and 1,065 theorem declarations
with their dependencies in the selected modules. Two deliberately changed
binding checks failed as expected. All 97 supporting Python tests passed.
The original draft retains 17 proof holes.

B3 supplied the independent inputs
[`sourceFor i` and `reviewedStation i`](../../verification/phase3/P3FinalStation.lean).
The same Odin transaction now ties direct reading to the tool invocation
and the same inherited operations feed the source. A missing service
does not count as a native rejection. The source rules distinguish
library, test and process entry, record all permitted static logs,
handle failed static assertions and recover nominal struct fields.
Source coverage and actual compiler correctness remain proof obligations.

### B2 — statement dependencies

The [original inventory](../../verification/phase3/claim-dependencies.md)
identified the two inputs and four deliberately changed drafts were
rejected. The B3 estimate above supersedes the B2 forecast.

### Step 1 — minimal compositional language specification

At 2026-12-23 19:34 UTC the [tracker](../../verification/phase3/source-progress.md)
records **88/88 decisions (100%)**. All 44 local rules and 44 composition
entries have definitions. This completes the [narrow specification milestone](translation-phase3.md#step-1--source-interpretation).
There is no remaining time estimate for this scope. The tracker recorded
1.60 active hours since the reset at 73/88. The [old estimate](../../verification/phase3/source-interpretation-history.md)
included source reading and ordinary command runs and is archived.

**Reading the specification.** Start at [Specification](../../verification/phase3/P3GeneralSpecOutcomes.lean).
Its successful case uses [accepted](../../verification/phase3/P3GeneralSpecProgram.lean)
to connect the static schedule, linked declarations, mandatory conditions
and observed behavior. Follow [meaning](../../verification/phase3/P3GeneralSpecComposition.lean)
into [Derivation](../../verification/phase3/P3GeneralSpecKernel.lean) for the
common rule on children. A rejection needs a violated condition. A gap
in a derivation alone establishes neither rejection nor divergence.

**Review boundary.** Inputs are abstract source constructs with original
declaration identities, lexical and typing information, target settings
and the specified behavior of native Odin operations. Static values,
effect traces and linked bodies must satisfy the corresponding judgments.
The review is manual. Typechecking and the small cases do not establish
that every concrete program has an interpretation, that every rule is
adequate or that the production compiler implements these definitions.
The score counts recorded definitions only. Reopen an entry if a rule
needs a new semantic choice. Keep raw source elaboration, command replay
and the compiler theorem separate from this count.

Run `python3 -m verification.phase3.source_progress` from the root to
reproduce the score. The check validates references and the history.
All work in this pass was local. Leave the Windows PC offline.

**Recent definitions**

- 2026-12-23 19:34 UTC. Linked the static schedule, active procedures, entry order, cleanup, diagnostics and observations in Specification. Reviewed constant provenance, switch exits, comprehension contents and return publication. All 26 specification modules typechecked, including 80 small checks in SpecCases.

- 2026-12-23 19:15 UTC. Lean checked the fixed principal clauses for structural operations, branches, calls, expressions, collections, interpolation, services and active alternatives. Each clause consumes the same typed immediate children. Retargeted host calls and contracts to one abstract project without the executable reader restriction. Nine tracker tests and file inventory passed.

- 2026-12-23 19:00 UTC. Lean checked the recursive derivation and fixed structural clauses for declarations, assignment, ordered evaluation, lexical cleanup, control and exits. Added the missing zero-result operand group and checked its distinction from value splicing. Composition is still open until its clauses are closed.

- 2026-12-23 18:51 UTC. Connected contract projections to actual activations and tracked displaced owners independently of descriptor lifetime. Lean accepted the new relations and the version and range cases.

- 2026-12-23 18:46 UTC. Derived storage obligations across instantiated layouts and connected ordinary selection to host execution, publication and retained effects. Lean accepted both modules and the distinguishing cases.

- 2026-12-23 18:39 UTC. Typechecked the common formation boundary. A vocabulary guard checks the exceptional index routes and all source rule identifiers. Cases check grouping and distinguish failure routes.

- 2026-12-23 18:36 UTC. Typechecked the selection rule and cases for false versus missing clauses. The new rule uses native operand conversions, with no input winner or rank. The nine tracker tests and file inventory passed.

- 2026-12-23 18:31 UTC. Typechecked the nine Spec modules. Checked sole and split assignments, discard positions through a yield, optional expression versus list defaults, and array membership context.

- 2026-12-23 18:27 UTC. Typechecked the operator, copy and consumer rules. Cases distinguish untyped power from machine and exact power, aggregate copies from direct copies and explicit from bare named returns.

- 2026-12-23 18:22 UTC. Typechecked the collection traversal and sorted copy rules with their distinguishing cases. The inherited private loop counter and native sorting schedule stay in Odin.

- 2026-12-23 18:16 UTC. Typechecked SpecPorts, SpecBindings, SpecDefaults and SpecCases. Linked declaration and return demands and inline default selection to the placed arguments.

**Tracker validation.** All 103 tests in the definition audit,
workbench, tracker and assertion hygiene suites passed at the reset.
This checks the accounting and existing controls. No Lean definition or
compiler behavior changed in this reset.

### Deferred source-reader checkpoint

The earlier work below is preserved for later correspondence work.
[Inline defaults](../../verification/phase3/P3GeneralSourceInline.lean)
distinguish omission from an override, including nil. Preliminary
checks reached a command result. Full reader replay was pending at
the reset. The specification only needs the declaration scope, capture
and argument-placement rules for this decision.

| Boundary | What follows from the source today | What keeps the row open |
| --- | --- | --- |
| Files and syntax | Effective reads, qualified, selected and wildcard imports, installed type queries, ordered files, selected Odin SDK bodies from concrete snapshots and the existing parser's trees | Full grammar, inactive imports, SDK aliases and all admitted profiles |
| Names and types | Package and local scopes, two phases of `when`, block-entry aliases, ordered procedure signatures, scalar defaults, overload groups in calls and callback positions, exact structural and nominal inputs, typed and inferred callback locals, read-only permissions on copied and returned callbacks, shared instance checks for calls and type queries, erased argument placement, exclusions by type shape, specialized generic inputs, scalar value parameters, indexed callback interfaces, callback tables in parameter lists, noncapturing procedure literals, marked type-only operands and anonymous multi-result rows, read-only callback checks through generic and grouped arguments, symbolic template headers, dependent result queries, record expansion, promoted fields, structural types and fixed capacities through inference | Complete type and layout rules, general overload ranking, general constraints, nested callback signatures and unused template checks |
| Expressions and bodies | Direct and variadic calls, known, constant and stored callbacks, recursion, fixed arrays, borrowed and allocated slice views, element places, scoped cleanup, dynamic integer arrays, array, slice, zipped row and interval loops, typed comprehensions and set operations, scoped shared tickets and guards, reachable graph copies, typed library hash inputs, slice worker launches and completions, positional parallel map including named results, scoped arena selection, reset and destruction under installed interfaces, local integer sequence construction, fixed-width and direct exact arithmetic, formatted text, string comparisons, default SDK output across Thor and Odin files, scalar switches, Boolean optional results, lexical cells, assignments, ordinary pointer and record values and deferred cleanup | Nonreturning switch arms, bare optional statements, general indirect effects and variadic dispatch, indirect replacement of pointer-bearing values, reference-bearing elements, keyed table storage, embedded numeric storage, general dynamic storage and ownership across calls |
| Mandatory checks | Active declarations, exact direct-call sites, result query shape, scalar and callback argument errors, local duplicate names, located immutable writes, address formation and read-only view errors in active bodies and demanded specializations, scalar `#assert`, original contract clauses, independently checked flat helper effects, slice permissions, body and caller checks for single-result or void procedures on integers, booleans and integer slices, procedure and file allocation policies with located call paths through known callback values, linked body agreement, row transfers and drains in direct callers | General nested owners, full callback, generic and aggregate contracts, general effects, diagnostic coverage and ordering |
| Initialization and compile-time work | Closed scalar constants, required and optional host work in file variables, ordered calls, indirect cycles and switches producing several variables, shared slots across hooks and main, scalar or fixed-array substitution inside procedures, staged scalar overload selection with prior work and guards across statements, and per-execution deadlines | Pending selections inside initializers, general constant contexts, general multi-value initialization, cyclic diagnostics, general SDK startup, owned results and complete rejection rules |
| Whole request | Shared selection, checks, scalar, fixed-array and plain record interfaces, instance-specific staged calls and a common command result for build, run and vet | All profiles, general aggregate observations and a complete `Flow.Source` without a fallback |

### Source interpretation evidence

**Reviewed together — result queries and dependent type parameters.**
The [shared decision](../../verification/phase3/P3GeneralSourceQueryDecision.lean)
relates the query to the actual selected application and its enclosing
type expression. Bad syntax, void results and duplicate field labels
reject the query. An error in the call keeps its own cause. Unavailable
source information stays open. The argument remains a static use without
scheduling execution. The [parser](../../verification/phase3/P3FrontendDeclarations.lean)
keeps the spread marker on its own call. An outer spread is invalid even
when an inner spread would be legal. Local Thor accepts the outer form.
See the [compiler discrepancy](../../verification/phase3/README.md#open-compiler-bug--outer-spread-in-a-type-query).

[Ordered signatures](../../verification/phase3/P3GeneralSourceOrdered.lean)
now use the same prior bindings for dormant headers, specialization and
diagnostics. Only omission reads the default's application. Supplying a
type checks the interface, including field order, and erases one slot.
In the [command checks](../../verification/phase3/P3GeneralSourceQueryDecisionCases.lean)
changing the first result's field name changes which second default
works. Interchanging them fails at the precise field. The checks keep a
missing binding distinct from that error. A finished trial determines
[the ordinary command](../../verification/phase3/P3GeneralSourceCommands.lean)
without a supplied continuation.

**Dependencies still open.** Provider lookup belongs to `+scope` and
`callback`, argument placement to `application`, ranking and constraints
to `specialization`, and operations on a result to their own rules. For
example the README's `first` already determines both result fields in
all three modes. [Checking its body](../../verification/phase3/P3GeneralSourceDependentRequestCases.lean)
still needs the inherited `compress_values` operation. Keep that request
open under `native` and `+bodies`. The field shape alone cannot admit it.

**Anonymous callees and tables.** The [parser](../../verification/phase3/P3FrontendDeclarations.lean)
uses the ordinary expression reader for previously unreadable argument
lists containing procedure bodies. Each replacement must match one
original call span exactly once. An [anonymous body](../../verification/phase3/P3GeneralSourceEntry.lean)
has a private source location without a file-level name. The
[review](../../verification/phase3/P3GeneralSourceReview.lean) requires its
actual checked routine even when only its result type is used. A
conflict between a scalar return expression and its declared output
identifies that expression. Unknown or unplaced operands stay open.
[Controls](../../verification/phase3/P3GeneralSourceLiteralCases.lean)
include a nonterminating callee, rejected return values, shadowing,
an inactive file branch and two calls in one type. The full replay
exposed a parser wrapper for comprehensions. It stays in the enclosing
scope even when it occurs inside a real procedure literal. Local static
choices and genuinely captured bindings still need their enclosing
environment before a literal can be checked there.

The [ordered parameter binding](../../verification/phase3/P3GeneralSourceOrdered.lean)
retains a callback table's declared element interface. Only indexing
makes the slot callable. Names from the initializer cannot replace the
names on the declared element. [Controls](../../verification/phase3/P3GeneralSourceTableParameterCases.lean)
check later arguments, result types, generic headers and ordinary
bodies. Fixed arrays have a static interface. Their by-value runtime
storage for callbacks remains open. An [expanded operand](../../verification/phase3/P3GeneralSourceCompounds.lean)
keeps its record or fixed-array order. A [zero-width expansion](../../verification/phase3/P3GeneralSourceRest.lean)
still has its original written position. Removing the zero slots for
placement and restoring that position preserves all occupied ports.
A void call remains an invalid input. The [controls](../../verification/phase3/P3GeneralSourceExpansionQueryCases.lean)
include generic, defaulted and named parameters, unknown operands,
invalid unpacking and repeated empty expansions. Queries on ordinary
result packs also use both result positions. The [production discrepancy](../../verification/phase3/README.md#open-compiler-bug--result-pack-in-a-type-query)
is separate from that source rule.

**Result queries in type positions.** The [source rules](../../verification/phase3/P3GeneralSourceTypes.lean)
distinguish the application's own syntax from a marker used inside it.
For example, `ti.result_type_of(plus(#run bottom()))` checks the
inner application and uses its result type, without calling either
procedure. Wrapping the entire call in the directive does not satisfy
the intrinsic's call requirement. A runtime variable cannot be an
input to a forced call. A conversion cannot serve as a procedure.

The [laws](../../verification/phase3/P3GeneralSourceQueryReading.lean)
connect a selected result list to its ordered fields, and those fields
to ordinary record storage when that representation exists. Removing
type-only uses from any position leaves the list of written host jobs
unchanged. Keeping those uses retains the implementations required for
checking. [Controls](../../verification/phase3/P3GeneralSourceQueryDirectiveCases.lean)
cover aliases, indexed callbacks, nested markers, constant and runtime
inputs, diagnostic spans, copies, writes and immutable fields. The
multi-result table example now reaches modeled build, run and vet.
The runtime slot for an actual indirect call still has a separate
representation limit. Pointer-bearing anonymous rows, full eligibility
checking of unevaluated helpers and some argument forms remain open.

**Compiler discrepancy.** On this Mac `thor check .` ran `halt()`
inside `ti.result_type_of(foo(#run halt()))`. The ordinary call and
`#runtime` controls both passed. See the [reproducer](../../verification/phase3/README.md#open-compiler-bug--execution-inside-a-type-query)
and the local `df-result-query.log`. The compiler was unchanged.

**Scalar parameters.** For `f :: proc($N:int,a:[N]int)->int`, first
associate operands with parameters. Convert the supplied constant to
`int` and bind it at the declaration of `N`. Read the array type, any
`where` predicates and the body under this binding. An immutable runtime
binding still supplies a slot. Only a constant supplies the value of
`N`. A normal value default cannot read a previous parameter, even
where the caller supplies an override. A type default can still ask
for an earlier callback's result. [Checks](../../verification/phase3/P3GeneralSourceValueParameterCases.lean)
cover those distinctions and refusal sites after named permutation.

**Identity and selection.** [ScalarInput.exactValue](../../verification/phase3/P3GeneralSourceRouting.lean)
shows that decoding a saved argument recovers its typed contents and
that the image carries no references. The key includes the declaration
site, type and value in parameter order. `f(42)`, `f(N=42)` and
`f(40+2)` share one instance of a single-parameter template.
The selector still counts the conversion cost of a constant even
though its runtime position disappears. On this Mac a literal `42`
prefers `$N:int` over `x:int`, but prefers `x:int` over `$N:u8`.
A typed `u8(42)` can select the latter. Reversing declaration order
must leave the result unchanged.

**Staged operands.** Let `pick` select a constant parameter `$N:int`
returning 1 or a runtime parameter `x:int` returning 2. The draft
had prematurely selected the second from the result type alone.
[Local checks](../../verification/phase3/P3GeneralSourceArgumentStageCases.lean)
now give `pick(#run pick(42))` the result 1. If `twice` is a closed
pure call, `pick(twice(21))` gives 1 normally and 2 in debug or
required-only mode. An ordinary closed procedure such as `plus(41)`
can give 2 normally and 1 in aggressive mode. The local rule associates
work with written operands even under named permutation. Only a
completed typed scalar supplies the constant. Keep references from an
erased argument and run constraints again at selection.
The [enclosing reader](../../verification/phase3/P3GeneralSourceArgumentFocus.lean)
retains the lexical environment, earlier siblings and branch guards.
It resumes a call using the caller instance, original span and written
argument positions. Recheck placement, conversions and constraints
with the completed operands. In the [command checks](../../verification/phase3/P3GeneralSourceArgumentCommandCases.lean),
the three jobs in `#run plus(2)`, `pick(twice(3))`, `#run plus(8)`
produce 3, 6 and 9 exactly once, in that order. Other checks distinguish
[guarded work](../../verification/phase3/P3GeneralSourceArgumentGuardCases.lean)
and [specializations](../../verification/phase3/P3GeneralSourceArgumentInstanceCases.lean).

**Finite derivations.** [ArgumentDepth.Derives](../../verification/phase3/P3GeneralSourceArgumentDepth.lean)
uses the original command and files. An input is covered exactly when some
finite depth makes all possible continuations for missing rules irrelevant.
Only the number of resumptions can vary. Lean checks that every completed answer persists, so any two
agree, including the effects and the distinction between rejection and
divergence. A decision for an admitted command is equivalent to an
ordinary finite trial at some depth. Equivalent build, run and vet inputs
share the assessment and retain their own settings. In the
[regression](../../verification/phase3/P3GeneralSourceArgumentDepthCases.lean),
two staged operands in seven instances need fourteen decisions. The
initial search runs out and a longer one succeeds. Exhaustion supplies
no verdict. This does not settle other outstanding source rules.

**Callback table queries.** A [query](../../verification/phase3/P3GeneralSourceIndexedQueryCases.lean)
on `[1]F{values}[index()](n=1)` uses the names declared by `F`, even
when the compatible procedure `values` has other parameter and result
names. Check the initializer, selector and actual without calling them.
Keep their static references, including forbidden uses. Check a constant
index under the file's bounds policy. Locate bad index and argument
types at the original operands. The extension above also covers ordinary
storage of named scalar results in a type position. General table
execution and some spread and structural call forms remain open.

**Two discrepancies to review.** The following observations from this
Mac are separate from the source definition. Preserve the distinctions
when assessing production correspondence.

* Under `--comptime=aggressive`, the local model predicts 1 for
  `pick(pick(#run pick(42)))`. The compiler returns 2. Both give 2 in
  ordinary and required-only modes. Check whether the middle grouped
  call qualifies for automatic execution after selection. The current
  mode permits some unresolved calls to stay at runtime.
* Give the constant overload a Boolean result and the runtime one an
  integer result. The [shared selection checks](../../verification/phase3/P3GeneralSourceValueParameterCases.lean)
  give `ti.result_type_of(pick(42))` the Boolean type in either
  declaration order. Local `thor check` could not resolve the signature
  with the constant overload first. Neither assuming an integer result
  nor running the operand during a type query would settle this.

**Specialized generics.** For `x:$S/[]$E`, retain the type of `x` as
`S` and project the element of its base slice as `E`. Check the whole
substituted constraint, including sizes and fixed components. A nested
constraint such as `[]$E/int` affects eligibility. A root constraint
also affects the score. Missing layout evidence stays open.
[Binder checks](../../verification/phase3/P3GeneralSourceOrdered.lean)
cover nested names, return types and unused declarations. The source
diagnostic points to the offending identifier.

**Typed and untyped arguments.** With `Id::distinct int`, compare
`x:$T` against `x:$S/Id`. Odin 8169255b9 selects the first for `1`
and the second for `int(1)`. An untyped constant contributes its
default type directly to the constraint. Comparing base types on
both sides here used to give the wrong winner. A projected component
already has a type. The [constant rules](../../verification/phase3/P3GeneralSourceConstants.lean)
now retain untyped string literals too. Local runs also distinguished
`"a"` from `string("a")` and a named constant from a variable.
A native comparison or negation supplies an untyped Boolean even
when evaluated at runtime. Carry that type information without
inventing a constant result. A query on `pick(side(&n)>0)` followed
by the call increments `n` once. The explicit conversion `bool(n)`
keeps its type even if it uses a comparison internally.

**Production comparison.** All 22 direct programs ran locally with
the expected selection. Of their 22 explicit type queries, 20 passed
`thor check`. The two disagreements also reproduced on `build`, `run`
and `vet`. Keep [both recorded](../../verification/phase3/README.md#open-compiler-bug--queries-on-overloaded-calls)
for production work. All 53 additional argument checks passed after
correcting the expected type of `false || bool(true)`. Its typed operand
fixes the type of the whole disjunction. The local evidence files are
`df-specialized-native.json` and `df-specialized-arguments.json` under
`dist/validation/phase3-proof-sheet`.

**Open coverage.** Distinct chains, maps and nested slices have
[header checks](../../verification/phase3/P3GeneralSourceSpecializedGroupCases.lean)
independent of whether the executable reader can store them. The
independent parser still needs to recognize parenthesized types and
explicit constrained `typeid` parameters. An unresolved pointer adaptation
still needs a native conversion rule.

**Overloads and erasure.** The [ordered reader](../../verification/phase3/P3GeneralSourceOrdered.lean)
separates a mismatch from an unknown result. For instance an integer
cannot supply the element type in `[]$T`. An unresolved record might
have a relevant layout. `projectionMissing` proves failure for all
layouts when the [shape rule](../../verification/phase3/P3GeneralSourceTypePatterns.lean)
excludes a path. The successful substitution still agrees with the
original field order. Scoring and activation now share the renumbering
of runtime arguments around erased inputs. `scoreOrder` checks the
shift of the native preference to a nonnegative cost. A plain unused
procedure may declare required type parameters and constant pure
callbacks. Its header still has to resolve.

**Two corrections to the source model.** The old reading accepted
`f(x=42,T=int)` for `f::proc($T:typeid,x:T)->T{return x}`. Thor and Odin
8169255b9 require the type positionally. Keep its internal binder,
expose no argument label and allow `f(int,x=42)`. The same placement
applies when a required type follows a value. A Thor dependent
default still admits an explicit named override such as `R=int`.
In an erased argument, `ti.result_type_of(inc(&n))` now uses the
actual visible writable slot for `n`. It checks the call without
incrementing `n`. The [controls](../../verification/phase3/P3GeneralSourcePatternGroupCases.lean)
also reverse the mutability of nested bindings. The inner one decides
permission. The Mac compiler agreed on the two shadowing cases.
The [reordered argument tests](../../verification/phase3/P3GeneralSourceQueryInstanceCases.lean)
still require a checked body for a call inside a positional type
argument, even if an earlier call requested the same specialization.

**Adverse controls.** Seven deliberate changes were detected. These
merged unknown and incompatible cases in either direction, ignored a
known conflict, reversed operand order during scoring, charged for a
runtime value instead of a type, allowed addresses without write
permission or restored the label on a required type. Separately,
`addressOrigin` failed to prove when a missing writable slot could be
filled in from a type alone.

**Open boundary.** For `pick::proc{left,right}` with
`left::proc(v:typeid)->int` and `right::proc($T:typeid)->bool`,
`pick(int)` selects the Boolean member in a direct call. In check,
build, run and vet the installed compiler accepts that call but rejects
`ti.result_type_of(pick(int))` as unresolved. Asking about `right(int)` directly
works in all four commands. The source rule derives the Boolean result
for both forms. It still lacks the general storage rule for the
runtime `typeid` member. Likewise, a query can resolve the element
type for `[][]$T` while execution with a nested slice variable remains
open. No compiler changes.

**Concrete and inferred members.** A [group](../../verification/phase3/P3GeneralSourceProbes.lean)
can retain concrete declarations and templates in declaration order.
A candidate uses the existing [signature rule](../../verification/phase3/P3GeneralSourceOrdered.lean)
at its defining site. A checked false constraint or missing required
argument rules it out. A missing constraint derivation leaves the result
open. A type-inferred member loses two points under the native rule.
With otherwise equal candidates, a concrete member needing one default
wins, two defaults tie and three lose. A query and an executable call
use the same comparison. Only the selected declaration contributes a
requested instance. The [controls](../../verification/phase3/P3GeneralSourceMixedGroupCases.lean)
cover order, defaults, type witnesses, result packs, repeated calls,
variadics, staging, constraints, aliases and inactive declarations.
Using the specialized rank, ignoring a false predicate, dropping an
unknown candidate or accepting unchecked headers failed 4, 4, 2 and 5
controls respectively. On this Mac, 15 direct calls and their query
counterparts agreed on acceptance or rejection in check, build, run
and vet. The rejection diagnostics can differ.

**Dormant procedures.** The [abstract fields](../../verification/phase3/P3GeneralSourceObligations.lean)
used for layout checks also support symbolic signatures of ordinary
unused templates with inferred parameters. An unknown result type
keeps this rule open. An unresolved name or immutable write inside
the body can remain dormant until a use requests the specialization.
The ordinary compiler confirmed this distinction. An active call or
query still requires the instance. Unused pure function templates,
defaults on erased inputs and annotated effect or transfer obligations
remain outside this rule.

**Variadic inference difference.** The [existing element rule](../../verification/phase3/P3GeneralSourceRestCases.lean)
allows an initial element to bind `T` in `first::proc(v:..$T)->T{return v[0]}`.
Thor and pinned Odin reject `first(42,1)` with a missing variadic input
diagnostic. Odin also rejects a pair of typed variables. A spread or a
named slice supplies the type successfully. Retained the source rule
and recorded the [difference](../../verification/phase3/README.md#open-difference-in-variadic-type-inference)
for a decision on inherited behavior. No compiler changes.

**Fixed and variadic overloads.** The [route](../../verification/phase3/P3GeneralSourceRest.lean)
already places arguments. Use its bundle to charge each result delivered
to a variadic input, including when one argument straddles the fixed
prefix. Count a spread once and a slice supplied by label as a fixed
input. The [score](../../verification/phase3/P3GeneralSourceProbes.lean)
uses the [resolved weights](../../verification/phase3/P3GeneralFoldRanks.lean).
For a distance up to ten, the loss on an element is the squared
distance plus the distance plus one. An empty rest costs 602 and an
omitted default costs one. The [58 controls](../../verification/phase3/P3GeneralSourceVariadicGroupCases.lean)
include ties, swapped declarations, packs, named arguments, omitted
values, side effects, queries and staged calls. Flattening the penalty,
charging a pack once, counting an empty rest as a default or swapping
spread and named slices failed 3, 1, 1 and 5 controls respectively.

On this Mac, with `single::proc(x:int)->int{return 42}`,
`many::proc(xs:..int)->bool{return true}` and `pick::proc{single,many}`,
the results for `pick()`, `pick(1)` and `pick(1,2)` agree in direct
calls and type queries. With `x:[]int`, both `pick(..x)` and
`pick(xs=x)` work directly but fail inside `ti.result_type_of`.
Checked all ten cases in check, build, run and vet. Keep both
[production discrepancies](../../verification/phase3/README.md#open-compiler-bug--queries-on-overloaded-calls)
separate from the common source meaning.

**Explicit scalar conversions.** In a group with an `i8` input and a
variadic `int` input, `pick(1)` and `pick(i8(1))` can choose different
members. Resolve the callee before treating the syntax as a
[conversion](../../verification/phase3/P3GeneralSourceConstants.lean).
Use representability for source constants, the scalar operation for
runtime values and the same destination type for a query. The
[47 controls](../../verification/phase3/P3GeneralSourceScalarConversionCases.lean)
include aliases, shadowing, effects, nested casts, overflow and a
runtime parameter evaluated under `#run`. Wrapping constant inputs
and moving the error from the operand to the call failed 8 and 6
controls respectively. General conversions and diagnostics for
unsupported types still need review.

**Overload selection with typed arguments.** The [selection rule](../../verification/phase3/P3GeneralSourceProbes.lean)
routes each concrete candidate before comparing it. It
checks each argument against the whole group of slots it fills. An
impossible port disqualifies that member. A conversion with an unknown
cost can be ignored only if a checked alternative strictly beats its
lower bound. A potential tie keeps the result open. A contextual big
number showed why constructing a literal at a known destination does
not by itself establish an overload rank. Native identity may also
survive erasure of permissions nested inside a container or callback.

A [named procedure argument](../../verification/phase3/P3GeneralSourceChoose.lean)
can now supply its own signature to an overloaded receiver. A runtime
value takes precedence. The rule never guesses a type for nil or
picks a member of a second group based on an assumed winner. The
[57 controls](../../verification/phase3/P3GeneralSourceGroupPortCases.lean)
include nominal aliases, structural identities, multiple results, named
arguments, default penalties and supplied callback types. Dropping
unresolved nominal alternatives broke three controls, ranking
untyped big-number construction as a scalar broke two, omitting
default penalties broke three and losing the procedure value broke
seven. General conversions, nested groups, full layout coverage and
the correctness of native cost bounds remain open.

The Mac compiler accepted four inferred bindings and ran them with
the expected values. Replacing inference with the [equivalent type
queries](../../verification/phase3/README.md#open-compiler-bug--queries-on-overloaded-calls)
failed in check, build, run and vet. The examples distinguish a
callback parameter, a multi-result argument, a literal that fits
only one integer type and a defaulted parameter. Preserve these
discrepancies for the implementation stage. No compiler change here.

**Read-only callbacks at generic ports.** The old interpretation
could obtain no answer for a fixed reader in a direct generic call.
The [port rule](../../verification/phase3/P3GeneralSourcePorts.lean)
uses the receiving callback type after named placement and removal of
erased arguments. A unique group member has the same obligations as
a directly named provider. A returned value or variable can rely only
on its own interface. The [specialization](../../verification/phase3/P3GeneralSourceSpecialize.lean)
can hold a runtime interface without fixing a declaration. A
parameter read keeps its own binding, including through parentheses
and static choices. This fixes a false admission where a hoisted
result query used the target of a specialization to strengthen a
plain callback parameter to `#ro`. A file type, a local type and a
dormant header retain the conversion without executing the caller.

The Mac `thor` command agrees on the simple direct, mutable,
immutable and returned cases. It accepts a writer in a group even
though it rejects the same writer directly in all four commands.
See the [reproducer](../../verification/phase3/README.md#open-compiler-bug--read-only-callback-in-a-procedure-group).
An explicit `#ro` argument to a nested generic result query also
exposed [a compiler diagnostic](../../verification/phase3/README.md#open-compiler-bug--type-parameter-inside-a-return-query) about the callee's type binder. Keep
the implementation separate from the source rules. No compiler
changes in this pass.

**A type-only use can demand a body.** The old model admitted
`x: ti.result_type_of(id(42)) = 0` without checking any body for
`id :: proc(x: $T) -> T { return false }`. In a file-level alias
it could instead get stuck even with the correct identity body.
The [checking graph](../../verification/phase3/P3GeneralSourceInstances.lean)
now includes these requests. The [selection rule](../../verification/phase3/P3GeneralSourceDispatch.lean)
requires an actual derived body with the same head and substitution.
A recursive identity that never returns can still supply a type. Its
caller executes zero calls. Inability to derive a body alone is
insufficient for a rejection diagnostic.

[Ordered specialization](../../verification/phase3/P3GeneralSourceOrdered.lean)
keeps source references and callback conversions from parameter
groups, named results, selected constraints and inferred defaults.
An explicit type argument can itself contain a query. Its checks
belong to that use even if the callee already has an instance.
Overriding a default still requires compatible results. It skips
selecting the nested application, while independent declaration
checks such as `@(unused)` and a fixed conversion to `#ro` remain.
A later use of the same specialization may need the default after all.

The [new controls](../../verification/phase3/P3GeneralSourceQueryInstanceCases.lean)
include aliases at both scopes, imported declarations, repeated
instances in both orders, earlier results, source positions and
ordinary build, run and vet. Three independent changes in temporary
copies each broke seven controls. They removed requests at declaration
sites, obligations on erased type operands and fixed-port checks in
unselected defaults, respectively.

Local Mac comparisons confirmed the invalid identity body, a valid
recursive query, and the distinction between an overridden application
and an independent declaration check. One discrepancy merits later
compiler review. Inside a dependent default, the Mac checker rejects
`g(use(empty(), put) when false else 1)` for passing a writer
to a read-only port, even when the default is overridden. Both
`thor check` and `thor build` accept a reader in the same
position. Keep the usual compile-time branch rule in the source
interpretation. Only the active arm contributes that conversion.
No compiler code changed.

For the next check, add an unrelated first argument `x:$T` to
`use::proc(a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}`.
With `a:=[42]`, compare `v:=use(1,a[:],peek)` and
`v:ti.result_type_of(use(1,a[:],peek))=1` to the same uses of
`put`. The Mac checker accepts both with the inferred reader, locates
the writer at both actuals and the current model leaves all four
unanswered. The receiver itself is now generic. Existing controls
cover a generic procedure whose header uses a concrete receiver.

**Binding a query in a declaration.** A previous signature reading
could accept the wrong program. With `seed :: 1` at file scope,
`f :: proc(seed: bool, v: ti.result_type_of(inc(seed)))` could
select the global integer even though `inc` requires an integer and
the actual parameter is Boolean. The
[formation rule](../../verification/phase3/P3GeneralSourceFormation.lean)
reads one field group, then introduces its names together. Earlier
parameters are available to later groups and named results. A nested
callback signature introduces a fresh value scope. The same lookup
now determines the argument to blame.

A [hoisted alias](../../verification/phase3/P3GeneralSourceLocal.lean)
sees the block's constants and its enclosing scope at entry. A local
variable in the same list does not supply a type. Move the alias
into a child block and that variable is now in the enclosing scope.
An inline annotation sees the ordinary statement cursor. This
distinction also fixes forward use of `A :: N` when a same-block
variable shadows a package constant `N`. Three ordinary Mac runs
checked the values, including the array length derived from `N`.
A Thor call head shadowed between block entry and the written alias
still needs agreement from the two name lookups.

The [static pass](../../verification/phase3/P3GeneralSourceReview.lean)
keeps references and permission changes from ordinary headers and
aliases even when no code calls them. It uses the existing provider
obligations and the existing limit on propagation. The
[controls](../../verification/phase3/P3GeneralSourceHeaderCases.lean)
include forward uses, overload results with different names, nil
values, returned callbacks, original error locations, and shadowing
at both levels. The storage representation of a procedure value
that itself accepts callbacks remains partial. In temporary copies,
dropping previous field bindings failed 40 of the 100 header controls.
Skipping declaration permission checks failed 15. Neither change
was kept.

**Mac comparison for declarations.** On 21 small programs the
ordinary `thor check` and `thor vet` commands agreed on acceptance.
The formal source request agreed on 18, left one open (an undeclared
value in a nested signature), and differed on two. Keep these cases
for production correspondence.

* For `get :: proc() -> proc(x: int) -> int` returning a procedure,
  `R :: ti.result_type_of(get()(x=1))` at file scope required a runtime
  context on the Mac. The same query in a procedure result type worked.
  The [query rule](../parallel-mapping-2026-11.md) needs only the interface.
* With `use` requiring a read-only callback and `put` a proven writer,
  `R :: ti.result_type_of(use(read=put,a=empty())) when false else int`
  was rejected for the discarded callback on the Mac. The check on
  `when false { R :: ti.result_type_of(use(read=put,a=empty())) }`
  succeeded. The model checks only the selected static branch in both.
  An ordinary runtime branch still requires checking both sides.

**Checking an unevaluated call.** For a query in a local variable
type, [examination](../../verification/phase3/P3GeneralSourceBindings.lean)
can use the ordinary resolved operand and check its inputs at their
written positions. It keeps the selected outputs and source
obligations. A static reference to an unused declaration still
counts. An unchanged read-only callback interface needs no new
permission. A weaker interface still requires evidence at a fixed
provider. The [shape check](../../verification/phase3/P3GeneralSourceQueryFaults.lean)
cannot treat that difference alone as a type mismatch.

[Erasure and controls](../../verification/phase3/P3GeneralSourceExaminedCases.lean)
compare the same lexical continuation with and without query evidence.
Removing that evidence changes only the occurrences available to static
checks. The routine's executable uses, targets and activation are
unchanged. Controls include a nil target, a diverging producer, a
mutation in an argument, allocation policy, aliases, typed arrays,
named arguments and failures under runtime and compile-time branches.
The local annotation controls complement the declaration checks above.
General type declarations, default expressions and arbitrary result
layouts still need their own connection to the common rule.

**Compiler diagnostic discrepancy with a wrong label.** On this Mac both
`thor check` and `thor vet` agreed with the model's accept or reject
decision in 29 local query comparisons. For this call, both blamed the
valid reader `peek` for a missing read-only guarantee. The wrong label
is `value`. Using `a` instead passes. Swapping the argument order or
removing the query wrapper still gives the misleading error in check.
The source interpretation classifies the unresolved routing as
`call-query`. There is no evidence of a forbidden write.

```thor
import ti "thor:intrinsics"
peek :: proc(a: []int) -> int { return a[0] }
use :: proc(a: []int, read: proc(#ro a: []int) -> int) -> int { return read(a) }
main :: proc() {
    a := [42]
    v: ti.result_type_of(use(value=a[:], read=peek)) = 42
}
```

**Read-only callback transfers.** The [operand rule](../../verification/phase3/P3GeneralSourceOperands.lean)
keeps the original result types and evaluates each producer once. A
value conversion compares matching positions. A direct permission
transfer implies `ParameterUse.Forwards`. An unmet obligation identifies
a specific input where the receiver requires read-only access and the
offered interface lacks it. [Bindings](../../verification/phase3/P3GeneralSourceBindings.lean)
can trace a fixed local alias to its defining procedure for an independent
body check. Mutable slots and computed results are limited to their
declared interfaces. A failed conversion now points to the actual
value and its origin. The [view check](../../verification/phase3/P3GeneralSourceViewAccess.lean)
preserves possible returned aliases through a read-only input. An
unrelated writer with the right shape cannot invalidate that input's
promise. [Controls](../../verification/phase3/P3GeneralSourcePortCases.lean)
cover shadowing, discards, parallel assignment, direct and named
arguments, ordinary and named results, indirect execution, changed
source types and the location of the failed conversion.

**Open compiler discrepancy with multiple results.** On this Mac,
`thor check` and `thor vet` accepted the assignment to `f` below. They
rejected the corresponding single-result `f = pick()` when `pick`
returned only the unqualified callback. The [documented contract](../attributes-and-directives.md#dir-ro)
requires the same guarantee in either position. The source model
rejects both assignments at `pick()`. The test only inspected the
commands' decisions. It did not invoke the returned callback.

```thor
peek :: proc(a: []int) -> int { return a[0] }
put :: proc(a: []int) -> int { a[0] = 1; return a[0] }
pick :: proc() -> (int, proc(a: []int) -> int) { return 42, put }
main :: proc() {
    n := 0
    f: proc(#ro a: []int) -> int = peek
    n, f = pick()
}
```

**Explicit callback permissions.** The [storage rule](../../verification/phase3/P3GeneralSourceArrayStorage.lean)
distinguishes representation from permission. Only immediate input
modes may differ when checking shape. Nested types, ABI, purity
direction and result types still have to agree. A variable copy
satisfies `ParameterUse.Forwards`. At a fixed declaration a `#ro` input
must survive the [body check](../../verification/phase3/P3GeneralSourceViewAccess.lean),
even when there is no invocation. A write, a release demand or an explicit
`#mut` input cannot establish that promise. A view returned from the
protected port retains the restriction. This is a local check on the
action and view facts. It does not prove that the facts describe every
possible body. [Controls](../../verification/phase3/P3GeneralSourcePortCases.lean)
cover direct, aliased and transitive writes, mixed modes, query labels,
a nil query target and reordered actuals. An ordinary variable without
the read-only promise cannot be upgraded through a copy. See the
transfer rule above for the located error.

**Open compiler discrepancy with named arguments.** With the following
procedure and locals, the regular Mac `thor check` and `thor vet`
rejected `f(b[:],v)` but accepted `f(src=b[:],dst=v)` and
`f(dst=v,src=b[:])`. The direct `transfer(y=v,x=b[:])` was rejected.
The formal rule uses the receiving interface for every spelling. All
four pass the locked view to the write port and must be rejected.
Reversing which argument receives the view is valid.

```thor
transfer :: proc(x: []int, y: []int) -> int { y[0] = x[0]; return y[0] }
main :: proc() {
    a := [42]
    v :> a[:]
    b := [0]
    f: proc(#ro src: []int, #mut dst: []int) -> int = transfer
    n := f(dst=v, src=b[:])
}
```

**Callback identity at a use.** [Provider flow](../../verification/phase3/P3GeneralSourceProviders.lean)
combines the same resolved actions that describe lexical scope, stores
and exits. A callback value is known only when incoming paths agree on
its declaration identity. Copy from the pre-store environment. A return
leaves the normal continuation and still reaches registered cleanup.
Unwind the rest of a block before checking its delayed task. Mask loop
writes before the first guard. An address exposed to other code cannot
justify an exact local binding. Missing action evidence leaves mutable
identities unknown. These rules supply facts to checks without changing
the order or number of reads in the program.

[Allocation](../../verification/phase3/P3GeneralSourceObligations.lean)
uses the selected body at a known call. Another procedure of the same
type no longer prevents checking this case. When the target is unknown, the
call alone establishes neither a promise nor an allocation charge. [Slice access](../../verification/phase3/P3GeneralSourceViewAccess.lean)
has a different rule. A mutable callback accepting an ordinary slice
requires a writable argument, even when its current target reads only.
An immutable binding to a known reader admits the locked view. The
[controls](../../verification/phase3/P3GeneralSourceProviderCases.lean)
cover copies, swaps, shadowing, reassignment, arm agreement, early exits,
loops, cleanup order, permissions and the allocation path in build,
run and vet. The small Lean lemmas check site agreement, the join,
continuation and unwind equations. They do not prove correspondence
with the compiler.

**Open compiler discrepancy on this Mac.** A deferred call to a local
slot runs its final target. A control with two printing procedures and
`f:=a; defer f(); f=b` printed the second procedure's value. Both `thor check` and
`thor vet` accepted the following allocation promise.

```thor
inc :: proc(x: int) -> int { return x+1 }
other :: proc(x: int) -> int { a ~:= make([]int, 2); return x }
@(no_alloc) use :: proc(flag: bool) -> int {
    f := inc
    defer f(41)
    f = other
    return 42
}
main :: proc() { n := use(false) }
```

Only `other` allocates. Swapping the targets led both commands to
reject at the allocation in `other`. The source rule follows when the
call runs, including the reverse order of multiple defers. The production
checker is unchanged. Keep this as a correspondence regression.

**Stored callbacks.** The [source rule](../../verification/phase3/P3GeneralSourceChoose.lean)
uses a declaration or the initializer to establish a local interface,
including its parameter names and defaults. Copying a callback reads the
value. Calling it samples the target once before evaluating the arguments.
The selected body runs after named placement. A checked `fn` traps at
a nil invocation. An ordinary `proc` retains the callability obligation.
A type-only query does neither. Reassignment cannot recover purity or
make a slot eligible as the callee of an explicit `#run`. A returned
callback keeps the declared result interface even when deriving the
arguments' types again would require executing the call.

The [102 new controls](../../verification/phase3/P3GeneralSourceStoredCases.lean)
include discarded results, swaps, shadowing, a delayed read, nil guards,
returned values, compile-time eligibility, grouped providers and a
target expression that changes the same array as two named arguments.
The first reading admitted an unrepresented set result. Restrict the
cell and indirect call to the same represented signatures. The existing
set control now stays open. Another check showed that an unrelated
allocator with a compatible signature could incorrectly supply an
`@(no_alloc)` error. A potential edge cannot by itself justify a
diagnosis. Check direct write evidence separately and retain real
provider reads for `@(unused)`, including inside choices. When only the
approximation fails, leave the decision open.

The regular Mac command agreed on the sampled call order, default,
label, choice, nil and return cases. It refused explicit `#run` on both
a stored `fn` and a stored `proc`. The compiler can distinguish a known
safe assignment from an allocating one in the simple `@(no_alloc)`
example. The provider flow above now distinguishes both cases.
Other open cases include generic runtime receivers, callback tables, more general
signatures, captures and full rejection locations. No compiler change
or production correspondence is claimed.

**Callback providers and receiving types.** An argument such as
`pick :: proc{integer,boolean}` needs a target signature. The
[matching rule](../../verification/phase3/P3GeneralSourceProbes.lean)
requires exactly one compatible declaration. Infer surrounding types
first. A bare `f:$F` does not select a group member on its own.
A `fn` can be viewed as a `proc`. The resulting value cannot recover
the pure contract, even when the original target is still known. The rule
keeps nested types, modes and calling convention unchanged. Lean checks
that accepted conversions satisfy `Signature.Accepts`. The receiver
controls the names in its interface. The selected declaration supplies
the executable body. [Checking](../../verification/phase3/P3GeneralSourceChecks.lean)
requires an ordinary receiver body or a checked application. An
unsolved body cannot be published as an alias. The source graph can analyze
the same receiver with several providers. This does not imply that
the production compiler must generate multiple copies of its code.

An earlier interpretation treated a runtime callback as a direct
compile-time call because specialization knew its provider. The
[host rule](../../verification/phase3/P3GeneralSourceDemand.lean)
now keeps those facts separate. A known pure argument may enter an
enclosing `#run apply(41,inc)`. A parameter `f:fn(int)->int` is still
a runtime value inside its receiver. A constant parameter
`$f:fn(int)->int` can supply `#run f(41)`. It consumes a source
position and has a checked read, with no runtime slot. The
[controls](../../verification/phase3/P3GeneralSourceCallbackCases.lean)
also cover aliases, forwarded and reordered arguments, type queries,
purity loss, erasure and diagnostic sites. Unresolved
group members, general callback defaults and some failure locations remain open.

**Observed differences on the Mac.** Given `integer::proc(x:int)->int`
and `f:proc(z:int)->int`, the ordinary body takes `f(z=41)` and
rejects `f(x=41)`. A dependent default `ti.result_type_of(f(z=1))`
instead fails with the regular `thor check`, while `f(x=1)` works.
This also occurs with a group containing the integer procedure and
a Boolean procedure. Positional `f(1)` works. These three
outcomes repeat with the direct provider, the group, and the group
with an explicit result type. A named argument inside
`#run f(z=41)` with a typed constant callback can also be checked
against the provider's name. Keep the receiving signature for the
formal rule in all three contexts. A generic forwarding call through
`f:$F` also produced a mapping callback inference diagnostic on this
Mac where writing `f:fn(z:T)->T` succeeded. These are observations
for production correspondence. The source specification does not
invoke Thor or assume the current diagnostics are authoritative.

**Result queries and overloads.** The [common rule](../../verification/phase3/P3GeneralSourceProbes.lean)
requires a single syntactic call after removing grouping parentheses.
A static choice that merely produces the same type no longer counts
as a call. A concrete group routes the written arguments against each
header and checks viability before comparing the conversion costs.
The [execution rule](../../verification/phase3/P3GeneralSourceChoose.lean)
uses the identical selection. With the same supplied type information,
the selected result list and nested callback interface agree. The
[query rule](../../verification/phase3/P3GeneralSourceQueryFaults.lean)
covers arbitrary selected result lists with consistent callback metadata.
The list must be nonempty and its derived field names distinct.
It also distinguishes a diagnosed conflict at the argument or query
from a missing rule. Neither a callee body nor an argument runs to
obtain these types. See the [group controls](../../verification/phase3/P3GeneralSourceGroupCases.lean)
and [location checks](../../verification/phase3/P3GeneralSourceProbeRunCases.lean).
This leaves mixed generic and variadic groups, general callback
selection, unsupported operand forms and diagnostic contexts open.
A selected overload returning a callback keeps that callback's
parameter and result names even when the alternative callback has
the same underlying type. The conditional result theorem alone
does not close the source row. Two temporary changes to the rule
confirmed that the controls distinguish ignoring the cost of a
defaulted parameter and accepting a non-call as the query operand.

**Syntax to review.** Ordinary queries and dependent defaults use
the same call shape, even for an explicit type override. The outer
marker in `ti.result_type_of(..plus(1))` is different from expanding
arguments within `plus`. The Mac checker accepts it and the reference
leaves it open. The documented single-call syntax does not specify
what the outer expansion would do.

**Open compiler discrepancy — omitted arguments.** On the Mac,
`pick :: proc{integer, boolean}` with `integer :: proc(x:int,b:=2)->int`
and `boolean :: proc(x:int)->bool` selects the Boolean result for
`pick(1)`. The installed command accepts that call as a Boolean and
accepts `ti.result_type_of(pick(3,4))` as an integer. It rejects
`ti.result_type_of(pick(3))` as unresolved in check, build, run and
vet. Reordering members does not fix it. Keep the [specified behavior](../../runtime/intrinsics/README.md)
and the `longer` controls above. Investigate the compiler's
[query resolution](../../rust/src/resultlower.rs) during production
correspondence. No compiler change in this step.

**Grouped results and string lifetime.** A runtime switch providing
several file variables has one producer. Any live projection reaches
it, and reading two projections cannot repeat its effects. A static
`#switch` exposes the selected list before ordinary initialization,
so an unused expression in that list may stay unevaluated. Keep
discarded positions during type checking. The
[result controls](../../verification/phase3/P3GeneralSourceResultGroups.lean)
distinguish the two cases with a trace, dependencies, a call returning
a pair, indexed arrays, named globals, hidden writes and a finalizer.
Local runs with only the second result read produced the traces 12 and
2 respectively. An unrelated ordinary computation in the same file
preceded the shared runtime result. A computation reading one of its
projections ran afterward.

Reading the length of a global string alone masked a model error.
Loading was retiring the literal bytes before running the entry point.
The [loading transition](../../verification/phase3/P3GeneralSourceData.lean)
now keeps the static images through init, main, fini and slot retirement.
The source operator rule uses the existing byte comparisons, including
equal lengths with different bytes. The tests read two images and a
copied header after an intervening update. These repairs affect the
specification only.

**Separate implementation finding.** The local compiler aborted while
processing a file-scope runtime switch with a direct reference to its
own result. The negative control keeps this out of successful execution.
A missing source derivation supplies no diagnosis. Leave the precise
cycle rejection, compiler repair and correspondence check open.

**Global rejection and dependency cycles.** [Early checks](../../verification/phase3/P3GeneralSourceReview.lean)
cover syntactically mismatched declaration widths, including unselected
branches, before host jobs. After selection, [initializer checks](../../verification/phase3/P3GeneralSourceStartupFaults.lean)
locate direct copy cycles by resolved identity, retained calls requiring
context, incompatible primitive values and ordinary discarded result
counts. Calls eligible for staging are distinct from retained calls.
Unsettled inputs still leave the interpretation open.

The queue now distinguishes direct dependencies from reads through
procedure bodies. A direct cycle blocks execution. For a cycle through
calls, select the slot with fewest pending dependencies and break ties
in source order. All slots already exist, so a later slot can read as
zero. The retained set is exactly the dependency closure of the live
roots when the queue succeeds. The [command controls](../../verification/phase3/P3GeneralSourceInitializationCases.lean)
check both directions of the order, additional dependencies, live effects,
source spans and diagnostic order. The Mac comparison included two-
and three-slot cycles, branches, ignored variables and debug mode.

**Executable initializers.** The [startup rule](../../verification/phase3/P3GeneralSourceData.lean)
allocates the slots, takes dependencies through resolved calls and
selects the earliest ready slot after each step. Only the variables
reached from init, main or fini and their dependencies evaluate live
initializers. Source checks still cover unused declarations. An indirect
read of the slot under initialization can see its zero value. Direct
self-reference cannot use this rule. A variable copy observes writes
at its place in the order, including writes before the first hook.

The [file computation rule](../../verification/phase3/P3GeneralSourceInitializers.lean)
distinguishes required constants from optional jobs in file variables.
A forced job can share an expression with a slot read. Binding replay
now accounts for an uninitialized variable's type even when there
is no value expression. [Routine jobs](../../verification/phase3/P3GeneralSourceJobs.lean)
reuse the ordinary receipts. Helpers depending on package storage
cannot run on a second, empty set of slots. The [command reader](../../verification/phase3/P3GeneralSourceCompiled.lean)
uses the resulting machine and interface, including on the vet path.
The finite witness still has the same unbounded interpretation through
`Compile.fromBytes`. This does not prove a production command verdict.

[Source controls](../../verification/phase3/P3GeneralSourceStartupCases.lean)
include altered observations, calls across packages, shadowing, mixed
host and runtime work, unused targets and equal source spellings at
distinct sites. Twelve matching examples ran locally in ordinary and
debug modes. One had a pending earlier initializer depending on a later
slot through a helper. It produced `134 13 1 134`. Processing the whole
ready layer together would instead have produced `143 143 1 14`.
The Mac also confirmed the distinction between a folded pure call and
a debug call requiring Odin context. Unmodeled refusals remain open.

**File selection and package data.** The formal reader could accept an
import in a false `when` and run a provider's initialization. The
[placement check](../../verification/phase3/P3GeneralSourceWhen.lean)
now examines selected pages before resolving static conditions. It
points to the alias or quoted path. Whole files excluded by suffix or
build tag contribute nothing. Local `thor check` confirmed the distinction.
A failed parse or unresolved package may still occur before this rule.

[Initial data](../../verification/phase3/P3GeneralSourceData.lean) derives
each active storage slot from its original binder. Closed scalar, text
and fixed-array data can depend on later variables, including a sibling
of the same declaration. Stored values cannot decide a static condition.
Initialization precedes the hooks. The [controls](../../verification/phase3/P3GeneralSourceDataCases.lean)
follow the same cell through both names of an import, calls, recursion,
defer and finalization. A local two-package `thor run` printed `2 7 7`.
The copy saw the two initial ones, then both names saw the hook writes.
The original direct runtime witness remains available alongside the
composed command path above. Unresolved data still has no answer.

**SDK bodies and ownership.** [Snapshot assembly](../../verification/phase3/P3GeneralSourceSDK.lean)
now follows reached ordinary Odin packages from the effective installation.
The previous command model used the abstract interface even with different
bytes for the same name. The selected body now participates in the existing
package graph, calls, staging, effects and observations. The [origin proof](../../verification/phase3/P3GeneralSourceSDKOrigin.lean)
recovers the original file reply or exact SDK entry and parsed page.
Missing and ambiguous dependencies stay open. An empty tree still assumes
the earlier service interface. This does not certify a whole Odin SDK.

Local `thor check` controls held a read promise constant and varied a
helper. The compiler accepted a Thor reader. It rejected a write and a
release. Moving the helper to an Odin file left the checker unable to
establish the promise, even for a scalar helper. The [scope rule](../../verification/phase3/P3GeneralSourceContractScope.lean)
now distinguishes a usable execution body from the evidence required for
a contract. The model withholds acceptance on this unsupported native
boundary. It does not yet derive every conservative refusal. [Flat
inference](../../verification/phase3/P3GeneralSourceContracts.lean) checks
the original Thor body against the complete proposed interface. Assigning
to blanks retains effects. The [controls](../../verification/phase3/P3GeneralSourceSDKCases.lean)
include changed bodies, target selection, overrides, aliases, caller
propagation and the boundary where storage stops crossing a signature.

**Console I/O across calls.** A local comparison found that the formal
reader left a direct `#run fmt.print` open and could execute the same
operation through a helper. The ordinary Thor command rejected both.
[Purity and host eligibility](../../verification/phase3/P3GeneralSourceReview.lean)
now share the resolved effect site. Use the selected call graph for
input expressions and callees. Keep a direct output request under its
original guard, without making up a body. Retain the external binding
read when resolving a file initializer. A selected external declaration
has no local body dependency. A local replacement still does.

[Demand](../../verification/phase3/P3GeneralSourceDemand.lean) proves
that a recorded console effect excludes host execution in every mode.
An explicit request fails at the output operation. An optional one
stays at runtime. The proof presumes the effect has been found. It does
not imply completeness of effect discovery. Controls include suppressed
branches, runtime guards, nested calls, a generic, defer, pure functions,
`#runtime` priority and a user-defined `println`. Nine local Thor programs agreed across checked, assertion-free and
optimized unchecked runs (27 checks). Other native effects, general
callbacks and dynamic writer selection still need review.

**Empty output.** The old [join rule](../../verification/phase3/P3GeneralRendered.lean)
allocated a zero-length block. The default runtime returns a nil header.
The ordinary Thor command confirmed this for empty literals, empty
fields and helper results in all three configurations. Direct Odin
checks also confirmed the helper result.
Combine the rendered bytes first. If there are none, return the empty
header without acquiring an owner. Keep all field effects. Padding can
turn an empty field into an owned result. This repairs the formal rule
and its expectation for scoped cleanup. Static obligations stay intact.

**Formatting and native calls.** The [source rule](../../verification/phase3/P3GeneralSourceFormats.lean)
matches the resolved service. Bind the actuals before evaluating their
packs in source order. The [output rule](../../verification/phase3/P3GeneralSourcePrinting.lean)
separates the accepted count from the delivered bytes. With complete
underlying writes, a flush delivers the full sequence. Without a final
flush, the SDK can discard a pending suffix. The selector on the
implicit context is shared with arena reading. A custom allocator
still needs its own effects. [Controls](../../verification/phase3/P3GeneralSourceFormatCases.lean)
cover both streams, label order, UTF-8, buffer boundaries, conditional
delivery, helpers and replacement declarations. Direct Odin controls
confirmed the accepted counts and all 7,190 output bytes in the boundary
probe, plus eight explicit allocator calls, in checked, assertion-free
and optimized unchecked configurations.

The first missing premise for the installed helpers is interpreting
the runtime package during discovery. The explicit interface test
checks the caller only. The reviewed SDK snapshot and absence of
formatter or stream replacement are separate requirements for
no-allocation checks. Leave those checks open without that evidence.
Partial output, caller-owned buffers, registered providers and
nonambient allocator selection still need source connections.

**Conservative allocation checks.** [Policy](../../verification/phase3/P3GeneralPolicy.lean)
separates known allocation, a potentially allocating operation forbidden
by the contract, and a gap in the reader. Only the first two can start
a diagnostic path. The [source check](../../verification/phase3/P3GeneralSourceObligations.lean)
walks inline layouts for logical numbers, stops at headers for ordinary
copies, and includes backing storage for pure returns and host result
materialization. It excludes the host job's internal work. Releasing
storage can invoke a user allocator. [Controls](../../verification/phase3/P3GeneralSourceEffectCases.lean)
distinguish release from copying a header, numeric declarations and
discarded values, nested records, multi-result jobs and calls between
procedures. The same rule handles build, run and vet.

An annotated template cannot rely on the observed instantiations.
Read its ports with abstract type identities and retain explicitly
typed locals at their original lexical scopes. Static selection removes
inactive locals. Runtime alternatives still count. An element read can require a
copy through the original formal or a slice alias even when a header
copy and a length read are free. A template without
a selected body can still fail at the interface. A clean interface alone
does not certify that body. Arbitrary inferred operations in generic
bodies, uninstantiated bodies, indirect calls and SDK effects remain open.

**Allocation policy.** The formal reader accepted `make` under
`#+vet no_alloc` because it lost the tag between file selection and
declaration checking. [The declaration rule](../../verification/phase3/P3GeneralSourceChecks.lean)
now carries the originating tag to each procedure in that file. A
procedure attribute still has its own location. The [effect graph](../../verification/phase3/P3GeneralSourceObligations.lean)
distinguishes a forced scalar host computation from a runtime use of
the same helper. Definite allocation demands produce a diagnostic
linked to the policy and each intervening call. A cycle or an opaque
operation by itself cannot supply this evidence.

[Command controls](../../verification/phase3/P3GeneralSourceEffectCases.lean)
cover repeated and combined tags, CRLF and UTF-8 offsets, an imported
helper, an unrelated declaration, inactive code, deferred and recursive
calls, mixed host and runtime use, and disabled assertions. The source
model changed here. The deployed compiler already has a file policy.
Global initializers, abstract generic bodies and the distinction between
conservative policy rejections and unsupported operations still need
general rules.

**Write permissions.** [The source rule](../../verification/phase3/P3GeneralSourceViewAccess.lean)
now distinguishes requesting write permission at a call from exercising it
in the body. The former model left valid `fn(#mut x:[]int)` readers open
because it counted a caller requirement as a write in a protected body.
A mutable caller can now pass an input. A protected actual still fails,
as does writing through the borrowed input. [Worker checks](../../verification/phase3/P3GeneralSourceWorkCases.lean)
share the requirement. The formal model changed here. The earlier copy
review already covered this distinction in Thor.

[Address checks](../../verification/phase3/P3GeneralSourceBodies.lean)
use the selected static expression and the identity of the frozen slot.
[Source controls](../../verification/phase3/P3GeneralSourceWriteCases.lean)
check exact UTF-8 ranges for the use and the source of the restriction,
including named arguments, expanded results, generic calls, fixed
record fields, reference loops and deferred operations. Concrete
non-slice annotations identify the parameter and its type. A missing
type, unknown binding or failed closure alone supplies no refusal.
General callback substitution, nested references, ownership and
precedence among simultaneous failures remain open.

**Assignment refusals.** Previously an assignment to a `:>` local
could fail elaboration with no source decision. [The binding rule](../../verification/phase3/P3GeneralSourceBodies.lean)
retains immutable slot identities in the lexical environment. [Assignment](../../verification/phase3/P3GeneralSourceAssignment.lean)
follows the selected destination through records, inline arrays and slice
views. It reports the written span and the original slot. A different
mutable alias still has its own rights. [Generic calls](../../verification/phase3/P3GeneralSourceInstances.lean)
can now propagate a diagnostic from the actual specialization. A finite
search that runs out of steps produces no diagnosis. Lean checks that a
reported failure occurs at a requested instance and that no longer sweep
can succeed from that state. [Command cases](../../verification/phase3/P3GeneralSourceWriteCases.lean)
cover UTF-8 spans, groups, active branches, shadowing, defer, imports,
nested generic calls and host evaluation. The address rule above extends
this reading. General provenance and unused generic bodies remain open.

**Shared command result.** [The command relation](../../verification/phase3/P3GeneralSourceCommands.lean)
connects the original request to the decision and the selected options.
It distinguishes missing cases, divergence and a completed answer. For
an accepted machine, build, run and vet share the public interface and
the same execution and memory observations. [Controls](../../verification/phase3/P3GeneralSourceCommandCases.lean)
exercise those connections and retain the open cases. Proving total
coverage and matching the shipped implementation are separate tasks.

**Timed execution and recursion.** [The command rule](../../verification/phase3/P3GeneralSourceCompiled.lean)
applies the [duration](../../verification/phase3/P3GeneralSourceDeadline.lean)
when a job is reached. A supported command without jobs ignores the
clock. The fixed platform records how far each helper has progressed
by the deadline poll. This observation cannot supply a job result.
[The timing proof](../../verification/phase3/P3GeneralSourceTiming.lean)
shows that the only changed answer is failure at the first expired
source site. A bounded test can still be inconclusive. Actual elapsed
time, cache service and matching Rust's poll events to these observations
belong to production correspondence. The original timed build now
delivers both jobs on the test platform.

[Controls](../../verification/phase3/P3GeneralSourceTimingCases.lean)
also exposed an earlier false negative. A recursive body could wait
for the result of its own automatic call. The old check observed
only that a short trial had no result. [Readiness](../../verification/phase3/P3GeneralSourceReadiness.lean)
now permits ordinary execution through pending optional calls in the
same cycle. Direct and mutual terminating examples finish, and a
timed endless helper fails at its request. Explicit cyclic requests
still need a rule. The amended gap witness uses object output, which
requires different entry selection from executable commands.

**Initial coverage audit.** [The audit](../../verification/phase3/P3GeneralSourceAudit.lean)
shows when changing the rule supplied for missing cases can change the
meaning of an admitted command. It follows only the continuations reached
by actual host replies. A completed answer has a finite discovery and
execution witness. Exhausting a trial budget alone settles nothing. A
host computation that continues forever has no answer. The ordinary and
staged rules agree under their shared profile when no earlier static job
is needed and the ordinary rule has a result.

[Controls](../../verification/phase3/P3GeneralSourceAuditCases.lean)
follow two nested jobs under build, run and vet. Before the timing change the build with
`--run-timeout=0.5` passed admission but lacked a source answer.
The controls retain the original input to check the repair. The audit
tests missing branches in the source plan. It does not establish that
all completed answers are faithful or that all subsequent runtime
operations are defined.

**Library value hashing.** The [reader](../../verification/phase3/P3GeneralSourceHashRead.lean)
resolves the installed call and evaluates the value and seed in written
order. [Schema checking](../../verification/phase3/P3GeneralSourceHashLayout.lean)
precedes [logical traversal](../../verification/phase3/P3GeneralSourceHashContent.lean).
[Checks](../../verification/phase3/P3GeneralSourceHashCases.lean) cover
shared siblings, cycles, maps and sets, address identity, padding, signed
zero, subranges and capacity. Explicit FNV64a reaches a digest. XXH64 and
the default XXH3_64 reach named native requests with exact input bytes
and seed. Native results, runtime selector expressions, additional type
layouts, precise diagnostic paths and general caller delivery remain open.

**Parallel map.** [Reading a call](../../verification/phase3/P3GeneralSourcePMapRead.lean)
retains argument order and resolves the actual procedure body. The
[shape rule](../../verification/phase3/P3GeneralSourcePMapShape.lean)
agrees with the existing result compatibility rule. A unary procedure
takes a whole job. Other fixed signatures can take its fields.
[The work team](../../verification/phase3/P3GeneralSourcePMapTeam.lean)
runs the ordinary callback on the shared heap with a common activation
serial. Missing work descriptors, tasks and individual threads each
take their own fallback. A result becomes available only at the join.
[Source checks](../../verification/phase3/P3GeneralSourcePMapCases.lean)
distinguish callback write order from output order and include traps,
action callbacks and inferred or renamed result records. General
specialization, runtime target selection, defaulted or variadic inputs,
zero-width jobs, additional layouts, allocator contexts and delivery
through ordinary callers remain open.

**Graph copying and release.** The [call rule](../../verification/phase3/P3GeneralSourceObjectRead.lean)
uses the installed graph or basic declaration and the evaluated pointer.
The [schema](../../verification/phase3/P3GeneralSourceObjects.lean) follows
all types before the [live traversal](../../verification/phase3/P3GeneralSourceObjectScan.lean)
follows references. The [overlap rule](../../verification/phase3/P3GeneralSourceObjectRegions.lean)
preserves identity and relative offsets within one destination. The
[copy rule](../../verification/phase3/P3GeneralSourceObjectCopy.lean)
allocates before linking and discovers current owners again on release.
[Call controls](../../verification/phase3/P3GeneralSourceObjectCases.lean)
cover all three command contexts, cycles and shared snapshots.
[View controls](../../verification/phase3/P3GeneralSourceObjectViewCases.lean)
check partial overlaps, empty boundaries, dynamic capacity, rollback and
partial release. These use default allocator layouts on naturally aligned
storage. Map cells and rehashing, active variants, distinct and packed
layouts, resource identities, allocator selection and ordinary result
delivery remain open. Whole-command execution still needs to consume the result.

**Scoped arenas.** The [reader](../../verification/phase3/P3GeneralSourceArenaRead.lean)
distinguishes installed factory calls, explicit names and changes to
the ambient allocator. The [scope rules](../../verification/phase3/P3GeneralSourceArenaScope.lean)
capture the context at defer registration and restore it on normal and
early exits. An active `when` arm shares the enclosing scope. A nested
block introduces a new one. The [allocation rules](../../verification/phase3/P3GeneralSourceArenaState.lean)
remember who paid for each management record. Proved that reset retires
aliases to its own blocks and preserves unrelated live generations.
An outstanding child prevents a successful reset of its paying parent.

[Controls](../../verification/phase3/P3GeneralSourceArenaCases.lean) check
both stages of initialization failure, reset before destruction, reuse,
nested creation and sibling allocation. This covers constant integer
slice sizes with selected allocators under the installed interface.
General allocation sites, allocator propagation through calls, capture
and escape checks and command integration remain open.

**Workers.** [Selection](../../verification/phase3/P3GeneralSourceWorkRead.lean)
checks the actual installed binding, associates labels and inspects the
reachable callback graph. The [scope](../../verification/phase3/P3GeneralSourceWorkScope.lean)
preserves shallow job aliases, waits at scope exit and binds the owner
returned by a join. The [scheduler](../../verification/phase3/P3GeneralSourceWorkLanes.lean)
steps the original callback bodies on a common heap. Inline fallback
retains the completion obligation. Allocation failure traps.

The [interval judgment](../../verification/phase3/P3WorkerLoans.lean)
now allows an empty half-open range inside a nonempty one. Proved the
criterion equivalent to disjoint element sets for all ordered endpoints.
[Admission](../../verification/phase3/P3GeneralSourceWorkReview.lean)
uses the heap after argument evaluation, including field paths and their
original epochs. Its reservation agrees with the scheduler for an admitted
single slice backed by a matching current ticket. The [controls](../../verification/phase3/P3GeneralSourceWorkCases.lean)
exercise ordinary and named calls, disjoint and overlapping borrows, failed
starts, moved aliases, repeated joins and empty work. The executable client
covers straight-line slice submissions under an installed interface. Nested
jobs, aggregate scheduling, channel operations, nonlocal handle storage and
the whole command judgment remain open.

**Shared handles.** The [reader](../../verification/phase3/P3GeneralSourceShareRead.lean)
requires the selected package member and keeps lexical locations. The
[call rules](../../verification/phase3/P3GeneralSourceShareInvoke.lean)
evaluate arguments in written order before placing named arguments.
Two calls with the same names in different orders can fail at different
sites. The [block rules](../../verification/phase3/P3GeneralSourceShareScope.lean)
delay both reads and writes for a defer. Assignment copies the same
ticket. Retaining it can create a separate one.

The [typed pools](../../verification/phase3/P3GeneralSourceShareState.lean)
keep a value alive through the last guard, including any private child
ticket. The [proofs](../../verification/phase3/P3GeneralSourceShareReview.lean)
connect access and denied upgrades to arbitrary tracked histories.
The [controls](../../verification/phase3/P3GeneralSourceShareCases.lean)
also distinguish a failed clone before replacement from a failed release
after publication. Freeing a nil snapshot does nothing. Copying from
a nil pointer traps. The checked client uses an installed interface
premise. General graph layout, capacity decisions, cross-procedure
handle storage and ordinary command integration remain open.

**Collections.** The [source operands](../../verification/phase3/P3GeneralSourceGatherScope.lean)
use ordinary expression and loop judgments. The source sees the outer
scope. Filters, keys and values see the loop bindings. A comprehension
saves both bounds once. Corrected a specification gap where empty
constant ranges inherited an ordinary loop rejection. Integer division
and remainder now share one selection rule across queries, expressions
and compound assignments. The [visit rule](../../verification/phase3/P3GeneralSourceGatherRun.lean)
keeps the evaluation order and distinguishes live loads from snapshots.

The [entry rule](../../verification/phase3/P3GeneralSourceGatherEntries.lean)
requires complete key/value pairs even when one binder is blank.
A constant annotation constrains the final extent after filtering and
flattening. The [set rules](../../verification/phase3/P3GeneralSourceSets.lean)
distinguish a shallow key copy, an equal key with different backing,
a writable update and a new table. The [ordinary command cases](../../verification/phase3/P3GeneralSourceGatherCommandCases.lean)
exercise [local integer sequences](../../verification/phase3/P3GeneralSourceGatherSequence.lean)
under successful allocation. [Binding cases](../../verification/phase3/P3GeneralSourceGatherCases.lean)
and [set cases](../../verification/phase3/P3GeneralSourceSetCases.lean)
check selected forms. The general rules still require actual native
entries, key comparison and storage transitions. Constant eligibility,
reference-bearing layouts, indirect operations, anonymous table cleanup
and allocation failure remain open at the source boundary.

**Container ownership.** [Body obligations](../../verification/phase3/P3GeneralSourceContainer.lean)
come from the active signature, written contract and actual procedure
body. The destination must hold the transferred type. Fixed-capacity
dynamic arrays now retain their capacity during type construction and
inference. The [caller rules](../../verification/phase3/P3GeneralSourceContainerCalls.lean)
reuse the existing path walk for integer rows, including guarded appends,
attempted replacement of an occupied slot and deferred cleanup. A drain
releases the rows while the table survives. Releasing the table later
preserves the information needed to recognize a stale alias.

[Agreement](../../verification/phase3/P3GeneralSourceContainerReview.lean)
links the selected helpers to the row rules. [Controls](../../verification/phase3/P3GeneralSourceContainerCallCases.lean)
exercise both outcomes of growth, inline capacity, file visibility,
transfer and cleanup errors. A definite error can explain an unresolved
build, run or vet result. Clean ownership checks alone cannot admit a
program. General nested execution, aggregate paths and indirect calls
remain open.

**Body and caller contracts.** [Ownership actions](../../verification/phase3/P3GeneralSourceActions.lean)
come from the operands, call choices and lexical slots of each source
routine. [Review](../../verification/phase3/P3GeneralSourceContracts.lean)
uses these actions and the actual clauses in one table keyed by the
full procedure instance. It covers direct calls, reordered arguments,
aliases, views, conditional moves, scoped and deferred releases and
loops with stable ownership. [Agreement](../../verification/phase3/P3GeneralSourceContractReview.lean)
shows that successful review checks every active instance, including
uncalled bodies, and preserves explicit promises through inference.
[Command cases](../../verification/phase3/P3GeneralSourceContractRunCases.lean)
exercise build, run, vet and imports, including exact error and related
locations. An unsupported effect, uninstantiated annotated template or
missing body projection leaves the result open.

**Contract formation.** The [written rule](../../verification/phase3/P3GeneralSourceWritten.lean)
ties clauses to an active declaration. Specializations keep the original
sites and resolve names, paths and guards against their own signatures.
[Controls](../../verification/phase3/P3GeneralSourceWrittenCases.lean)
include mixed attribute groups, inactive members, duplicates, a wrong
parameter and positive and negative result guards. A direct slice input
keeps its actual binder in the resolved read demand. Formation states the
obligation. Unproved effects still prevent admission.

**Formatting calls.** [Provider selection](../../verification/phase3/P3GeneralSourceFormats.lean)
uses the resolved external declaration. A project implementation,
including one in the installed directory or a replacement collection,
uses ordinary call semantics. A helper matches the value and width to
their original expression sites. [Delivery](../../verification/phase3/P3GeneralSourcePrinting.lean)
evaluates the written arguments once in order, then formats the captured
values. It reuses the string, temporary cleanup and owner rules. The tests
check a later argument that releases the earlier string before the read.
A nonempty result has a separate lifetime from its input. Plain quoted and raw
strings use the existing literal decoder.

**Native boundary.** The [mixed-source controls](../../verification/phase3/P3GeneralSourceFormatCases.lean)
derive both writes from a Thor file calling an Odin file in the same
request. The Odin routine prints `42` and LF and returns a count of three
bytes, which the Thor caller interpolates. This reaches the same program
for build, run and vet. The standard output and error calls take packs of
integers, booleans and strings with named `sep` and `flush` options.
Service calls need a context even when no
ordinary call edge is present. The separate `thor:format` tests cover the
caller under the native interface, including the README example. Ordinary
discovery still needs to establish that interface for the installed source
and its dependencies. Missing files stay open. The SDK projection does
not establish wildcard completeness, native failures, nonambient allocator
behavior, caller buffers or user formatters.

**Variadic calls.** [The source rule](../../verification/phase3/P3GeneralSourceRest.lean)
uses the existing variadic projection to place original operand groups.
One group can cross the fixed/rest boundary. The declaration keeps
`..T` distinct from `[]T` in callback types and specialization keys.
The same placement feeds type queries, generic inference and
[execution](../../verification/phase3/P3GeneralSourceArguments.lean).
A named slice and a spread preserve storage identity. A temporary pack
of inline elements gets private storage until the callee finishes its
defers. A returned alias or a callee trying to free that storage keeps
the derivation open. The [controls](../../verification/phase3/P3GeneralSourceRestCases.lean)
also check omitted arguments, later named options, early and runtime
results, evaluation order and exact placement of the spread marker.
The receiver of a dynamic append could previously supply that marker
in place of the source. Fixed and zipped lengths could ignore it.
Full element layouts and overload resolution remain open.

**Formatted strings.** [Field binding](../../verification/phase3/P3GeneralSourceInterpolation.lean)
relates the token's grammar to the typed operands at the same byte
positions. The ordinary expression rules supply the field terms. An
exact read precedes a width effect, and each field renders before
later expressions. The [lifetime rule](../../verification/phase3/P3GeneralSourceOperands.lean)
keeps evaluated anonymous arguments alive across nested calls until
expression exit. Selected arms record headers, unselected arms never
produce a payload, and manual strings stay with the program. Named
owners use normal local storage and scoped or manual cleanup.
[Controls](../../verification/phase3/P3GeneralSourceInterpolationCases.lean)
compare payload bytes, variable widths, order, fault kinds and
releases. They include a deliberately escaped temporary, ordinary
factory results, a staged consumer and build, run and vet. Other
conversion providers, full expression and type coverage, helper
selection and general ownership checks remain open.

**Package openings.** The [catalog](../../verification/phase3/P3GeneralSourceCatalog.lean)
now gets an implicit qualifier from the import path. For example, a
directory named `calc` declaring `package numbers` is reached as `calc`.
Lookup still uses the physical provider's token. The
[opening rule](../../verification/phase3/P3GeneralSourceOpenings.lean)
shares the active export table, static decisions and file scope with
ordinary lookup. It reports a definite missing, private or conflicting
selection at the original token even when unused. An incomplete SDK
table cannot justify a missing-export error. The
[command rule](../../verification/phase3/P3GeneralSourceCompiled.lean)
carries a definite import failure to the original request's result
before running initializers. The [source controls](../../verification/phase3/P3GeneralSourceImportCases.lean)
cover shadowing, directory and alias differences, conditional exports,
repeated providers, the original mutable slot, re-export attempts, byte
positions, installed and rebound collections and all three commands.

A conflict involving one name used to block unrelated conditions,
including `when true`. [Selection](../../verification/phase3/P3GeneralCatalog.lean)
can now request just one spelling if the whole scope failed. It retains
duplicates of that spelling. This also fixes a separate error in which
a qualified or selected constant could silently take the first of two
active exports. A partial wildcard remains unknown. Final acceptance
still checks every scope. A direct selection and a package qualifier
can share a spelling. Local compiler probes chose the direct member,
even for a following field access. The language rule leaves this unclear.
Initialization and mutation of a shared global slot also remain open.

**Zipped views.** [Column binding](../../verification/phase3/P3GeneralSourceColumns.lean)
follows the declaration across files and aliases. A rebound collection
can supply an ordinary procedure with the same name. The actual operands
run once, in written order, before borrowing the shortest prefix from
each column. Length counts elements using each field's own width.
Projection keeps the selected field's original offset, write permission
and lifetime. Direct field updates reach the column. A copied row reads
its values at that instant. A [loop](../../verification/phase3/P3GeneralSourceArrayIteration.lean)
loads each row when visited. [Controls](../../verification/phase3/P3GeneralSourceColumnCases.lean)
exercise the command paths with small installed and rebound sources.
Explicit row types, promoted fields, whole-view reassignment, escaping
views, reference iteration and full library coverage remain open.

**Exact numbers.** [Source operands](../../verification/phase3/P3GeneralSourceOperands.lean)
use the ordinary binding decision and the same operation at a type query,
constant evaluation or runtime call. Retain a rational interpretation of
untyped division until the enclosing context is known. The direct value
rules reuse the existing number primitives. A name owns its private header,
while an argument can borrow a value. Retire a result's backing after
capturing its exact value. Reject an unavailable cleanup proof in a pure
body by leaving the interpretation open. The
[controls](../../verification/phase3/P3GeneralSourceExactCases.lean) cover
written operand order, storage, replacements, conversions, host results,
scope and dynamic traps. Explicit cleanup proofs for general pure bodies,
deferred replacement of named numeric results, text constructors, embedded
numbers, configured digit limits and rejection coverage remain open.

**Discrepancy to revisit in production correspondence.** The
[specified rational context](../arbitrary-precision.md#runtime-operator-details-stage-three)
gives `7/12` for both `x: Rational = 1/3 + 0.25` and
`x := Rational(1/3 + 0.25)`. The ordinary Mac command on December 22
accepted the typed binding and `Rational(1,3) + 0.25`, and both compared
equal to `Rational(7,12)`. It rejected the constructor containing the
mixed expression as a floating-point input. Keep the source rule and
its control independent of that implementation result.

**Source input.** [Raw.read](../../verification/phase3/P3GeneralSourceInput.lean)
retains the nested trees from the original file bytes. Projecting the
packets gives exactly `Syntax.Project` on prepared requests. Projecting
the files gives `FileRules.pages` in order. [Selection](../../verification/phase3/P3GeneralSourceSelection.lean)
proves that accepted pages came from the effective world, discovery
finished, and ordinary commands with the same source key agree. Both
modules passed strict Lean checking. The equivalence is relative to the
existing parser. It does not prove grammar completeness.

**Binding.** [Declaration extraction](../../verification/phase3/P3GeneralSourceDeclarations.lean)
and [package lookup](../../verification/phase3/P3GeneralSourceCatalog.lean)
derive the original names, slots, import providers, visibility and guard
paths. The [local cursor](../../verification/phase3/P3GeneralSourceCursor.lean)
and [lookup](../../verification/phase3/P3GeneralSourceLookup.lean) derive
frames from the file and child path. The first tests exercise the same
imported declaration through different callers, parallel initializers,
named results, defer, local constants, range binders and the two scopes
of a local `when`. The basic lookup takes static answers. Lookup is partial,
including in type scopes. It does not authorize captures or resolve all
overloads. A successful lookup is a candidate for the subsequent checks.

**Composition.** [Assembly](../../verification/phase3/P3GeneralSourceAssembly.lean)
derives the operation dictionary from local equations and a positioned
tree. Lean proves existence and uniqueness of the resulting meaning
and the converse for supplied dictionaries. Every child needs a rule,
including skipped arms. [Stored names](../../verification/phase3/P3GeneralSourceAccess.lean)
connect lexical selection to the location in a live activation. This
still requires typed forms and their constructor equations.

**Calls and entry.** [Calls](../../verification/phase3/P3GeneralSourceCalls.lean)
use one form per specialization. The activation theorem applies to every
argument list that the header binds. Missing and duplicate keys never
link. [Entry selection](../../verification/phase3/P3GeneralSourceEntry.lean)
recovers the initializer by name slot and distinguishes `fn` from `proc`
using the original token. [Program](../../verification/phase3/P3GeneralSourceProgram.lean)
proves that equivalent ordinary commands select the same catalog and
executable entry for the same guard answers. This is the call to main,
with initialization, finalization and whole-graph admission still separate.
The reader handles parallel scalar declarations but did not parse a pair
of procedure literals in a single declaration during the local checks.

**Static selection.** [Immediate children and name expansion](../../verification/phase3/P3GeneralSourceStructure.lean)
feed [untyped constant expressions](../../verification/phase3/P3GeneralSourceConstants.lean).
For supported package conditions [selectMain](../../verification/phase3/P3GeneralSourceWhen.lean)
now starts from the effective world without supplied answers. Each
reached guard must have an earlier derivation and the same name bindings
in the final scope. Reversing file order, nested inactive conditions,
shadowing, cycles and runtime values are exercised in local checks.
[Local selection](../../verification/phase3/P3GeneralSourceLocal.lean)
derives the two local answers in separate passes. The [lexical path](../../verification/phase3/P3GeneralSourcePath.lean)
carries the resulting constants into nested blocks and calls. Typed
constants, generic substitutions and host calls still need rules.

**Types.** [Fields](../../verification/phase3/P3GeneralSourceFields.lean)
and [signatures](../../verification/phase3/P3GeneralSourceTypes.lean)
derive ordinary parameter and result groups, slice permissions, named
and unnamed outputs, nested procedure types and structural collection
types. Aliases follow source identities. Record pointers can refer to a
nominal identity without expanding its layout. Unrecognized directives
require further elaboration. A header alone never establishes a valid body.

**Record members and promotion.** [Declared members](../../verification/phase3/P3GeneralSourceMembers.lean)
give a path of field identities. Only direct fields occupy space and
contribute positional arguments. [Lexical openings](../../verification/phase3/P3GeneralSourcePromotion.lean)
check all names, including unused ones. An opened name denotes the
receiver at the time of use. [Selection](../../verification/phase3/P3GeneralSourceArraySurface.lean)
preserves the original binding for every successful path and gives the
same type as the static query. The same rule feeds both read and write
positions, including inside a generic body. Local checks with the
ordinary Thor command agreed on the order of writes to overlapping
direct and promoted fields, reassigning a receiver and shadowing it.
The [Lean cases](../../verification/phase3/P3GeneralSourceMemberCases.lean)
also exercise public layouts and the ordinary build, run and vet requests.
[Addresses](../../verification/phase3/P3GeneralSourceAddress.lean)
carry the object, generation and field offset without the owner's right
to release storage. The same value and place rules now serve explicit
dereferences and implicit steps in a promoted path. A pointer can be
rebound while a field name remains open. Looking up the field after
the rebind follows the new target, even at deferred execution. Native
runs of eleven small Thor procedures agreed on the resulting values.

The [address cases](../../verification/phase3/P3GeneralSourceAddressCases.lean)
found an omission in the formal source interpretation. Direct returns
previously sent only slices and dynamic arrays to the lifetime check.
They now carry pointer and pointer-bearing record origins by result
position too. Local addresses returned directly or through helpers no
longer earn a successful interpretation. A missing interpretation still
does not identify a particular diagnostic. Returning a borrowed argument
to its caller or copying out a scalar can succeed.

[File permissions](../../verification/phase3/P3GeneralSourceFeatures.lean)
are shared by parameter types, openings and lifecycle checks. An explicit
negative mention prevents automatic enablement. Explicit positive and
negative terms on one line combine before the file joins separate
lines. [Controls](../../verification/phase3/P3GeneralSourceFeatureCases.lean)
cover disallowed unused callback signatures, imported native defaults,
source locations, selected declarations and comments. A command-line
`-feature:...` option can no longer grant permission in the formal
reader. The local command reports it as unknown.

[Declaration modifiers](../../verification/phase3/P3FrontendDeclarations.lean)
retain previously accepted parses and account for each restored modifier
by its first binder. The [body](../../verification/phase3/P3GeneralSourceBodies.lean)
checks the initializer first. An inferred group opens just its first
receiver. Statements, parameters and declarations then share a single
whole-frame check. Known conflicts reach [review](../../verification/phase3/P3GeneralSourceReview.lean)
at the opening or the conflicting binder. Unsupported readings stay
unresolved. [Controls](../../verification/phase3/P3GeneralSourceUsingCases.lean)
include nested errors, local static branches, a disabled feature, a
multibyte prefix and the location of the modifier in an invalid initializer.

[Namespace openings](../../verification/phase3/P3GeneralSourceOpeningCases.lean)
resolve each operand in order. Opening the same package twice reuses
the original exports. Two variables of the same type still have
different storage and cannot introduce overlapping names in one scope.
[A small array](../../verification/phase3/P3GeneralSourceCoordCases.lean)
introduces two spellings per coordinate, such as `x` and `r`. Both
select the same ordinal. Anonymous embedded fields retain distinct
storage and expose only their members. A fixed-array view now carries
the enclosing record's lifetime. A by-value copy of that array carries
its bytes. Eighteen local Thor runs agreed on the coordinate results.

This still leaves bit fields, enum namespaces, receivers supplied by
other language families and general diagnostics. The grammar has no
reading for some control initializers with a bare compound literal.
Shared gaps include general layouts, indirect replacement of
reference-bearing contents, nil behavior and rejection of invalid
lifetimes. Keep promotion at level 2 until these boundaries are covered.

**Open comparison for constant record fields.** In the formal rule, a
literal record of known scalars can supply a known field to a host
call. For `Q :: struct {x:int,flag:bool}` and
`inc :: proc(n:int)->int {return n+1}`, the ordinary compiler accepts
`X :: Q{x=41}.x` but `thor check` rejects `#run inc(Q{x=41}.x)` as a
runtime argument. Passing the known record itself to a procedure that
reads the field succeeds. Keep this distinction visible for the later
compiler comparison. The rule still rejects a read through a mutable
runtime binding at this boundary.

**Specialization in type queries.** [Parameter patterns](../../verification/phase3/P3GeneralSourceTypePatterns.lean)
use the existing structural type projections. [Ordered inputs](../../verification/phase3/P3GeneralSourceOrdered.lean)
place arguments by the declared names before inferring any types. Only
earlier parameters contribute to a dependent result query. The actual
callback supplies its result labels and defaults when inferred directly.
An explicitly declared callback type supplies its own labels. An
explicit result choice can rename multiple fields while preserving their
number, order and types. Type and integer membership within constraints
read the same bindings. [Record fields](../../verification/phase3/P3GeneralSourceCompounds.lean)
use the defining file even when the type is imported. Nested braces
receive their type from the enclosing expression.

The [source cases](../../verification/phase3/P3GeneralSourceDependentCases.lean)
include the README's callback over an expanded job, conflicting repeated
witnesses, aliases, nominal types and two dependent slots. The
[request checks](../../verification/phase3/P3GeneralSourceDependentRequestCases.lean)
use actual file replies for lexical shadowing, cross-file names, explicit
choices and build, run and vet inputs. The tests distinguish a successful
type query from a checked executable. The general resolved default calculus
has more constructors than the surface language. Local checks with the
installed Thor command confirmed the restriction on ordinary type defaults.
Bare `$R:typeid=T`, `$R:typeid=int` and `$R:typeid=[]T` fail even when an
explicit argument would fill the slot. Keep them outside the successful
source rule. The checker accepted the README example and renamed outputs,
and rejected a mismatch in field types.

**Open correspondence question.** This header yields `int` under the
ordered source rule. The installed `thor check .` fails at the call
with an expected procedure type for `type_proc_return_type`.

```thor
package main
import ti "thor:intrinsics"
one :: proc(x: int) -> int { return x }
choose :: proc(x: $T, cb: $F,
    $A: typeid = ti.result_type_of(cb(x)),
    $B: typeid = ti.result_type_of(cb(A{})),
) -> B { return {} }
main :: proc() { _ = choose(1, one) }
```

The failure persists if the second query repeats `cb(x)`. Keeping
only the first query and returning type `A` succeeds. Explicitly
supplying both types also failed with a constant type diagnostic.
The source controls check the inferred header, including mismatches
and forward references. The empty aggregate result here and the cause
of the compiler discrepancy remain open.

**Executable specialization.** [Application](../../verification/phase3/P3GeneralSourceSpecialize.lean)
uses the same placed arguments and selected header as a query, then drops
type positions. [Known callbacks](../../verification/phase3/P3GeneralSourceChoose.lean)
keep their destination and the interface visible at the use site. When
a typed parameter renames an input and passes the callback to a second
generic, only the visible name works. Local checks with the installed
compiler confirmed that distinction. Reconstructing names directly from
the final target lost the renaming in the first source rule.

[Graph construction](../../verification/phase3/P3GeneralSourceInstances.lean)
expands requests from checked bodies. Repeated calls and recursion can
reuse an instance. A changed substitution or callback requires its own
body. Lean checks that successful expansions agree at all greater depths,
each added body comes from a declaration and each requested specialization
has the right key, bindings and signature. The executable reader can stop
short for polymorphic recursion. An incomplete expansion gives no answer.
The [public interface](../../verification/phase3/P3GeneralSourceInterface.lean)
now describes checked templates at declaration level. Instantiation
order cannot change the header, argument labels, permission tokens or
constraints. An unchecked template still leaves the command open.
Overloads, stored and computed targets, nested callback interfaces
and captures still need work.

**One rule for source bodies.** [Dispatch](../../verification/phase3/P3GeneralSourceDispatch.lean)
connects a completed specialization graph of any finite depth to
selection in a prepared table. Reordering packages and substituting
earlier host results preserve the selected declaration, signature and
body form. A call to a selected generic instance with the correct number
of arguments has a defined local meaning. The theorem covers calls
inside helpers and callback bodies just as it covers calls from main.
It requires a formed graph. It does not prove coverage of the parser or
completeness of the bounded command reader.

**Slice operations.** [Controls](../../verification/phase3/P3GeneralSourceServiceCases.lean)
use ordinary source procedures for reduction, mapping into fresh and
existing storage, filtering and ordering. A callback that writes a
later element changes the next visit. A short-circuit inside the
callee cannot skip an earlier argument effect. Rebinding the collection
to a changed body changes the result. These are small source packages.
Full `thor:basic` still requires the SDK, variadic conversion, allocator
policies, and the original sort and shrink paths. Derive each from
its own source or specified native operation.

[Graph controls](../../verification/phase3/P3GeneralSourceInstanceCases.lean)
include a forced key collision and incomplete expansions. The
[command controls](../../verification/phase3/P3GeneralSourceInstanceRunCases.lean)
compare host calls at one written site across different callbacks. The
[receipt table](../../verification/phase3/P3GeneralSourceDemand.lean)
now distinguishes the enclosing instance as well as the site. File
initializers keep the checked helper identities with the computed value.
The installed type query remains a binding dependency for shadow checks
without requiring a runtime body. Ordinary providers still need one.
Passing an unused-marked procedure now counts as a read at the written
argument even if the callee ignores it. A statically removed branch
does not contribute a read. The installed compiler agreed on both cases.
A private template with no checked instance remains unresolved. Checking
the header of an unused template still matters. Local compiler trials
accepted an uninstantiated body with an unknown name and rejected
an unknown type in its signature.

**Direct calls.** [Source operands](../../verification/phase3/P3GeneralSourceDirect.lean)
use the existing argument placement and evaluation rules. Evaluate
written expressions once in source order and reorder their results only.
The [link](../../verification/phase3/P3GeneralSourceLink.lean) requires
the exact derived signature at the selected key for both ordinary calls
and main. Tests cover named arguments, expanded results, shadowed names
and calls through two imports. [Operand inference](../../verification/phase3/P3GeneralSourceOperands.lean)
derives widths recursively for nested direct calls and untyped scalars.
The 64-bit contextual conversion covers the existing numeric and Boolean
targets. Other operands, conversions and callee bodies remain open.

**Default arguments.** Resolve closed scalar defaults in the declaration's
file. Apply contextual conversion before the call. [The omission rule](../../verification/phase3/P3GeneralSourceDefaults.lean)
proves that the default for a particular binder is inserted exactly when
its position has no written value. Keep grouped results together when
placing arguments. [The examples](../../verification/phase3/P3GeneralSourceDefaultCases.lean)
include two packages with different constants of the same name, recursion,
named argument permutations, wrong types and out-of-range integers.

**From expressions to bodies.** [Layout](../../verification/phase3/P3GeneralSourceLayout.lean)
assigns a unique tree position to each occurrence after elaboration and
constructs a covered form for every activation. [Type identity](../../verification/phase3/P3GeneralSourceTypeEquality.lean)
compares whole structural types. [Statements](../../verification/phase3/P3GeneralSourceStatements.lean)
and [bodies](../../verification/phase3/P3GeneralSourceBodies.lean) use
that same form for parameters, nested direct calls, positional returns,
static selection, conditionals, blocks and deferred calls. Both runtime
arms must elaborate. Only selected static arms contribute operations.
The first 39 new layout and body controls passed locally. Completion
of a body is a partial source judgment. It does not authorize the
procedure's effects or establish that any called bodies exist.

**Direct graph.** [SourceGraph](../../verification/phase3/P3GeneralSourceGraph.lean)
now connects the effective request to the ordinary executable body on
the modeled 64-bit targets. Lean checks closure at the entry and each
retained call, including recursive and deferred calls. Equal source keys
give equal body selections for build, run and vet. The model reuses
[scalar primitives](../../verification/phase3/P3GeneralSourceOperators.lean)
and the original control machine. All 44 further controls for graphs,
expressions and [returned values](../../verification/phase3/P3GeneralSourceExecutionCases.lean)
passed. They include a three-package call, factorial, reordered arguments
and a short-circuited nonterminating operand. Only the test witnesses use
a step count. The graph is for execution after initialization. It does
not decide admission, unrelated declarations, initialization or exports.

**Lexical regions.** [Bindings](../../verification/phase3/P3GeneralSourceBindings.lean)
evaluate all initializers before extending the scope. The checked tail
reopens with the resulting slots and a fresh activation serial. The
type cursor and the runtime lookup both use the declaration key.
[Assignments](../../verification/phase3/P3GeneralSourceAssignment.lean)
check the selected slot's permission. Mutable scalar slots are retired
after the scope's defers. [Named scalar results](../../verification/phase3/P3GeneralSourceResults.lean)
use these same cells. Capture returned values before unwinding.
The first 52 local and storage controls passed, including nested
shadowing, recursive calls, parallel writes, loop control, deferred
mutations and bare returns. These rules do not cover promoted owners.

**Request protocol.** [Import queries](../../verification/phase3/P3GeneralSourceRequests.lean)
come from the original import sites. [Replies.source](../../verification/phase3/P3GeneralSourceProtocol.lean)
proves that resolving the resulting graph and binding requests delivers
exactly the direct interpretation to any continuation. Use the canonical
provider identity to test active package edges. A call cycle is legal,
an import cycle fails ordering. An initializer around an if or for uses
one lexical region across the condition, arms, body and loop update.

**Declaration checks.** [Collect active sites](../../verification/phase3/P3GeneralSourceChecks.lean)
in source order before pruning the entry graph. Keep the exact callee
token, signature and declaration at every retained direct call. Check
local name collisions even when no later use forces a lookup.
[Call obligations](../../verification/phase3/P3GeneralSourceObligations.lean)
include helpers called from functions, the no-allocation call graph
for direct scalar bodies and mandatory uses of procedures tagged
`@(unused)`. [Check.sameBodies](../../verification/phase3/P3GeneralSourceReview.lean)
checks that every linked procedure was checked with the identical body.
The pass also checks unused procedure bodies. A missing answer stays
missing, even if the entry alone is executable. A successful result
continues to the remaining language checks. It gives no command verdict.

**Static checks.** [File and local assertions](../../verification/phase3/P3GeneralSourceStatic.lean)
use the same scalar test under the actual lexical bindings. A resolved
false test keeps the directive position. An unresolved constant, unsupported
message or missing static decision keeps the pass incomplete. Retain tests
through ordinary branches, loops, deferred blocks and lexical tails.
`Check.checkedTest` covers every test retained by a linked routine.

**Process and observations.** The [lifecycle](../../verification/phase3/P3GeneralSourceLifecycle.lean)
uses the checked declarations as its table. Initialization obeys active
dependency order. Shutdown runs in reverse on normal completion. Each
registered hook resolves exactly once in its phase, including those
unreachable from main. The [response](../../verification/phase3/P3GeneralSourceResponse.lean)
derives the executable interface for scalars and fixed arrays. For
supported inputs the command result is independent of every continuation
for gaps. For missing rules the continuation still matters. The
[observation theorem](../../verification/phase3/P3GeneralSourceObservation.lean)
connects finite evidence to that behavior, including the same machine
for vet. It does not prove a memory verdict. The three-package control
reads original bytes and exercises a default argument, startup, main,
deferred cleanup and shutdown under build, run and vet. Another control
checks a mandatory error at its original position. Direct kernel reduction
of the concrete examples exceeded the local 2.6 GB cap, so they remain
executable controls. The general implications are kernel checked.

**Compile-time execution.** [Demand](../../verification/phase3/P3GeneralSourceDemand.lean)
uses the parser's directive markers and each checked body's direct calls.
A call on a runtime input can recur without creating a constant dependency.
The enclosing condition and lazy operands retain their original polarity.
The [job rules](../../verification/phase3/P3GeneralSourceJobs.lean)
honor `#runtime` through callees, explicit `#run` inside a suppressed call,
debug mode and all four evaluation policies. This covers scalar and fixed-array
calls in procedure bodies. The helper enters the checked application
directly with earlier receipts, without repeating package startup.
Only a reference-free result of the declared type can replace the call.
The [command result](../../verification/phase3/P3GeneralSourceCompiled.lean)
follows from a finite witness for any continuation on gaps. A missing
witness has no such consequence. Positive deadlines, arbitrary required
constant contexts, general data and resolution of cyclic demands remain
open. The [controls](../../verification/phase3/P3GeneralSourceJobCases.lean)
caught a non-call passing through a directive and a result pack lost
before the arity check. The former now stays open, the latter is rejected
when the declared slots match the pack.

**File-level constants.** [Initializers](../../verification/phase3/P3GeneralSourceInitializers.lean)
derive scalar demands in declarations, conditions, defaults, type dimensions
and file assertions. [Refinement](../../verification/phase3/P3GeneralSourceRefinement.lean)
retains typed receipts at their original locations and checks earlier name
choices after selection. A newly active declaration cannot change a
helper's dependencies unnoticed. The first version confused a parameter
with a package name and failed to recover the result when a lazy operand
had no receipt. The [controls](../../verification/phase3/P3GeneralSourceInitialCases.lean)
now distinguish both cases and check typed operations, dependent
initializers, reuse of a nested job, imported calls, cycles and changes
to predeclared names. The array control ends at the structural type.
Rebinding checks can still conservatively retain extra global names for
local declarations. Runtime globals, general data and recursive static
dependencies still require work.

**Statement switches.** [Labels](../../verification/phase3/P3GeneralSourcePatterns.lean)
use the selected scalar type. [Search](../../verification/phase3/P3GeneralSourceSwitch.lean)
supplies a single selector to the existing dispatch rule, with the
default retained in textual order for fallthrough. Break and continue
can target different statements. [Controls](../../verification/phase3/P3GeneralSourceSwitchCases.lean)
cover overlapping comparisons, adjacent ranges, default placement,
initializer scope, local cleanup, loops and host jobs. They caught a
default waiting on a later label. Demand now visits tests before bodies.
Labeled transfers and general enum coverage remain open.

**Switch values.** [Arm recovery](../../verification/phase3/P3GeneralSourceArms.lean)
ties the original parser's markers to their selector, case tests and
results. [Runtime values](../../verification/phase3/P3GeneralSourceSwitchSource.lean)
preserve a call's multiple results and each destination type. A whole
assignment can skip all stores after evaluating its destinations.
[Runtime controls](../../verification/phase3/P3GeneralSourceSwitchValueCases.lean)
caught a lost inferred result list and an invalid ordering operation on
Boolean case labels. [Static controls](../../verification/phase3/P3GeneralSourceStaticValueCases.lean)
exercise the same selection in constants, assertions, local bindings and
staged expressions. The first known match cuts off later tests. Unknown
tests before the match leave the decision open. The reviewed parser's
`initPart` still treats a semicolon inside a multi-arm switch used directly
as an `if` condition as the end of an initializer. The controls distinguish
this parser gap from an incorrect runtime branch. Nonreturning arms,
enum exhaustiveness and general static selection remain open.

**Local static statements.** A [single choice](../../verification/phase3/P3GeneralSourceLocal.lean)
sets the guards on all arms in the same lexical frame. The selected
statements contribute declarations to the surrounding list and preserve
its defers and jump targets. [Controls](../../verification/phase3/P3GeneralSourceStaticStatementCases.lean)
cover nested choices, shadowing, mutation and branch-local errors.
File constants can now run helpers to decide a selector or the next
required label, including individual range endpoints. The file grammar
still lacks statement `#switch`. Host work inside local static tests and
selection through arbitrary surrounding operators remain open.

**Optional results.** The [signature](../../verification/phase3/P3GeneralSourceUnwrap.lean)
determines the Boolean status and every payload type. The
[fallback controls](../../verification/phase3/P3GeneralSourceOptionalCases.lean)
cover multi-result calls, typed defaults, inactive alternatives, and
discard positions in declarations, assignments and switches. The
[exit controls](../../verification/phase3/P3GeneralSourceExitCases.lean)
check cleanup, early return, jump targets and original panic locations.
The reviewed `ThorFrontParse.invokeStmt` still misses optional suffixes
used as statements. Local Odin accepted both `maybe(false) or_return`
and an in-loop `maybe(false) or_break`. Preserve those cases when
extending the reviewed grammar. A missing interpretation is no evidence
of rejection. Nilable errors, maps, type assertions and owned values
also remain open in this source path.

**Scalar intervals.** The [loop definition](../../verification/phase3/P3GeneralSourceIntervals.lean)
evaluates the lower bound once. Each test saves its upper bound until
after the body's cleanup. A final inclusive visit skips the increment
even on `continue`. The [58 controls](../../verification/phase3/P3GeneralSourceIntervalCases.lean)
include types through 128 bits, shared scalar operations, staging and
lexical scope. Native Odin comparisons exposed two errors in the first
definition. Empty constant intervals and redeclaring the initializer as
the iterator now stop the derivation. Runtime bounds may yield zero visits.
Diagnostics and distinct types remain open.

**Fixed arrays.** [Array slots](../../verification/phase3/P3GeneralSourceArrayStorage.lean)
use the original region for every element of a mutable source and
allocate independent storage for a copy. A whole assignment preserves
previously captured locations. The [body checks](../../verification/phase3/P3GeneralSourceArrayCases.lean)
cover typed and inferred literals, nested rows, membership, shadowed
`len`, calls, overlapping writes and immutable inputs.
[Bounds checks](../../verification/phase3/P3GeneralSourceArrayBoundsCases.lean)
follow the file of the actual subscript under build, run and vet.
They compare exact failure spans, including the first failing operand,
unsigned and wide indices, and an early match followed by a failing
literal element. A missing interpretation of a statically invalid
expression gives no diagnostic yet.

[Iteration](../../verification/phase3/P3GeneralSourceArrayIteration.lean)
captures the array once and reuses the interval cursor. Each visit reads
the current element or receives its writable projection. Local Odin
checks confirmed that a later iteration can observe an earlier write,
that fixed-array `len` does not evaluate the argument and that partially
filled positional literals fail. The [loop controls](../../verification/phase3/P3GeneralSourceCollectionCases.lean)
include reference iteration after whole-array replacement.

The first version of [staging](../../verification/phase3/P3GeneralSourceDelivery.lean)
only admitted scalar results. Classifying other fixed results as
unavailable could cause an erroneous refusal of an explicit job.
[Array jobs](../../verification/phase3/P3GeneralSourceArrayJobCases.lean)
now check the result's structural type, exact byte count, lack of
references and canonical reconstruction. Arrays of scalar leaves may
nest. The existing `int-array` encoding still requires its declared count.
Open work includes reference-containing results, file constants of
array type, reflected identities, resizing and full errors.

**Borrowed slice views.** The [reader](../../verification/phase3/P3GeneralSourceArraySurface.lean)
selects fixed or runtime length and the access site's indexing rules.
The [view rules](../../verification/phase3/P3GeneralSourceViews.lean)
capture bounds once. A slice header keeps the original backing location
and byte extent. A loop saves its header and loads each element when
visited. [Access](../../verification/phase3/P3GeneralSourceViewAccess.lean)
connects direct calls using separate requirements for each input and
separate origins for each result. The reader now handles each name in
`#ro src, #mut dst: []int` independently. Rebinding cannot turn a
read-only alias into a writable one. The check also refuses to carry a
local array beyond its lexical scope. These cases remain incomplete
when a diagnostic is needed. This covers borrowed views over inline rows,
leaving dynamic growth, nested headers and general owned results open.

**Ordinary owned slices.** The [buffer rules](../../verification/phase3/P3GeneralSourceBuffers.lean)
reuse the sequence allocator, overlapping copy and checked release. Local
headers carry the original ticket separately from element permission.
Projections always borrow. The [binding rule](../../verification/phase3/P3GeneralSourceBindings.lean)
reads the final marked slots before retiring them, with reverse ordering
relative to earlier and later defers. The view closure now propagates
release requirements through direct calls. A tracked escape, manual
release of a scoped slot or unresolved fresh origin cannot establish
an accepted scoped owner. [Control cases](../../verification/phase3/P3GeneralSourceBufferTraceCases.lean)
distinguish release order, remaining allocations, traps and the first
invalid access, including a full-length borrowed view. These are source
observations. The separate vet verdict proof still needs the complete
program. General checked-function ownership paths, arbitrary factory
results, custom allocators and failure packs remain open.

**Growth and relocation.** The [reader](../../verification/phase3/P3GeneralSourceArraySurface.lean)
selects unshadowed dynamic-array operations and resolves an address
argument to the writable local header. A visible prefix feeds the slice
rules. The [growth rules](../../verification/phase3/P3GeneralGrow.lean)
supply header copies, capacity, append, reserve, resize, clear and pop.
[Checks](../../verification/phase3/P3GeneralSourceGrowthTraceCases.lean)
observe accesses on both sides of allocation replacement and release
of the final backing. Five controls caught a mismatch with the earlier
dynamic-header specification. An immutable header still permits element
writes. It cannot be resized through that binding. This distinction now
holds in the source rules. The integrated layout here is `[dynamic]int`
with successful allocation, direct operations and simple mutable header
names. Other layouts, allocator outcomes, general places and checked
function ownership still need work.

**Validation checkpoint.** The local Lean audit checked 37,402 theorem
declarations and their dependencies across 2,680 inputs. The 1,302
modules include 6,300 source controls. The 95 additional controls cover query syntax,
ordinary call results and failures, dormant templates and chained type
defaults. These include successful and rejected original requests
under build, run and vet.
All 104 workbench, tracking, definition and assertion tests passed. The
translation inventory matches 94 rules and 1,123 tests. The completeness
check still reports six definition inputs and 71 draft proof slots.
Keep `Flow.Source` open.

**Current scope.** The user wants a minimal formal specification with
composable rules. Work through remaining semantic assumptions by family.
Use the existing syntax and evaluation relations. Write a new rule only
for a missing meaning or a change to the surrounding rules. Exercise the
boundary with focused examples. A gap in executable reader coverage
alone does not call for another interpreter or a separate proof for each
feature combination. See the [stage 4 scope](translation-phase3.md#stage-4-completion-criteria).

**Review status.** The minimal stages 1–4 review is finished at the
resolved-rule boundary. The [specification](../../verification/phase3/README.md#definitions-first-extensions)
combines Lean definitions with the normative rules and the identified
operations of Odin revision `8169255`. Use the [composition review](../../verification/phase3/semantic-review.md#composition-at-the-resolved-boundary)
to find which facts each rule receives and passes on. The native and
support checks passed after the return rule was strengthened.

**Limit of this result.** The review found no further missing meaning
requiring a new rule at this boundary. This is a review conclusion.
There is no Lean proof that every admissible source has the required
typed tree or that every local equation was instantiated faithfully.
In particular, `Equations.prescribed` requires `Specified`. A proof
using that hypothesis cannot certify an arbitrary implementation of
the rules. Keep the general instantiation and production obligations
open, including the compiler discrepancies below. The 83 partial
language rows describe reader evidence. No release status changed.

**Return boundary.** [Require the exact live allocations](../../verification/phase3/P3GeneralFunctions.lean)
when control goes back to the caller. Preserving old values and the
returned graph alone allowed a scalar result with an unrelated new
allocation. [The counterexample](../../verification/phase3/P3GeneralReturnFrameCases.lean)
passes the old preservation, publication and inventory predicates.
Now every fresh live object and owner ticket must occur on a result
path. Restore loans, pins and callback registrations. Temporary scratch
storage can consume generation numbers without remaining live.

**Library and query review.** Computed result queries use the declared
interface including every output position. Limits on computed targets
in a reader do not constrain the language. [Shared handles](../../verification/phase3/README.md#shared-handles-and-guards)
compose with graph cloning, replacement and final release in one heap.
Match the original ticket and cell generation even across a call.
The shared handle, graph, deferred worker and parallel contract tests
passed locally. See `shared-rules.log`.

**Ordered constraints and enums.** [The clause rule](../../verification/phase3/P3GeneralWhere.lean)
uses the original declaration and the current candidate's own bindings.
At each reached expression apply Odin's `check_expr` with the embedded
Thor rules. Stop on a definite failure, preserve missing evidence and
rank only the eligible proposals. Tests include two substitutions at
the same sites, a missing list, an empty list, non-Boolean operands and
unreached clauses. [Enum counters](../../verification/phase3/P3GeneralEnumCode.lean)
advance from exact constants. Converting the implicit successor of
`32767` to a wider integer gives `32768`. Storing it first in an `i16`
enum gives `-32768`. Odin's pinned `check_enum_type` accounts for the
difference. The reader that requires every constant to fit is narrower.

**Shared spans and places.** Two implicit projections can have identical
source spans and substitutions. [Give each occurrence](../../verification/phase3/P3GeneralMixedRule.lean)
its child path from the enclosing root. Check that path even in skipped
arms. Resolving it recovers the original node independently of evaluation
order. [Source equations](../../verification/phase3/P3GeneralSourceEquations.lean)
now distinguish those operations without changing diagnostic locations.
[Place selection](../../verification/phase3/P3GeneralPlaceUse.lean)
uses the nearest matching activation slot. A type or authority mismatch
cannot fall through to another activation. Check liveness and generation
at the actual read or write. Taking a mutable address requires separate
permission. Regressions cover duplicate and exchanged paths, nested
paths, captures, wrong activations, nominal types, grouped places and
writable slots that have no address.

**Named calls.** [Lexical lookup](../../verification/phase3/P3GeneralNameRules.lean)
fixes the declaration even through an alias shadowed at its use. Previously
the call could receive a shortened list of plausible proposals.
[Check each member](../../verification/phase3/P3GeneralCandidates.lean)
of the resolved group at the same written call. Only an actual mismatch
or failed constraint eliminates a candidate. Missing evidence leaves the
call open. [Check omissions](../../verification/phase3/P3GeneralFoldSyntax.lean)
against the parameter's own binder before ranking, even for a losing
candidate. [Require eligibility](../../verification/phase3/P3GeneralFoldCall.lean)
for ambiguity as well as success. The winning instance supplies the
header for defaults, metadata, captures and entry. A stored callback
still uses its declared interface and the captured target separately.
These are specification repairs. The candidate catalogue and individual
native replies still have to follow the pinned source rules.

**Library calls and ordinary commands.** The earlier route to a
winner assumed the existence of a body in the program. Now
[`signatureAt`](../../verification/phase3/P3GeneralFoldCall.lean)
selects the header before linkage. Linking a source body preserves it.
A native service needs no fabricated source body. A primitive can be
used only in the absence of a retained form for the very same instance.
[`incomplete`](../../verification/phase3/P3GeneralRequestPlan.lean)
propagates an unanswered required step across equal source requests.
The [command example](../../verification/phase3/P3GeneralRequestPlanCases.lean)
uses a missing overload check under build, run and vet and retains an
earlier definite rejection. This describes missing information in the
specification. It does not prescribe a new CLI status.

**Latest stage 4 review.** The [family review](../../verification/phase3/semantic-review.md#composition-at-the-resolved-boundary)
groups the language rules by what passes between a child and its parent.
The [source equation](../../verification/phase3/P3GeneralSourceEquations.lean)
is fixed independently of the candidate dictionary. Agreement at the
retained occurrences suffices for agreement of the composed term, at an
entry and on each matched activation. This includes inactive runtime
arms. The [controls](../../verification/phase3/P3GeneralSourceEquationCases.lean)
change a skipped arm, force both arms, regroup arguments or change a
binding's type, privileges or instance. The stored-name equation uses
the selected declaration's own key and the current activation. The
general theorem still depends on the choice of source equation.

**Conversion review.** [Conversion.applies](../../verification/phase3/P3GeneralFoldRanks.lean)
now requires the native reply to identify its original value at every
distance. Previously two known operands with the same nonzero cost
could exchange answers. The [controls](../../verification/phase3/P3GeneralVariadicCases.lean)
include a changed literal and swapped positional rest and named operands,
along with a legitimate change of representation and an unknown operand.
The pinned Odin operation still supplies the native result itself.

**Cleanup review.** A [lexical check](../../verification/phase3/P3GeneralFormation.lean)
now rejects a return anywhere inside a deferred body, including in a
loop or one arm of a branch. A trap is permitted. A called procedure
starts in its own return scope. Distinguish native snapshots before
cleanup from reload of all result slots when an owning `fn` promotes its
results. [Native probes](../../verification/phase3/README.md#definitions-first-composition)
found an unresolved backend failure on invalid returns in deferred
blocks. Log it for correspondence. No compiler changes in this pass.

**Request and ownership review.** The [project key](../../verification/phase3/P3GeneralRequestKey.lean)
shares flag-bearing executable source requests across build, run and vet.
It keeps source options, flag order, effective files and original settings
distinct from cache controls, reporting and launch arguments. The
[mixed rule](../../verification/phase3/P3GeneralMixedRule.lean) selects
the local argument packs, permissions and operation together. Subscripts
require a file and subject policy. Eleven command and implementation
IDs cannot supply a source operation. The audit checks this exclusion
against the inventory. The [request plan](../../verification/phase3/P3GeneralRequestPlan.lean)
carries the checked declarations and entries through preflight and host
work to the same table used for ordinary execution and vet. The
[worker rule](../../verification/phase3/P3GeneralWorkerFields.lean)
checks all storage leaves in one job. Shared reads of the same allocation
are compatible. Conflicting writes or moves cannot use distinct field
paths or offsets to obscure the shared allocation.

**Operand review.** The [argument projection](../../verification/phase3/P3GeneralAdmission.lean)
derives the sets of nested callback values and slice routes from the
resolved layout. Previously those sets were left to the operand predicate.
The [controls](../../verification/phase3/P3GeneralEntryCases.lean) require
checking a callback in the second slot even under a nominal type. A
nested slice contributes a header for every initialized row. A zero-length
array and inactive union variant add no components. Native layout facts,
storage edges and original caller tickets remain inputs to the rule.

**Target review.** The [target rule](../../verification/phase3/P3GeneralPlacement.lean)
now recognizes the native separators, dash counts and case folding.
All five spellings passed a four-byte integer check. The eight-byte
control failed as expected. Vet reported the Mac host for three
spellings selecting Linux i386. Keep this [compiler discrepancy](../../verification/phase3/README.md#target-spelling-disagreement)
open for production work. No compiler or vet code was changed.

**Attribute and operand review.** [Original members](../../verification/phase3/P3GeneralFoldFootprint.lean)
supply the ownership groups and spans. Separate attributes and members
in a common group obey the same rule. [Argument admission](../../verification/phase3/P3GeneralAdmission.lean)
now checks the route relative to the converted value. The old check
could miss a read-only window when the caller's original route contained
an extra record field. Keep that original path for lifetime and alias
checks. Direct and copied read-only fields were already rejected by Thor.
The reference specifies which installed Odin layout operations to use.

**Local conditional review.** A native local `when` can collect a constant
from one arm and check the other arm's statements. [The two cursors](../../verification/phase3/P3GeneralLocalWhen.lean)
use the same block and file lookup as ordinary expressions and constant
prerequisites. During collection, later guards cannot introduce a name
into an earlier condition. The statement pass sees all collected
constants and earlier variables. [Controls](../../verification/phase3/P3GeneralLocalWhenCases.lean)
cover a missing decision, duplicate declarations and a premature read.
Thor and the pinned Odin both printed `77` then `7` on the shadowing
probe. The rule for one execution of a required host call is unchanged.

**Name review.** [Name selection](../../verification/phase3/P3GeneralNameRules.lean)
joins a use to its original file and the enclosing active blocks. All
initializers in a group see the same earlier variables. Constants can be
visible ahead of their textual declarations. An alias keeps its own
initializer scope. A stored name designates the current activation's
location. The recursive formation rule requires a constructor's source
clause before erasing role information. [Controls](../../verification/phase3/P3GeneralNameRuleCases.lean)
reject substituting a nearer name for an earlier reference and treating
a read-only place as writable. The block cursor and declaration facts
come from the resolved source. The proof does not reconstruct them from
raw bytes.

**File review.** [File policies](../../verification/phase3/P3GeneralFileRules.lean)
come from the original files chosen for the request, before any call or
generic substitution. The source span and dialect must agree even in a
retained arm that never runs. A missing or duplicate file cannot supply
an interpretation. [Controls](../../verification/phase3/P3GeneralFileRuleCases.lean)
include misplaced markers, an out-of-range span and a substituted
native policy. An early proof tried to reduce the entire scanner on
four examples and hit the Lean memory limit. The general lemma now
proves the file selection link for arbitrary inputs. The example checks
start at the tokenized package header. No limits were raised.

**Library review.** [Source procedures](../../verification/phase3/P3GeneralServiceCall.lean)
in an installed library use the ordinary linked body, even through an
alias and even when a primitive entry is available. A builtin cannot
take another declaration's body. [Comparison controls](../../verification/phase3/P3GeneralServiceCallCases.lean)
exercise the short circuit and both directions of the native comparator.
The paired tests show how changing a later element from a predicate
affects the next visit. The selected element is the pre-callback value.

[Zipped columns](../../verification/phase3/P3GeneralZip.lean) capture the
current backing, epoch, lineage, rights and shortest extent. Bind the
evaluated arguments by name or entirely by position. [Controls](../../verification/phase3/P3GeneralZipCases.lean)
reject mixed forms, duplicate or blank labels and switched backings.
**Open compiler discrepancy.** The [reordered example](../../verification/phase3/README.md#reordered-columns)
writes to the wrong column in both Thor and the selected Odin when
the expected row type is explicit. Reproduced under all three profiles.
The spec follows the existing named-column rule. Keep the compiler
repair and the question of upstream Odin behavior for later.

**Mixed operation review.** [Composition](../../verification/phase3/P3GeneralWiring.lean)
checks the original occurrence, operand order, expected pack and use
of each retained child. Reads, writes and address-taking are distinct.
The same resolved body must work for every activation of a specialization.
This supplies the entry and procedure premises of the existing command
rule. [Controls](../../verification/phase3/P3GeneralWiringCases.lean)
reject same-typed swaps, missing write permission and replacing a
conditional by its selected arm in a later invocation. This starts at
independently resolved source forms and selected local operations.

[Promoted members](../../verification/phase3/P3GeneralUsing.lean) follow
the current receiver on every access. A previously saved address stays
with the earlier target. [Controls](../../verification/phase3/P3GeneralMemberCases.lean)
cover implicit indirection, collisions, shadowing and alias selectors.
Build, run and vet agreed with explicit Odin paths on two pointer
changes and with rejection of a collision before use. The paired
rejection helper now creates its own reference directory.
See `promotion-pilot.log`.

**Formatting review.** [Formatting destinations](../../verification/phase3/P3GeneralFormatDelivery.lean)
use the actual allocator and live destination. Retain callback effects
on a declined format and store only the bytes accepted by the writer.
An owned result must still have a fresh exact-sized block after scratch
cleanup. A returned view cannot supply that owner. [Controls](../../verification/phase3/P3GeneralFormatDeliveryCases.lean)
cover a partial UTF-8 write, empty output, limits, forged owners, custom
formatters and explicit allocation. The native formatter registry and
allocator procedures keep their inherited semantics. Eleven formatting
tests passed, including allocation failure and unchecked profiles.
See `formatter-dest.log`.

**Annotation review.** [Original contract groups](../../verification/phase3/P3GeneralFoldFootprint.lean)
are keyed by source declaration. A missing record, an empty clause
list or duplicate groups cannot mean "no contract". Unused declarations
and every specialization must retain the exact terms and clause sites.
Only the binding of paths to the specialized signature can vary.
[Controls](../../verification/phase3/P3GeneralContractPortCases.lean)
include dropping or reordering terms on a second instance. The ordinary
commands check even an unused procedure with a private attribute and
a contract. `len`, `cap`, `string` and `número` are valid formal names.
The restricted reader's name filter omits some of them. Preserve this
as a syntax reader limitation. See `attrNames.txt` and `attr-pilot.log`.

**Command review.** The [checking rules](../../verification/phase3/P3GeneralChecking.lean)
collect independent errors within a pass, stop dependent checks, and
exclude inactive compile-time branches. A declaration policy failure
stops the pass even when optional advice is suppressed. The accepted
source plan supplies the same staged effects and runtime memory
observations to the ordinary commands. For a refused plan, the command
duty accounts for each required location in the source. A reversed
range used to become an empty one during remapping. Reject that and
an end beyond the generated file, including in a related note.
[Lean controls](../../verification/phase3/P3GeneralCheckingCases.lean)
and twelve command checks passed for distinct slice errors, an
earlier attribute error and active and inactive host calls.
See `failure-pilot.log`.

**Argument conversion review.** [Candidate resolution](../../verification/phase3/P3GeneralFoldRanks.lean)
formerly used the same values for every overloaded declaration.
Now take the inference hint, distance and value from a single inherited
operation at that candidate's parameter type, before rest packing.
[Checks](../../verification/phase3/P3GeneralVariadicCases.lean) reject
changed scores, altered exact matches, missing conversions and invented
static values. The ordinary commands agreed with pinned Odin on
overload order, narrowing, explicit names, a two-result source
argument, a default and required host calls. See `convert-pilot.log`.

**Contract review.** [Contract interfaces](../../verification/phase3/P3GeneralContractPorts.lean)
now follow the actual specialized signature at a staged call. Previously
the model could accept an incomplete list of inputs and gave two sibling
slices a single inventory entry. Each field now has a relative path
inside its operand. Attach the parameter name to resolve the clause.
Use the same layout table for nominal types, inference and transfer.
[Controls](../../verification/phase3/P3GeneralContractPortCases.lean)
include a borrowed field and consumed sibling, omitted input, made-up
guard, result names, row slices and transfer destinations. This assumes
the resolved source retained the written annotation.

**Layout review.** Public [host layouts](../../verification/phase3/P3GeneralFoldLayout.lean)
now classify explicit-endian scalars, complex numbers, quaternions and
inline fixed-capacity arrays. Count type edges through fields, variants
and elements. A path of 25 edges exceeds the documented limit, including
in a recursive type with empty current contents. A missing declaration
alone cannot establish this. [Cases](../../verification/phase3/P3GeneralFoldLayoutCases.lean)
cover both sides of the limit and the distinction between inline and
separately owned storage. The ordinary fixed-capacity example prints
`2 4 1 2` while [required execution fails in the serializer](../../verification/phase3/README.md#open-compiler-bug--fixed-capacity-result).
Retain that discrepancy for later compiler work.

**Call review.** [Variadic calls](../../verification/phase3/P3GeneralVariadic.lean)
previously tried to allocate one formal slot per supplied value.
Each candidate now projects the original operands at its rest position.
The same projection feeds inference, overload scoring and argument
placement. A fixed parameter and the rest may share one multi-result
expression. [Controls](../../verification/phase3/P3GeneralVariadicCases.lean)
check the original caller text, omitted and unknown values, spread and
named slices, malformed operands and wrong overload penalties. The
resolved native interface supplies element conversions and packing.

**Package review.** [File scope](../../verification/phase3/P3GeneralCatalog.lean)
and [constant prerequisites](../../verification/phase3/P3GeneralPrerequisites.lean)
now share guard answers across files. Resolve a reference by original
declaration, check the same binding in the final scope, and require
earlier results only for value reads. An undecided guard cannot authorize
a declaration. The [order rule](../../verification/phase3/P3GeneralAgenda.lean)
requires each reached task once and connects its actual term and effects
to the command continuation. Lean checks that no such order admits a
value cycle. [Controls](../../verification/phase3/P3GeneralAgendaCases.lean)
cover forward references, a changed binding, recursion, a self-dependent
guard, two mutually dependent values and different specializations.
Typed task formation, complete paths and source read sets are premises.

**Import review.** Current [language rules](../language-rules.md#names-import),
native tests and the compiler agree that a named selection preserves
live global storage. The top-level README and guide still state the
older restriction. No compiler or guide changes in this pass.
The [file tests](../../verification/phase3/P3GeneralCatalogCases.lean)
distinguish a wildcard reservation from an active binding. One
[compiler discrepancy](../../verification/phase3/README.md#open-compiler-bug--selected-alias-hidden-by-a-sibling)
remains. A sibling package constant can hide a selected file-local
alias in all three commands. The explicit file-private equivalent works.

**Compile-time choice.** [Guard evaluation](../../verification/phase3/P3GeneralGuards.lean)
now plugs required computations into the existing job sequence for a
selector or a reached label. The first match ends the search even if
more labels share that arm. A helper failure keeps the original cause.
An explicit computation inside `#runtime` still runs, but the guard
can use its result only under override. Lean connects these rules to
ordinary calls and the existing selection rule on known conditions.
[Controls](../../verification/phase3/P3GeneralGuardCases.lean)
include an unreached request, range endpoints and a nonconstant guard.
This operates on typed operands. Forming those operands and their
dependencies from the original active declarations is a separate question.

**Staged expressions.** [Request placement](../../verification/phase3/P3GeneralPlacement.lean)
now combines the enclosing positions of a resolved call. A type query
or a discarded branch suppresses every request inside it. An unknown
runtime guard retains required requests only. The same flags give
build, run and vet the same staging decisions. An argument consumed
inside a required computation can carry slice contents without
publishing a slice constant or allocating caller storage.
[Controls](../../verification/phase3/P3GeneralPlacementCases.lean)
include a later switch label, an unevaluated explicit request,
barriers, cross targets and a nested slice.

[Library binding](../../verification/phase3/P3GeneralFoldOrigin.lean)
uses the file containing each original reference, even through a chain
of aliases. The effect check and execution use the same resolved
primitive. The installation still supplies native operation identities
and target names. The source tree supplies resolved child positions and
static guard facts. These are assumptions to review separately.

**Compiler discrepancy.** The checked compiler ran an explicit helper
inside `size_of` and reported its panic. The type query should leave
the operand unevaluated. The [reproducer and controls](../../verification/phase3/README.md#open-compiler-bug--execution-inside-a-type-query)
are recorded for the later compiler pass. No production change here.

**Host results.** [Returning from host evaluation](../../verification/phase3/P3GeneralContinuation.lean)
now projects the answer before resuming a Thor source expression. The
general job machine previously exposed the helper's whole store to the
continuation. Keep only current bindings reachable from returned roots.
Lean checks both directions of path preservation, completeness and
delivery of the same result from the smaller store. A statement exposes
no cells, a parent cannot free helper storage, and a runtime use still
receives its own backing. [Controls](../../verification/phase3/P3GeneralContinuationCases.lean)
cover replaced and unrelated cells, two fields, barriers and owned copies.

**Callback permissions.** [The access rules](../../verification/phase3/P3GeneralParameterUse.lean)
now distinguish a fixed reader from a reassignable callback whose
initializer happens to read. A fixed target can satisfy a `#ro` signature
by inspection. Follow uses through aliases, forwarding and specialized
formal slots. A stored value can only promise what its interface preserves.
The previous exact comparison rejected legal readers. Ordinary calls,
callback dispatch and staged calls share this rule.

The [standalone domain](../../verification/phase3/P3GeneralEntry.lean)
of a resolved body now includes every legal tuple of converted operands
in a shared caller heap. The previous one-way arity check could omit a
legal input. The [argument rule](../../verification/phase3/P3GeneralAdmission.lean)
keeps backing identity, permissions and epochs. Contract inputs require
only facts available on entry. Lean checks these follow from the full
contract judgment. Reject an invalid clause or a writer marked `#ro`
before ranging over inputs. [Controls](../../verification/phase3/P3GeneralEntryCases.lean)
include nil, arbitrary compatible targets, missing backing origins,
expired tickets and conditional transfers. As elsewhere in the resolved
rules, target layouts, use edges and the original resolved annotations
must be supplied faithfully. Production correspondence remains separate.

**Call nesting.** [The active stack](../../verification/phase3/P3GeneralFoldActive.lean)
now tracks the active specialization on the original execution prefix.
The previous callback rule required exactly one caller frame. It could
miss a nested dispatch if a separate invocation of the helper did not
include the same input. Entering and returning from a call changes the
active key. Running a defer does not. Lean checks that the annotated
prefixes project to exactly the original prefixes.
[Program entries](../../verification/phase3/P3GeneralFoldFootprint.lean)
come from the same prepared roots and linked bodies as the command
outcome and vet's memory model. Every reachable vet prefix is covered.
The [controls](../../verification/phase3/P3GeneralFoldFootprintCases.lean)
include nested and recursive keys, a missing entry, and dispatch without
a separate assumption about the nested call. This fixes the model.
The corresponding local compiler behavior already passed.

**Generic inference.** [The binding rule](../../verification/phase3/P3GeneralFoldInference.lean)
follows the original formal slot through an operand type. A callback
parameter and result using the same variable must agree before
converting subsequent arguments. Its specialized header, constraints
and key use the same identity. [Overload ordering](../../verification/phase3/P3GeneralFoldRanks.lean)
derives relative ranks from the inherited conversion distances and
the signature. Equal scores cannot acquire a source-order preference.
The [selected call](../../verification/phase3/P3GeneralFoldCall.lean)
requires both the explicit and inferred bindings and a maximal score.
The rule starts with prepared candidate patterns and native operands.
The [reference](../../verification/phase3/README.md) specifies the
inherited operations and the boundary for caller text. Connecting all
written arguments to those operations remains open.

**Dependent arguments.** [Dependent type arguments](../../verification/phase3/P3GeneralFoldTypes.lean)
use the same written groups as ordinary arguments, including named and
expanded operands. A default sees only earlier formal bindings. For an
omitted type, a [callback query](../../verification/phase3/P3GeneralApplication.lean)
must check the actual type pack before extracting results. The old
default rule could read the outputs without checking the inputs.
An explicit choice bypasses the unused default. The selected header
now follows from the winning typed proposal. [Controls](../../verification/phase3/P3GeneralFoldTypeCases.lean)
exercise reordered arguments, result names, wrong operand order and
an explicit override.

The [host boundary](../../verification/phase3/P3GeneralFoldLayout.lean)
distinguishes eligible inputs from materializable results throughout
the same layout. A known value alone could previously admit a dynamic
array or a pointer in a public input. [Effects](../../verification/phase3/P3GeneralFoldFootprint.lean)
now include the saved targets of checked indirect calls reachable
from admitted entries. This allows a known pure callback inside a
record without discarding a runtime barrier in its implementation.
An unresolved unchecked target still blocks staging. Local build, run
and vet comparisons passed under all three profiles. The barrier case
also passed with an explicit override.

**Previous stage 4 review.** [Callback dispatch](../../verification/phase3/P3GeneralFoldRoute.lean)
now separates the declared interface from the key selected at the call.
The interface supplies argument names, omitted defaults and caller
expressions. The implementation key supplies the enclosing constants.
The previous rule could take those constants from the interface.
[`afterWrites`](../../verification/phase3/P3GeneralFoldCall.lean) links
any sequence of typed assignments followed by a non-nil read to the
chosen body's entry with known operands. It does not make an unknown
runtime target eligible for compile-time execution.

The [controls](../../verification/phase3/P3GeneralFoldRouteCases.lean)
reject the previous capture and test reflection with erased arguments.
In a native comparison, one variable held the previous callback while a
second was reassigned. Thor and Odin agreed in all three profiles on
the captured constants 8 and 9, the default and the caller expression.

**Referenced storage.** [The rule](../../verification/phase3/P3GeneralInlineBacking.lean)
connects an inline place to a pointer, slice or dynamic-array target. The
stored word carries its epoch and write restrictions. The first draft
kept the restriction on the writing alias alone. `throughAlias` now
checks that using a different alias cannot make a read-only target
writable. Record copies and array growth transfer the facts at the actual
word offset. A view into an old block expires when that block is replaced.
A separately allocated row stays live until its own storage changes.

The [Lean regressions](../../verification/phase3/P3GeneralInlineBackingCases.lean)
distinguish these cases, including nonzero offsets, spare capacity,
ticket changes, a partial overwrite and nil versus empty slices.
A [Thor/Odin comparison](../../verification/phase3/test_pilot.py)
grew an array of records, wrote through an earlier pointer and copied
slice, then cleared the record. Both programs printed `9 11 11` and
`0 11 11` in all three profiles. These rules use the ordinary 64-bit
layouts and successful allocation path. Other layouts, failure paths
and the use of these facts by all source forms still require review.

**Inline storage.** [Record layout](../../verification/phase3/P3GeneralInlineStorage.lean)
derives an ordinary record member's offset and identity from declaration
order and layout, including grouped fields, padding and fixed arrays.
[Selection](../../verification/phase3/P3GeneralInlinePath.lean) keeps the
root selected before evaluating a subscript. [Taking an address](../../verification/phase3/P3GeneralInlineAddress.lean)
retains its original allocation generation, without the right to free
the parent. The read and write rules feed that same route to the
ordinary control machine. A [local example](../../verification/phase3/fixtures/inline-field-address/main.thor)
returns a pointer to `p.right[-1].y`. The pointer observes replacement of
the entire object. A prior value copy remains independent. Checked,
assertion-disabled and optimized unchecked runs agreed with Odin.
Vet returned undetermined. The spec does not use that verdict as a premise.

**Resumed check.** `permitsAddress` covers any finite sequence of
ordinary fields and fixed-array subscripts. A mutable address needs a
writable root and stays live exactly as long as that root. It carries
no release authority. The [fixture checks](../../verification/phase3/P3GeneralInlinePathCases.lean)
now execute the entire adapter on the file and four mutations.
The kernel checks the layout width from source and the heap behavior
from resolved inputs separately. This avoids repeatedly reducing the
parser during heap evaluation. General source resolution remains open.

**Call interfaces.** [Call syntax](../../verification/phase3/P3GeneralFoldSyntax.lean)
now derives slots from names and written order at the declared interface.
The activation gets expanded values, with static parameters checked
against the selected specialization and then removed. An omitted input
can use a default. An unknown input cannot. Callback conversion preserves
the position and target of locked metadata. Ordinary caller defaults
come from the type used at the call. [Compile-time calls](../../verification/phase3/P3GeneralFoldCall.lean)
now use ordinary argument placement and the same linked body as runtime
calls. [The effect rule](../../verification/phase3/P3GeneralFoldFootprint.lean)
combines the dependencies in that body with the effects possible from
admissible entries. The remaining boundary is deriving the typed inputs
and primitive meanings for the full source language.

**Binding a set of returned values.** [One rule](../../verification/phase3/P3GeneralMixedMachine.lean)
checks every destination using the caller's state before any result is
bound. Owners carry the release obligation. Views keep the original
input and its backing range. [The position lemma](../../verification/phase3/P3GeneralBundleProgram.lean)
connects each delivery to its original slot and rules out duplicate
destinations and duplicate release claims for any admitted group size.
[One source fixture](../../verification/phase3/fixtures/contract-product-group/main.thor)
checks the two outcomes of transferring an owned slice to a collection
while its sibling is a borrow. The clause order differs from the result
order. [Controls](../../verification/phase3/P3GeneralBundleCases.lean)
cover the wrong arity, repeated names, releasing a view, reading a view
after releasing its parent, and missing cleanup on refusal. Local Thor
and Odin runs without the static annotations agree on the successful
path in three profiles. With the contracts, the current compiler reports
an unsupported body of `split` at its deferred print under check, build,
run and vet. This difference remains recorded. The limited example reader
accepts flat backed slices here. Its failure is not a language rejection.

**Earlier checkpoint before the family review.** The shared foundations and recursive composition
layers and the stage 3 rules for resolved operations passed focused checks.
At that point the stage 4 inventory had run and the interaction review
was still open. A concrete source path connected the original
file bytes, scalar tree formation, linkage, execution and vet. Check the
typed collection and review checkpoints below. Fifteen of the 28
flat bundled requests now have a finite observation with matching
output. A prior count of eight
included four missing-package rejections. Those four programs now have
independent proofs of their expected output. The active readers
and this new path still leave legal inputs to an unspecified interpretation.

**Stage 4 ownership checkpoint.** See [contracts on actual calls](../../verification/phase3/README.md#contracts-on-actual-calls),
[mixed row and slice calls](../../verification/phase3/README.md#mixed-ownership-in-one-execution)
and the [remaining questions](../../verification/phase3/semantic-review.md).
The ownership examples below are a separate set from the bundled requests.
The new rules connect selected instances, the actual call stack, ownership
at return, staged storage and ordinary command semantics. The earlier reader
coverage below is unchanged. The [dynamic list binding](../../verification/phase3/P3GeneralListBinding.lean)
now relates the selected inline caller cell to a single checked transfer.
[The general contract rule](../../verification/phase3/P3GeneralListPaths.lean)
now follows for this pair given physical paths, placement and events.

**Ordinary calls inside a row caller.** [Collection](../../verification/phase3/P3GeneralMixedJoined.lean)
reconstructs the actual dynamic call positions and first matching
returns. [The source result](../../verification/phase3/P3GeneralMixedJoinedSource.lean)
connects each reached procedure body, contract and caller accounting
to the same request as the memory and output observations. A later
relocation now carries any outstanding receipt to its recorded successor.
The previous definition stopped at every relocation. Missing successors
still supply no evidence. The five mixed fixtures exercised 19 ordinary
activations over nine paths. The [nested case](../../verification/phase3/fixtures/contract-mixed-nested/main.thor)
exercised ten more over two paths and printed `12` then `39`.
The focused Lean cases, changed histories and five local comparison tests
passed.

**Returned slices inside that caller.** [Source arguments](../../verification/phase3/P3GeneralMixedSourceArguments.lean)
match demand clauses by formal binder. Both ordinary borrowing and
unguarded consuming calls follow the actual storage. [Returned views](../../verification/phase3/P3GeneralMixedPublication.lean)
retain the selected subregion, ancestry and ticket without release rights.
[Owned returns](../../verification/phase3/P3GeneralMixedResumption.lean)
charge the receiving declaration. [Three additional cases](../../verification/phase3/P3GeneralMixedPublicationCases.lean)
cover 19 more dynamic ordinary calls across seven paths. These include
two projected offsets, a forwarded allocation on both append outcomes,
and a borrowed row subview across parent growth. [Controls](../../verification/phase3/P3GeneralMixedPublicationControls.lean)
exercise 17 rejected source variants and perturb the actual result
bindings. Omitting cleanup on append refusal leaves two outstanding
names for one allocation.
The safe access observation alone does not prove cleanup.

**Writable results in ordinary procedures.** The [source reader](../../verification/phase3/P3GeneralProductProgram.lean)
binds outputs at their declarations. [Result places](../../verification/phase3/P3GeneralProductResultPlaces.lean)
use the actual call activation and the field path. A bare return uses
those slots even under shadowing. [Partial initialization](../../verification/phase3/P3GeneralProductCells.lean)
keeps nil headers separate from absent slots. [Writes](../../verification/phase3/P3GeneralProductCellLaws.lean)
preserve siblings, register copied headers and leave old owners live.
[Return and cleanup](../../verification/phase3/P3GeneralProductUnwind.lean)
distinguish the frozen return values from the cells read by deferred
actions. Cleanup of a named slice now reads its current header. A nil
sibling no longer blocks cleanup of an initialized field.

The ten additional sources cover [bare and explicit returns](../../verification/phase3/P3GeneralProductNamedCases.lean),
[shadowing, replacement and swaps](../../verification/phase3/P3GeneralProductNamedCopies.lean)
and [release before reassignment](../../verification/phase3/P3GeneralProductReplaced.lean).
On this Mac, Thor and Odin without the static contract agree with the
model in all three build profiles. With the annotation, the shipped
checker stops at the procedure body in nine cases and at the caller's
field replacement in the tenth. The tests record the diagnostic and
location under check, build, run and vet. No compiler change.
[Twenty-one controls](../../verification/phase3/P3GeneralProductNamedControls.lean)
distinguish formation, outstanding cleanup, invalid publication,
call-contract failure and an invalid operation. Six of them check
the [exact failing expression](../../verification/phase3/P3GeneralProductNamedBlame.lean).
[Readback](../../verification/phase3/P3GeneralProductReadback.lean)
recovers the initial zero values, every leaf after a successful write
and the old values at disjoint addresses. Lean checked the changed
definitions, dependent modules and new evidence with warnings as errors.
The 45 new explicit lemmas and regression theorems cover this source
fragment. Whole-language admission and production correspondence remain open.

**Named result packs and nested records.** [Layout](../../verification/phase3/P3GeneralProductLayout.lean)
uses declaration order and full member paths. [Execution](../../verification/phase3/P3GeneralProductMachine.lean)
keeps expression order and the original backing stores. [The source rule](../../verification/phase3/P3GeneralProductSource.lean)
recovers the procedure, declared contract, arguments and first matching
return for every visit. [Accounting](../../verification/phase3/P3GeneralProductEvidence.lean)
connects each visit to the remaining steps of its own caller. Seven
programs exercise 16 calls including entry, with different contracts
for sibling fields, multiple owners, nested copies and repeated calls.
The [position proofs](../../verification/phase3/P3GeneralProductPositions.lean)
track each slice back to the corresponding member and keep the same
ownership ticket through an inline copy. [Call boundaries](../../verification/phase3/P3GeneralProductRoutes.lean)
derive the original argument and its slot, epoch, backing range and
lineage from the activation, together with the position of every result.
[Interaction tests](../../verification/phase3/P3GeneralProductInteractions.lean)
distinguish sibling paths to identical bytes, distinguish cleanup of a
temporary from cleanup of the result and show a write that violates
a read promise while discharging every cleanup obligation.
[Ordinary command tests](../../verification/phase3/P3GeneralProductCommandCases.lean)
derive one execution and memory judgment for the three prepared requests.
Static admission of unexecuted branches remains separate.

**Additional compiler difference.** The [mixed handoff](../../verification/phase3/fixtures/contract-product-handoff/main.thor)
returns a view of `xs` and passes on the whole owner of `data` as
`saved`. The rules allow it. The installed compiler reports
`Parameter 'data' is borrowed` at `.take(data)` during check, build,
run and vet. Removing only the static annotation in the independent
Odin comparison gives `31` and `47` in all three profiles. Splitting
the transfer into a separate procedure also works in Thor. Preserve
this distinction for the later compiler correspondence work.
The other six programs passed ordinary local comparisons. No compiler
or vet implementation was changed.

**Views with several possible parents and conditional cleanup.**
[Parent selection](../../verification/phase3/P3GeneralMixedParents.lean)
retains all possible origins through another view. The actual return
selects a single generation and offset. [Guard selection](../../verification/phase3/P3GeneralMixedGuardBinding.lean)
binds a conditional handoff to the named Boolean result of that call.
[Resumption](../../verification/phase3/P3GeneralMixedGuardReturn.lean)
requires an unchanged earlier history, current arguments and the value
just returned. [Three source cases](../../verification/phase3/P3GeneralMixedChoiceCases.lean)
passed for the three command observations. Two different parents produce
`31` and `47`. Two calls return opposite decisions. A list insertion
chooses between two cleanup paths, including allocator refusal.
The nine candidate plans contain repeated observations because each
conditional call checks both continuations. They are not nine distinct
runtime outcomes. [Source controls](../../verification/phase3/P3GeneralMixedChoiceControls.lean)
and [history controls](../../verification/phase3/P3GeneralMixedGuardControls.lean)
cover premature cleanup, repeated sources, complement guards, changed
arguments, stale results and skipped or repeated calls. [The argument proofs](../../verification/phase3/P3GeneralMixedParentSelection.lean)
relate the selected region to a written argument and contract component
even with an intervening [Boolean parameter](../../verification/phase3/P3GeneralMixedGuardArguments.lean).
[Competing inputs](../../verification/phase3/P3GeneralMixedParentCases.lean)
also exercise both parents at the same call and allocator choice after
a guarded call. All ten mixed local comparison tests passed.

**Current source pass.** [Source replay](../../verification/phase3/P3GeneralRowReplay.lean)
recovers declaration paths and the [named cleanup history](../../verification/phase3/P3GeneralRowCoverage.lean)
from the selected caller and its reachable operations. For every admitted
indexed transfer, [the destination proof](../../verification/phase3/P3GeneralRowAtTransfer.lean)
checks the actual receiver, store offset, ticket and complete resulting
heap after reservation. The two sample programs, equal-sized rows,
twelve modified stores or histories and 25 local compiler checks passed.
[Source arguments](../../verification/phase3/P3GeneralRowDelivered.lean)
now determine the helper instance, actual arguments and inline list
cell for an indexed transfer. The two-list, reordered-argument and
ninth-insertion checks passed in Lean and through the compiler.
[Source growth](../../verification/phase3/P3GeneralRowAllocated.lean)
now checks each reservation in the trace. [The combined result](../../verification/phase3/P3GeneralRowEndToEnd.lean)
covers all selected plans, prefix permissions and final release for
every recorded name. The [local header rule](../../verification/phase3/P3GeneralLocalHeader.lean)
also ties the chosen declaration and specialization to its typed slot.
See the source history evidence below for the scope and test results.

**Source-derived call histories.** [The flat procedure path](../../verification/phase3/README.md#source-paths-across-procedure-calls)
now starts from the prepared request. [The selected body](../../verification/phase3/P3GeneralTraceSource.lean)
and [actual argument order](../../verification/phase3/P3GeneralTraceArguments.lean)
come from the source. [Erasure](../../verification/phase3/P3GeneralTraceOrigin.lean)
preserves the next instruction. The control stack carries the declaration,
activation, route, ticket and earlier slots. [Every visit](../../verification/phase3/P3GeneralTraceCoverage.lean)
has a frame at its own position, even if another visit selects the same
procedure. Each frame contains the body through the first matching
return and the caller's continuation. [Reachable accesses](../../verification/phase3/P3GeneralTracePrefixes.lean)
use current storage. [Settlement](../../verification/phase3/P3GeneralTraceDebts.lean)
follows registered names to release. [The command bridge](../../verification/phase3/P3GeneralTraceRoundTrip.lean)
also requires the ordinary observation, including final shared state.

The model initially gave a second owner to a direct whole-slice
`.return_view` result. [The corrected rule](../../verification/phase3/P3GeneralTraceBorrow.lean)
requires the actual source slot, region and epoch. Both `return xs`
and `return xs[:]` produce borrows. An immutable borrow with a live
ticket cannot pay or acquire the owner's cleanup debt.
[Altered histories](../../verification/phase3/P3GeneralTraceControlCases.lean)
cover omitted cleanup, stale authority, missing and duplicate locations,
incomplete signatures and repeated branches. [Header traversal](../../verification/phase3/P3GeneralCrossBacking.lean)
checks the header and backing lifetimes independently.

**Read-only argument paths.** The ownership reader stopped at the
protection operation inserted for a `#ro` formal. [The corrected projection](../../verification/phase3/P3GeneralTraceQualifier.lean)
retains the actual argument's loan identity without granting permission
to write or release it. [Source and permission checks](../../verification/phase3/P3GeneralTraceQualifierCases.lean)
cover aliases, repeated arguments, reversed argument order, mutation and
attempted release. The two new `.read` examples also pass locally in Thor.

**Combining qualifiers and contracts.** A writable borrow permits
mutation. It does not require it. [Effective permissions](../../verification/phase3/P3GeneralTracePermissions.lean)
now intersect a written `.write` with the selected formal's read-only
mode after resolving the original clauses. This changes no ownership
transfer, exclusive obligation or result origin. [Controls](../../verification/phase3/P3GeneralTracePermissionCases.lean)
cover mixed permissions, aliases and wrapper calls. Four local tests
also check an actual write and a failed promise in the enclosing caller.

**Mixed ownership from source.** [Selection](../../verification/phase3/P3GeneralMixedSelection.lean)
derives helper bodies, signatures and branch plans from one prepared
file. A caller and its slice procedures [share a heap](../../verification/phase3/P3GeneralMixedMachine.lean).
[Passing a row](../../verification/phase3/P3GeneralMixedFacts.lean) keeps the
ticket captured at the original header read. Moving the header array
preserves that borrow. Replacing the ticket cannot refresh it.
[Coverage](../../verification/phase3/P3GeneralMixedCoverage.lean) requires a
history for every plan. [Prefix safety](../../verification/phase3/P3GeneralMixedPrefixes.lean)
and named cleanup are separate conclusions. [Five programs](../../verification/phase3/P3GeneralMixedCases.lean)
exercise nine plans, including allocation refusal, a two-destination
transfer, a write before transfer and a borrow across growth. Controls
cover omitted cleanup, a stale row, repeated names for one debt and an
invalid second path. The formal build, run and vet observations use
the same extension of the source relation.

**Known disagreement.** Thor accepts the pre-transfer borrow and
two-destination, returned-view and forwarded-owner programs. In the list,
table, growth and projected-row cases it rejects the
read of `rows[0]` during caller ownership checking. The formal rules
permit those live borrows. The equivalent Odin programs printed `12`
then `39` in checked, assertion-disabled and unchecked builds. Keep
the difference visible for the later compiler review.

All 63 local contract comparisons, 25 row comparisons and 93 supporting
tests passed, including comparisons that preserve known disagreements.
The Lean rebuild and dependency audit checked 27,922 theorem declarations.
The workspace matched 2,323 Lean and fixture inputs.
The translation inventory matches 94 rules and 1,123 registered tests.
See `slots-contract.log`, `slots-test_row_.log`, `slots-native.log`,
`product-handoff-observed.log` and `df-*.log` under
`dist/validation/phase3-proof-sheet`. The completion guard still refuses
the full claim. No changes to shipped Thor or vet.

**Stored rows across growth.** [The source connection](../../verification/phase3/P3GeneralTraceRowSource.lean)
now obtains the destination slot, prior list, stored ticket and row from
each admitted indexed transfer. [A live header](../../verification/phase3/P3GeneralTraceRowHeader.lean)
uses the list owner's ticket, then the transferred row's ticket. For
every live index, [relocation](../../verification/phase3/P3GeneralTraceRelocation.lean)
preserves the logical path and row authority. No ticket or receipt makes
the old header readable again. [Tests](../../verification/phase3/P3GeneralTraceGrowthCases.lean)
follow two lists, all nine stores in a growing list and the eight rows
moved during growth. They change positions, tickets and observation time.

**Borrow history review.** Two formal clauses were too
weak or used the wrong source path. An exclusive view now permits a
second use through the view and detects an owner access before its
last use. A promised view must descend from an advertised argument,
preserve its ticket and occupy the projected region. See the
[contract definitions](../../verification/phase3/P3GeneralAgreement.lean)
and [changed histories](../../verification/phase3/P3GeneralLoanControls.lean).
The local comparison confirmed repeated use through a view and
rejection of a competing owner read before its last use. Both direct
indexing and a helper read point to the later use of the view.

**Flat call review.** [Source execution](../../verification/phase3/P3GeneralDebtCalls.lean)
now supplies the actual invocation, endpoints, continuation and flag identity.
[Frame checking](../../verification/phase3/P3GeneralDebtFrame.lean) covers
borrowed arguments, exclusive access, conditional take and consume,
fresh or moved results and caller receipts. A later release or onward
transfer discharges the caller's receipt. A returned value alone does
not. [Controls](../../verification/phase3/P3GeneralDebtControls.lean) alter
the flag, release count, transfer, ownership ticket and continuation.
The [15 borrow examples](../../verification/phase3/P3GeneralLoanCases.lean)
and [13 further examples](../../verification/phase3/P3GeneralDebtCases.lean)
cover 45 dynamic calls to annotated procedures. For each observed
contract the spec derives `Agreement.Holds` and `Agreement.accounts`.
This includes two calls to one procedure with opposite guard results.
The test with only an unreachable contract counts zero visits.
These results cover the recorded executions. They leave open arbitrary
inputs, other possible executions and compiler correspondence.

**Callback values.** [The copy rule](../../verification/phase3/P3GeneralCallbackBinding.lean)
relates a source value to the new typed binding used for assignment,
an argument or a return. The destination receives the same specialization
or nil. Its declared signature must accept the source signature. Lean
checked that copies compose and retain a well-formed target. A regression
rules out recovering purity after a copy through a procedure type,
including typed nil. Four local `thor check` cases agreed. This extends
the resolved rules. It does not derive all candidates or captured
environments from the original syntax.

**Compile-time calls.** For a resolved call, [the layout rule](../../verification/phase3/P3GeneralFoldLayout.lean)
combines the requirements of the component types. Slices and dynamic
arrays require runtime backing, including inside records. Contextless
procedures can return fixed results. [Operands](../../verification/phase3/P3GeneralFoldInputs.lean)
include specialization values and captures. Each reachable cell must
be available, including the backing of a non-nil empty view.
[Routing](../../verification/phase3/P3GeneralFoldRoute.lean) reuses ordinary
argument placement. All written groups keep their order, including
unknown runtime values. Only missing positions select defaults.
Enclosing constant names refer to the selected specialization.
[Selection](../../verification/phase3/P3GeneralFoldCall.lean) links the winning
header to the ordinary call table and runs the same body. A required
constant cannot fall back to a runtime call on missing input.
[Delivery](../../verification/phase3/P3GeneralFoldResult.lean) relates the
actual host reply to a constant, discarded result or runtime value.
A parent sees the logical result before runtime copying, subject to
`#runtime`. Repeated deliveries into the same growing caller heap
cannot share writable storage. The same command options select the
same rule for build, run and vet.

[Effect coverage](../../verification/phase3/P3GeneralFoldEffects.lean)
uses the same reachable prefixes as vet. Every attempted operation
counts, even before a later failure. Input writes, external effects,
I/O and opaque accesses must appear in the transitive summary. A
summary missing one of these effects cannot justify staging.
[Negative examples](../../verification/phase3/P3GeneralFoldEffectCases.lean)
include a missed effect on the second branch. [Argument cases](../../verification/phase3/P3GeneralFoldRouteCases.lean)
cover defaults, original spelling, locked parameters and result groups.
[Storage cases](../../verification/phase3/P3GeneralFoldCases.lean) cover
nested types, missing descendants, runtime barriers and independent
delivery. The dependency audit checked 28,125 theorem declarations.
All 38 local compile-time mode tests, four dynamic-result checks and
93 audit, workbench and hygiene tests passed. The 94-rule inventory
still matches 1,123 checks. The completion gate correctly stays closed.

**Original spellings and value positions.** [Controls](../../verification/phase3/P3GeneralFoldRouteCases.lean)
cover duplicate, blank, absent and unknown slots, erased parameters,
callback defaults and grouped values. For `show(pair(), 8)` returning two
values from `pair`, the three values bind in order. The argument texts are
`pair()`, `8` and the empty string. [The local comparison](../../verification/phase3/test_pilot.py)
passed build, run and vet in all three profiles, including the call through
a callback with renamed inputs. The declaration check uses the existing
automatic-parameter rule for foreign conventions, export and entry points.

**Open compiler discrepancy, reserved for correspondence work.**
For `pick :: proc($N:int, x:int, s:>#caller_expression(N))` the call
`pick(1+2,4+5)` should capture `1 + 2`. Thor currently supplies the empty
string. The whole call and the spelling of `x` survive. With
`pick(x=4+5,N=1+2)` both captures agree. Native Odin with `:=` preserves
both forms. Local checks reproduced the difference with assertions
enabled, disabled and unchecked optimized. See `form-native.log` under
`dist/validation/phase3-proof-sheet`. Keep the positional expectation
in `beforeErasure`. Do not adopt the observed loss as a language rule.

**Effects of retained source.** The fold over the existing resolved tree
reads arguments, arms, destinations, loop posts, callbacks and cleanup
uniformly. Only retained source participates. The callee key includes
the substitution. A nested allocator demand precludes automatic ordinary
folding, even in override. A nested `#runtime` marker requires override.
An unverified foreign operation remains ineligible. The machine used for
admissible invocations must agree with the linked body, and a known call
must itself be admitted. [Controls](../../verification/phase3/P3GeneralFoldFootprintCases.lean)
distinguish reading a callback from invoking it, a compiler slot from a
source allocation, and two specializations of the same declaration.

**Latest local checks.** The strict Lean audit checked 31,080 theorem
declarations and their dependencies and compared 2,412 inputs with the
working files. All 94 support tests and 30 focused native tests passed.
They exercise places, visibility, spread, captures, constraints, enums,
shared handles, graph copies, workers, result queries and ownership.
See `constraints-pilot.log`, `paths-pilot.log`, `shared-rules.log`,
`return-frame-pilot.log`, `frame-build.log` and `df-inputs.log`.
The nine previous call tests passed too.
See `candidate-pilot.log` and `named-build.log`. The earlier 16 focused
native tests covered the request and worker rules.
The translation inventory matched 94 rules and 1,123 registered tests.
The separate production completeness check still reports incomplete.
See `formation-check.log`, `conv-check.log`, `field-group.log`,
`df-final.log` and `df-lean.log` in `dist/validation/phase3-proof-sheet`.
The backend discrepancy is separate from these passing checks. See
`defer-sources.json` and `deferCheck.txt` in the same directory.
The new command test switched a compile-time definition twice. Build
and run both produced 7, 4 and 7 despite the opposite definition in the
launch arguments. Vet accepted each configuration and left the source
unchanged. See `request-scope.log`.

Previously 17 focused tests passed.
Three nested value checks include passing a record containing an array
of two callbacks alongside nested slices. Both Thor and Odin printed
`2 7` across all three profiles. See `nested-parts.log`.
The others covered three name visibility, two local conditional, three
permission, three attribute and three target or command checks.
See `input-roles.log`, `attribute-rules.log`, `target-rules.log` and
`target-forms.log` for the last three groups. See `local-when.log`, `scopeTwice.txt`
and `scopeTwiceOdin.txt`.
See `name-rules.log` and `scopeReview.txt`. Four file policy tests, both promotion
tests, both service tests and four zip tests passed. See `source-roles.log`,
`service-pilot.log`, `zip-boundary.log`
and `zipNative.txt` for the separate native comparison.
The previous five command tests and eleven formatting tests passed.
See `promotion-pilot.log`, `resume-pilot.log` and `formatter-dest.log`.
Lean exceeded its recursion depth compiling the list of theorem names.
Compile two lists and traverse both together. The register checks reject
a disconnected list. The final run used the original depth settings.

Earlier, three focused contract tests passed. See `ports-native.log` for field aliases, independent results
and the composition guide. All 12 build, run and vet
layout checks passed using scalar results, 24 and 25 nested fixed
arrays and a record with a recursive slice. The separate 24-record
probe was stopped for resource use. See `depth-pilot.log`, `depthProbe.txt`
and `capacityExample.txt`. Build, run and vet accepted
the required compile-time variadic calls. Run printed `0 2 14 7 7 8`
for empty, single, multiple, named and spread operands followed by
the fixed overload. See `pack-pilot.log`.

The 16 native project tests passed in the package review.
All three commands accepted the recursive helper and pointed to the
original call in the circular version. See `graph-pilot.log`,
`catalog-native.log` and `scope-checks.log` in the local proof sheet.

Previously three focused tests passed across 42 build, run and vet
invocations covering original library bindings, nested slice results and
cross-file host guards. Matching the first of two labels skipped the
unresolved second request. Changing that label produced the expected
diagnostic at the second request in all three commands.
All 93 support tests passed. See `origin-pilot.log`, `position-pilot.log`,
`guard-pilot.log` and `queryChecks.txt` in the local proof sheet.

The previous four focused tests also passed. The
callback tests cover verified readers, writers, forwarding, explicit
writable slots, fixed aliases and reassignable variables. The first
rebuild found a stale model fixture missing the new permission facts.
The corrected fixture passed the recheck.

Earlier, Thor build, run and vet agreed with Odin about alias and
distinct callback types, reordered arguments, overload preference and
ambiguity under all three profiles. Nested and record callbacks also
passed, including rejection of a runtime barrier during required host
execution and evaluation with an explicit override. The [Lean cases](../../verification/phase3/P3GeneralFoldInferenceCases.lean)
also cover contextual defaults, nested projections and scoring penalties.
Earlier focused results are retained separately. The
inventory still matches 94 rules and 1,123 registered checks. The
completion check still declines full verification. The test counts
do not measure the fraction of the language specified. See
`df-lean.log`, `permission-pilot.log`, `active-pilot.log`, `infer-pilot.log`, `query-pilot.log`, `typed-input.log`, `fold-pilot.log`
and `df-latest.log` under
`dist/validation/phase3-proof-sheet`.

**Handoff.** The dependent rebuild and input audit passed. The next
separate question is how to produce the resolved facts and instantiate
the [source equations](../../verification/phase3/P3GeneralSourceEquations.lean)
for arbitrary source. See the [family definitions](../../verification/phase3/semantic-review.md#composition-at-the-resolved-boundary).
The composition theorem assumes the local equations. Distinguish a
resolved source fact, a particular inherited operation and an arbitrary
choice of meaning. Only the last requires a new definition. Keep any
unspecified behavior open. A reader gap alone needs no work here.

For an example of a remaining reader limitation,
[`Surface.Tests.remaining`](../../verification/phase3/P3GeneralPending.lean)
concerns two executable readers in either order. A missing or nil slice
cannot currently pass through the product reader as a backed result.
This is a limitation on evidence, not a blanket source rejection.

**How to measure the remaining work.** Start from the [family questions](../../verification/phase3/semantic-review.md)
and their rule-level side conditions. Separate incomplete definitions
and missing connections from executable coverage. The 83 language rows each have
a restricted source reading. The general reader is directly cited in
74 of them. Of the other nine, three are ownership contracts and six describe
library operations under `basic-*`. The audit prints
this language count separately from the two command policies and nine
compiler operations. Check
`surface_links.rows_by_area` and `uncited_by_area` in the JSON report.
These are review queues. A source example may stop at a missing
interaction even if every relevant row already has a citation.
For instance, the nested slice literal, ordinary iteration and
spreading a row in `comprehensions` now compose. String-valued maps
still prevent a complete observation. Recheck the unchanged sources
after each group of definitions, retain the remaining counterexamples
and distinguish language coverage from production proof discharge.
Do not mark the full definitions complete or start production proofs
on the strength of the inventory.

**Interaction review.** Of 332 registered contexts, 136 combine at least
two language rules. The latest index separates three with at least one
uncited rule, 119 with individual citations and 14 with a citation
shared by every language row in the context. A shared name still needs
inspection. For example, `staticPlaces` checks ordering on specific
assignments, without proving arbitrary combinations. Use
`interaction_review.by_uncited_rule` to prioritize the gaps. Two contexts
(`basic/parallel` and `effect/worker`) still lack direct citations
for workers and parallel mapping. The third (`clause/owns`) lacks
the destination ownership rule. These figures count
missing citations. Even an interaction with separate evidence for
all its rules can still fail to compose. A citation for a source
location now includes access traces. It does not settle
the locations of all mandatory diagnostics or caller metadata.

**Order and exit criteria.** Stages 1–3 supply a shared foundation, the
recursive evaluator and individual resolved rules. During stage 4 a
failing interaction returns to the layer that owns the rule. Repair the
definition there, rerun its tests, and resume the composition audit.
The fixed interpreter covers a growing fragment. A theorem parameterized
by a supplied dictionary or elaboration does not make that fragment total.
Use the registry to track obligations. Use the examples to test the
connections between rules. They cannot establish completeness.

**Stage 4 fixed arrays.** The [operand rules](../../verification/phase3/P3GeneralOperands.lean)
use expected types for nested constructors, evaluate an index once,
and distinguish compile-time length from element access. Whole-array
replacement updates the existing backing, preserving earlier views.
The native calling convention can expose a write through another
argument when a large aligned array is passed by address. The
[proofs](../../verification/phase3/P3GeneralFixedCases.lean) and Mac
tests distinguish one- and two-word snapshots from larger integer
array arguments, including forwarding and computed values. The earlier
`[2]int` display control now has a derivation. For a program with copies,
slices, a deferred read and simultaneous writes, Lean connects all
three command duties to a single observation and access judgment.

The audit checked 661 inputs and 17,266 theorem declarations including
generated ones. The 88 support tests and 14 focused tests passed. Repeated
the record control after extending it to an array of records. Evidence is
in `array-*` under `dist/validation/phase3-proof-sheet`. One test explicitly
distinguishes the [immutable binding and concatenation disagreement](../../verification/phase3/README.md#open-compiler-bug--unrelated-immutable-binding)
from a valid success. An unrelated immutable binding makes build, run
and vet reject constant arrays. A mutable control works. Production
remains unchanged. The full readiness check still refuses approval.

**Stage 4 source checkpoint.** The [fixed interpretation](../../verification/phase3/P3GeneralReference.lean)
separates trees checked with the concrete scalar operations from those
still using supplied dictionaries. All accepting leaves of a fixed
plan require the fixed mode. `fixedMeaning` requires a unique target
for each retained reference and checked shapes for every body.
`Source.reviewed` prevents unknown extension tags even under a
permissive lookup. The register must match all 94 Lean IDs. The
`fixed-*` audit covered 641 inputs and 16,883 theorem declarations.

The new [source rules](../../verification/phase3/P3GeneralSurface.lean)
reuse the independent file, token, signature, precedence and binding
definitions. They create a typed package, without depending on the
output of the shipped compiler. [Checked cases](../../verification/phase3/P3GeneralSurfaceCases.lean)
use the original two-file `linked-recursion` fixture. For build, run
and vet, the reference requires the trace 1, 2, 3, 4, 10, 0 and
proves memory safety under the fixed interpretation. Changing the
file order preserves the result. Removing or duplicating a function,
changing an argument type or changing the input gives a different
derivation or leaves no derivation. A second fixture combines
implicit return, both local binding forms, short circuit and defer.
Both tests passed on this Mac in all three compiler configurations.
The new example also exercises changed conditions and a conflicting
arm type. The combined audit passed for 644 inputs and 16,910 Lean theorem
declarations, including generated declarations. All 88 support tests
passed, including assertion hygiene. The release inventory still
matches 94 rules and 1,123 registered tests. That is a list check.
The example runs comprise 193 preexisting tests, two new ones and a
repeat of linked recursion. See `source-*`, `surface-pilot.log`,
`retained-pilot.log` and `audit-examples-pilot.log` in
`dist/validation/phase3-proof-sheet`. The production completion check
still refuses the incomplete model.

**Stage 4 native numbers.** [Floating](../../verification/phase3/P3GeneralBinary.lean)
defines finite rational conversion, ties to even, subnormals, overflow
and default decimal display. The kernel checks round-trip of the
chosen decimal quantity. A proof of shortest textual rendering is
still outstanding. The new reader settles `fmt.println(3.5)` in either
order for all three commands. The original reader alone remains partial.
The native-number fixture passed across all three profiles. The audit
covered 647 inputs and 16,969 Lean theorem declarations. All 88 support
tests passed. See `native-*` and `decimal-pilot.log` in the same directory.

**Stage 4 constant expressions.** [Untyped](../../verification/phase3/P3GeneralUntyped.lean)
keeps mathematical integer and decimal sums, differences, products,
comparisons, grouping, negation and the sign of zero through a constant
expression. Check range and round at the consumer. The [combined
fixture](../../verification/phase3/fixtures/constant-expressions/main.thor)
gave 1 after cancellation. Moving the operand into a typed local gave
0 under each of the three profiles. Also checked signed endpoints,
invalid operands, retained conditional arms and deferred output. The
five focused tests passed, including ordinary build, run, vet and direct
Odin checks. The audit passed for 649 inputs, 17,055 declarations and
88 support tests. See `constant-*` in the same directory.

**Stage 4 declared types and calls.** [Headers](../../verification/phase3/P3GeneralHeaders.lean)
now build the complete declaration table before checking bodies. The
[formation rules](../../verification/phase3/P3GeneralTyped.lean) use the
same declared type in expressions, typed locals, arguments and results.
Context converts a representable constant, never a mismatched typed
value. The [test](../../verification/phase3/fixtures/typed-signatures/main.thor)
covers both branches of a pure function, forwarded arguments, deferred
output and explicit types. Lean checks all three command obligations
for this fixture, including the access model. This is independent of
whether production vet can establish safety. Here it reports undetermined.
The Mac tests checked the output in all three profiles and direct Odin.
Four changes to valid code produced the expected source locations in
check, build, run and vet. Six focused tests and 88 support tests passed.
The kernel audit covered 651 inputs and 17,083 declarations including
generated ones. See `signatures-*` under the same evidence directory.

**Stage 4 native widths.** [Floating](../../verification/phase3/P3GeneralBinary.lean)
parameterizes conversion, decimal choice and recovery by precision
and exponent range. The declared width follows an argument through
the callee and any returned value. An already typed argument cannot
be implicitly narrowed or widened. The earlier f32 case in `narrow.log`
now has a fixed interpretation. [Controls](../../verification/phase3/P3GeneralBinaryCases.lean)
check the half, single and double boundaries including subnormal
ties and overflow. The [combined case](../../verification/phase3/fixtures/native-widths/main.thor)
includes a deferred negative zero and both directions of tie breaking.
The Mac tests check explicit widths and changed type errors. This does
not prove shortest text, arbitrary runtime operations or nonfinite cases.
The local Lean audit passed with 652 inputs and 17,099 declarations.
All seven focused command tests, the separate array control and 88
support tests passed. The production completeness gate still refuses
the incomplete definitions. Evidence is in `widths-*` and
`array-control-pilot.log` in the same directory.

**Stage 4 named records.** [Layout and projection](../../verification/phase3/P3GeneralRecords.lean)
use the existing plain record catalogue. Declaration dependencies resolve
across files. Type aliases retain identity, separate declarations retain
distinct types, and keyed constructors evaluate in written order. Nested
field writes project bounded regions without acquiring new permission.
[Checks](../../verification/phase3/P3GeneralRecordCases.lean) cover
reversed file order, omitted fields, copies, nested writes, aliases,
duplicate fields, cycles, and ordinary commands. Moving the array of
records into a local also works. Placing the inferred array directly
in `fmt.println` can produce the wrong `any` context in Thor. Keep
that second production discrepancy separate from the expected behavior.
The integrated `record-*` checks covered 666 inputs, 17,303 theorem
declarations, 88 support tests and 16 focused tests. Production
definitions remain incomplete.

**Stage 4 text and local constants.** [Text proofs](../../verification/phase3/P3GeneralTextCases.lean)
connect the finite byte limit, both operand orders and exact repeated
bytes to the expression rule. Local constants remain distinct from
immutable runtime slots. The combined test covers UTF-8 byte lengths,
escaping in arrays, typed parameters and results. Native negative tests
check the location of runtime repetition, negative counts and the byte
limit. The `strings-*` audit checked 669 inputs and 17,326 theorem
declarations. All 18 focused tests and 88 support tests passed.

**Stage 4 result packs.** [General proofs](../../verification/phase3/P3GeneralPackCases.lean)
check the single-producer rule and distinguish temporaries from source
binders. Materialize all RHS values before entering any local. Named
outputs use initialized slots, explicit returns populate those slots
before defers, and bare returns snapshot the slots. Direct deferred
writes to them are outside the valid rule. The three examples cover a
multi-result call, parallel updates, forwarding, early exit, deferred
reads and mixed types. Native controls check four diagnostic sites.
`packs-*` covers 673 inputs, 17,358 theorem declarations, 88 support
tests and 21 focused tests.

**Stage 4 iteration.** The [cycle rules](../../verification/phase3/P3GeneralCycle.lean)
capture a collection once, retain its window and read each element at
its visit. The upper bound of an integer range is evaluated on each
test. Inclusive iteration can exit from the final update without
overflow. A compound update captures its destination once. Native
checks distinguish an empty slice from a zero-length fixed array.
The [proofs](../../verification/phase3/P3GeneralCycleCases.lean) include
local defers, early exits and the earlier array iteration control.
`loops-*` covers 680 inputs, 17,386 theorem declarations, 88 support
tests and 26 focused tests. The readiness check still refuses approval.

**Stage 4 decisions.** The [source decisions](../../verification/phase3/P3GeneralDecisions.lean)
bind the selector once and compose predicates, value arms, ordered
result packs, early returns, switch exits and continuation of an outer
loop. A skipped store still evaluates all destination expressions.
The [proofs](../../verification/phase3/P3GeneralBranchCases.lean)
include the former loop control. Native tests exposed a definition
error. Non-enum integer range cases register the lower endpoint and
only an inclusive upper endpoint for duplicate checks. Interior
overlaps are legal. The older disjoint-range lemma remains useful
only on its narrower domain. The `choice-*` and `choiceextras-*`
evidence covers 688 inputs, 17,427 theorem declarations, 88 support
tests and 33 focused tests. Approval remains closed.

**Stage 4 arguments.** [Declarations](../../verification/phase3/P3GeneralHeaders.lean)
resolve parameter groups and constant defaults before checking any
call. [Calls](../../verification/phase3/P3GeneralOperands.lean) evaluate
written actuals once in source order, then route them to declaration
slots. [Slot order](../../verification/phase3/P3GeneralRoutes.lean) proves
lookup, unique keys and arity for an arbitrary successful reordering.
[Cases](../../verification/phase3/P3GeneralActualCases.lean) include the
previous array omission, named arguments, inferred defaults and
expression metadata, including the empty expression for an omission.
The `params-*` evidence covers 700 inputs, 17,468 theorem declarations,
88 support tests and 43 focused tests. Readiness still fails as intended.

**Stage 4 formatted strings.** [Field evaluation](../../verification/phase3/P3GeneralDisplay.lean)
composes ordinary calls and their defaults with text rendering,
scoped or explicit release and automatic cleanup of print temporaries.
The [proofs](../../verification/phase3/P3GeneralDisplayCases.lean) track
the backing through a header copy. Printing released bytes gives a
failure trace and reading the length alone is safe. The former formatted
call control has a derivation. The `formatref-*` evidence covers 712
inputs, 17,532 checked declarations, 88 support tests and 53 focused
tests. The readiness gate still refuses completion.

**Stage 4 optional results.** The [source rule](../../verification/phase3/P3GeneralFallback.lean)
binds the complete pack before testing its Boolean status. It retains
the written positions of defaults and discards, even when every target
is blank. A propagated failure updates named slots before defers. The
[proofs](../../verification/phase3/P3GeneralFallbackCases.lean) include
the previous loop control and a panic with the original operand spelling
and byte span. Tests also check incompatible masks, types and arity.
The `optional-*` evidence covers 720 inputs, 17,561 declarations,
88 support tests and 64 focused tests. Readiness remains open.

**Stage 4 membership.** [Sequence search](../../verification/phase3/P3GeneralSearch.lean)
runs after capturing both operands. It stops reading on the first hit.
It observes the current backing of a slice, checks owned text on access
and uses lexicographic byte order for strings. Interval tests evaluate
both endpoints once. [Cases](../../verification/phase3/P3GeneralSearchCases.lean)
include the former array control, negation, text prefixes, legacy and
inclusive ranges, changed backing, right-associative integer powers,
short circuiting and incompatible operands. The `search-*` evidence
covers 730 inputs, 17,691 declarations, 88 support tests and 19 focused
tests. The release check continues to refuse approval.

**Stage 4 reader comparison.** The [audit](../../verification/phase3/surface_audit.py)
replays the original files in each flat package with a main.thor.
It checks request preparation in all three modes and compares the
canonical build interpretation. Of 115 packages, 46 selected only a
prior reader, 56 only Surface, and 11 overlapped. The
[11 kernel checks](../../verification/phase3/P3GeneralIntersections.lean)
agree on finite effects, final state and result. This does not prove
agreement for every allowed input, failed derivation or memory history.
The remaining 26 fixture entries need separate setups. The
[control cases](../../verification/phase3/P3GeneralFlowCases.lean)
add loop post clauses, named-result compound updates, multiple printed
arguments, inactive panic paths and discards inside a switch.
`flow-*` covers 735 inputs, 17,727 declarations, 90 support tests
and 17 focused tests. Readiness continues to refuse completion.

**Stage 4 value parameters.** [Specialization](../../verification/phase3/P3GeneralSpecialization.lean)
uses the declaration site and typed integer or Boolean values as the
instance key. The runtime formals exclude the staged parameters. A
finished discovery is stable under a larger derivation budget. The
[tests](../../verification/phase3/P3GeneralSpecializationCases.lean)
keep both arms of a runtime conditional, including the previously
uncovered [value call](../../verification/phase3/fixtures/retained-arm/main.thor).
A static `when` omits an inactive invalid arm. Repeated keys, recursion,
named arguments, out-of-range constants and nonconstant actuals exercise
selection. The `special-*` evidence covers 741 inputs, 17,780 declarations,
90 support tests and 16 focused tests. The scan found 46 prior only,
61 Surface only, 11 agreements and one unresolved flat package. General
type parameters, constraints and arbitrary specialization termination
remain open. Readiness still refuses completion.

**Stage 4 filtered visits.** [Comprehensions](../../verification/phase3/P3GeneralComprehend.lean)
capture the original source or the two bounds before binding the iteration
variables. Named array and slice visits observe changes made by earlier
visits. The [row proof](../../verification/phase3/P3GeneralRows.lean) tracks
the entire sequence of effects, heaps and identities, including skipped
outputs, final order and early transfer. [Command cases](../../verification/phase3/P3GeneralComprehendCases.lean)
cover the previous [membership control](../../verification/phase3/fixtures/member-gather/main.thor),
mutable and protected results, shadowing, explicit deferred release, a
repeated builder and the largest inclusive integer endpoint. Source
coverage here assumes successful allocation for an integer slice.
`collect-*` checked 753 inputs, 17,848 declarations, 90 support tests
and 20 focused tests. Of 128 flat packages, 46 selected a prior reader,
70 selected Surface alone and the same 11 agreed. The readiness check
continues to refuse completion.

**Stage 4 keyed results.** [Construction](../../verification/phase3/P3GeneralComprehend.lean)
selects the result shape before typing the producer and evaluates a map
key before its value. [Key tests](../../verification/phase3/P3GeneralKeyCases.lean)
connect the actual storage image to unique logical keys and last-value
selection before encoding. The previous [map control](../../verification/phase3/fixtures/gather-map/main.thor),
empty maps, set membership, shallow aliases, negative keys and
a dynamic array as an iteration source have command witnesses.
The larger prior `keyed` case also agrees. Table mutation, map
enumeration, growth and arbitrary key types still need wider rules.
`tables-*` checked 758 inputs plus the original callback example,
17,901 declarations, 93 support tests and 25 focused tests. The
readiness check continues to refuse completion.

**Stage 4 wider scan.** The [repeatable comparison](../../verification/phase3/surface_audit.py)
reports 45 prior only, 75 Surface only and 12 finite agreements among
132 flat fixture packages. It lists 26 other fixtures separately.
It also checks the original source files in bundled example directories.
Four select an earlier reader. Of the 24 without an answer, 12 stop at
file syntax, 10 at package declarations, one at file selection and
one on mixed languages. These are the first unresolved judgments only.
The nested demo and configured publish package need distinct setups.
The audit makes no claim about native verification or unrestricted
programs from those counts.

**Stage 4 package values.** Package constants are resolved with types
in a progress-checked work list. Named parameters can preserve constant
string bytes as well as integer and Boolean values. [The bound](../../verification/phase3/P3GeneralGlobals.lean)
proves that no extra passes after the number of declarations can change
the answer, including failure. [Source cases](../../verification/phase3/P3GeneralGlobalCases.lean)
test a forward reference, two file orders, shadowing, static selection,
ordinary checked assertions and a compact program combining repetition,
Unicode, calls and defaults. The full [repetition example](../../examples/string-repetition/main.thor)
runs as a separate observation check and native test. A changed output
was refused. Full-file normalization took over four minutes on the Mac,
compared with seconds for the compact proof. Use the general results and
small interaction proofs in the default audit.
The configuration default applies only within the plain reader. An
explicit override is tested with Thor and excluded by this reader.
The `globals-*` evidence covers 765 inputs plus the original
callback example, 17,944 declarations, 94 support tests and 18 focused tests.
The release gate still refuses completion.

**Composition assessment.** The resolved interpreter composes these
rules recursively, with shared identities, storage and control. Each
positive command witness still needs an independent way to get from
source to the resolved tree. Of 136 small flat packages, 45 select only
a prior reader, 79 select Surface alone and 12 have agreeing finite
observations. Five bundled examples select a reader. Of the remaining
23 plain example packages, 18 first lack package declarations, three
lack file syntax, one needs mixed sources and one needs broader file
selection. Two require another request setup. The next useful boundary
is general imports, signatures and package evaluation, including
generic callbacks and `#run`. Further body and diagnostic gaps can
appear once declarations succeed. Neither a percentage of all Thor
programs nor completion of stage 4 follows from the example counts.

**Stage 4 file imports.** [File imports](../../verification/phase3/P3GeneralImportScope.lean)
use the stage 3 namespace, visibility and selection rules. The formal
reader used to assume that printing required a namespace spelled
`fmt`. Both direct and qualified calls now retain their original
declaration identity. Scope formation rejects ambiguous local imports.
Lookup through a namespace can select only an active public member.
The partial SDK catalogue covers `print` of a string, `println`,
`has_prefix` and `has_suffix`. Wildcard imports require a complete
export list. Uncovered calls and wildcard scopes remain open.

[Command checks](../../verification/phase3/P3GeneralImportCases.lean)
use seven single- and multi-file packages across build, run and vet.
Changing file order preserves file-local aliases. The shadowing test
exposed missing lexical blocks in the source interpreter. Its new rule
runs the block's deferred actions before restoring the outer bindings.
The tests distinguish the wrong order, an extra newline, wrong string
results, an invisible sibling import and incorrect implicit lookups.
The unresolved tests establish absence of an interpretation, without
claiming a particular compiler diagnosis.

The `imports-*` evidence checks 775 inputs and the unedited external
callback sample, 17,996 Lean declarations, 25 focused compiler tests
and 94 support tests. Of the 143 flat fixtures, 86 select only Surface,
45 only a prior interpretation, and the same 12 overlapping packages
agree. The bundled count remains five of 28 with two outside the current
request layout. The 18 first stops previously grouped as package
declarations split into ten import scopes and eight declarations.
The three syntax stops, one mixed-language package and one file
selection are unchanged. Coverage is open.

For the next checkpoint, separate package discovery from compile-time
initialization. Resolve selected call identities before evaluating
a constant. Preserve compile-time effects, recursion and diagnostics,
and distinguish a missing body rule from a wrong program. A reader
count cannot measure coverage of arbitrary expressions, configurations,
error reports or interactions with native code.

**Stage 4 compile-time calls.** Whole-call package initializers share
the [call and instance rules](../../verification/phase3/P3GeneralSurface.lean)
with runtime expressions. The caller's file supplies its aliases.
Pending forward references wait for a pass that resolves another
declaration. The [stability proof](../../verification/phase3/P3GeneralInitializerCases.lean)
shows that the number of declarations suffices for this work list.
The separate bound on evaluation only searches for a finite witness.

[Early evaluation](../../verification/phase3/P3GeneralHostScalar.lean)
covers a closed scalar subset. Check the shapes and allowed operations
in every retained body, including untaken branches. Use the ordinary
control machine and demand policy to compute the result. A successful
computation entails a finite observation, one reference-free return,
no emitted effects and the initial shared state. The resulting typed
literal can feed other initializers. Search exhaustion, a cycle, a trap,
missing calls, observable output and wrong return shapes give no result.
This does not establish purity for arbitrary source or justify the
scheduler's inputs in the general case.

An attempted string control exposed a distinction between the ownership
and materialization rules. The compiler rejects a borrowed string
literal returned by a `fn`. A `proc` can return that literal. Leave
string-returning pure functions outside this path until their ownership
has been established. The regression tests exercise both outcomes.

The `init-*` evidence checks 783 inputs plus the original callback file,
18,038 Lean declarations, 31 focused tests and 94 support tests. The
148 flat fixture packages break down into 91 Surface only, 45 prior
only and 12 with equal finite observations. Five bundled examples still
reach a reader. Of the 23 pending single-directory requests, ten first
need imports, four package declarations, three file syntax, three
signatures, one file selection, one mixed sources and one body or
instantiation. The two other projects still require different setups.
The shift in three signatures also reflects identifying demands before
looking up their targets. It does not establish that those calls work.

Next examine ordinary declarations without initializers, constant
array extents and staged versus runtime expressions. Keep project
discovery, larger SDK interfaces, generic signatures, callbacks,
other configurations and exact rejection behavior visible. The broad
coverage condition remains open.

**Stage 4 declarations and retention.** The [declaration rules](../../verification/phase3/P3GeneralSurface.lean)
give each typed local its own storage, even for grouped zero
initialization. Resolve fixed local extents with the constant evaluator,
including discharged calls from the package. Runtime data, negative or
unrepresentable extents and explicit uninitialized storage do not
supply a zero. [Runtime barriers](../../verification/phase3/P3GeneralRetention.lean)
retain evaluation once, including its exits and effects, and exclude
the operation from the closed host evaluator. The [controls](../../verification/phase3/P3GeneralDimensionCases.lean)
exercise altered observations and unsupported or ill-typed combinations.

The `dims-*` evidence checks 792 inputs plus the original callback file,
18,143 Lean declarations and 94 support tests. The 155 flat fixtures
include 98 Surface only, 45 prior only and 12 with equal observations.
Six of 28 single-directory bundled requests reach a reader. Two Surface
traces agree with expected output, including the original `comptime_modes`.
The 22 outstanding requests first stop at import scope (10), package
declarations (4), signatures (3), file syntax (3), mixed sources (1)
and file selection (1). Nested and configured projects remain separate.

In the initial 53-test run the final standalone `odin run` for
`dims-advanced` exited on signal 11. All preceding Thor profiles and vet
passed. macOS reported the Odin process in `alloc_cstring` during type
generation. The case passed on its own and the unchanged group passed
on rerun. Keep the first log and count this as an unresolved intermittent
toolchain observation. No workaround, modified flags or retry behavior
was added to the tests or command rules.

Next connect generic parameter bindings and callback signatures to
the same reader. Keep the gaps for SDK imports, source discovery,
general type inference, ownership and rejection visible.

**Stage 4 callable values.** [Generic instantiation](../../verification/phase3/P3GeneralGeneric.lean)
distinguishes a type binder on an argument from a value binder on
its name. A call infers plain type arguments after matching positions
and checks repeated bindings. The canonical key contains the declaration
site and ordered type identities. Reading that key back must reconstruct
the same bindings for operands, results and the body. A callback value
can receive its argument types from the expected signature. Check its
result and purity independently. Discovery follows the actual retained
references, including the ones supplied as arguments.

[Mutable slots](../../verification/phase3/P3GeneralTargets.lean) store
a private ordinal in the usual eight-byte cell, with zero reserved for
nil. A kernel proof recovers the original key on every successful encoding
under the same table. Copying a callback saves the current value. Reading
an overwritten place later, even from a deferred expression, observes
its new target. The [tests](../../verification/phase3/P3GeneralSlotCases.lean)
test both orders and deliberately wrong answers. Other controls cover
argument effects, alias chains, cross-file calls, multiple specializations
and invalid, unresolved or mistyped calls. An address-taken body in a
host evaluation must pass the same checks as a direct target.

The [original files](../../verification/phase3/P3GeneralBundledCases.lean)
for `pure_callbacks` and `implicit_returns` now have build, run and vet
witnesses in the partial source model. The `poly-*` evidence covers
811 inputs plus three bundled sources, 18,241 Lean declarations, 67
focused native and callback tests and 94 support tests. The separate
original-source rerun includes the new pending witness. Of 166 flat
fixtures, 107 select Surface alone, 45 select only the earlier readers
and 14 have matching observations. Eight of 28 flat bundled requests
select a reader, including four with checked Surface observations.
The next gaps by first stop are import scope (10), package declarations
(4), file syntax (3), file selection (1), mixed sources (1) and parameter
signatures (1). Nested and configured projects still need different
requests. This is a comparison set, not a measure of language completeness.

Next use the SDK's actual exports and contracts at the file boundary.
Keep complex substitution, captures, function type conversions, external
callbacks, mixed value and type parameters, ownership, configurations and
required errors open. These checks do not establish arbitrary inference
or prove that a native address has the model's internal representation.

**Stage 4 library lookup and slice effects.** [Module availability](../../verification/phase3/P3GeneralImportScope.lean)
depends on the resolved collection roots. A shadowed SDK collection,
a missing runtime and a local package named like a standard module
cannot acquire a built-in operation by spelling. Only the complete,
tested public name list for `thor:basic` admits a wildcard here.
The other projections support specific lookups. Binding a name
does not supply the operation's semantics. Different qualifiers for
the same package work when the names exposed in the file are distinct.

[Integer slice services](../../verification/phase3/P3GeneralSequence.lean)
share the ordinary place model. Sum loads in index order with native
word wrap. Reverse reads each pair before writing either endpoint.
Both use the actual window, including offsets and permissions. A short
reversal never accesses the backing. Default positional basic printing
uses the shared rendering rules on supported arguments. Custom controls
and formatters remain open. [Positive examples](../../verification/phase3/P3GeneralSDKCases.lean)
and [negative controls](../../verification/phase3/P3GeneralSDKLimits.lean)
test binding provenance, collisions, a read-only sum, aliasing through
a subslice, exactly-once calls and unchanged short ranges.

The `sdk-*` evidence checks 822 inputs plus three original bundled
sources, 18,293 Lean declarations, eight focused native checks, six
additional library tests, two altered traces and 94 support tests.
Of 173 flat fixtures, 114 select Surface alone, 45 select only earlier
readers and 14 have equal finite observations. Eight of 28 ordinary
bundled requests select a reader. All ten previously blocked at imports
reach a later check. First unresolved judgments are now package
declarations (9), signatures (3), bodies or instantiation (3), file
syntax (3), file selection (1) and mixed source (1). The two differently
configured projects remain outside this experiment.

Next work on package declarations, including aggregate field types,
independent compile-time collections and decorated declarations. The
interpretation of SDK bodies, procedure and type constraints, mandatory
rejection, full command configurations and project discovery remains
partial. The coverage criterion stays open even if an executable
example moves past its previous stop.

**Stage 4 dependent package constants.** The [package work list](../../verification/phase3/P3GeneralHeaders.lean)
now carries all unresolved declarations forward to expression checking.
A call can appear inside a larger expression. An assertion consumes a
row only on a proved true Boolean. Cycles, effectful callees, disabled
evaluation and incomplete typing remain open. The [host rule](../../verification/phase3/P3GeneralHostScalar.lean)
uses the same visits as runtime iteration. Its outer bare comprehension
produces a fixed integer array with the filtered extent. The [delivery
proof](../../verification/phase3/P3GeneralMaterialized.lean) relates its
items and size to the observed, reference-free host result and initial
shared state. Signed remainder uses truncation for a known nonzero
integer divisor. Fixed array aliases retain independent value semantics.

The `initval-*` checkpoint covers 841 inputs plus three original bundled
files, 18,386 Lean declarations, 94 support checks, [15 command examples](../../verification/phase3/P3GeneralConstExprCases.lean),
three changed traces and [17 controls](../../verification/phase3/P3GeneralConstExprLimits.lean).
The 15 native tests compared checked, assertion-disabled and unchecked
release output, vet and standalone Odin. Of 188 flat packages, 129
select Surface alone, 45 only an earlier reader and 14 agree. The number
of covered bundled projects remains eight of 28. The first missing rule
moved from declarations to signatures for pure_calls and to a body or
generic instance for comprehensions. Seven examples still stop on
package declarations. This leaves compile-time flattening, further
element types, arbitrary effect checks, file selection and the other
domains above open.

**Stage 4 file selection and header sites.** The [directory rule](../../verification/phase3/P3GeneralSourceFiles.lean)
checks filename suffixes, then reads build tags ahead of the body. An
explicit file bypasses directory suffix selection. The command here
does not include test mode. Active non-selection directives remain
open. Masking the prologue preserves source length and all bytes from
`package` onward. [Agreement](../../verification/phase3/P3GeneralFileAgreement.lean)
establishes the same positive selection and package offset when the
earlier reader also decodes the header. The converse for unsupported
tags and the full filesystem walk are outside this proof.

The `pick-*` evidence checks 853 inputs plus three original bundled
files, 18,416 Lean declarations, [three command fixtures and target controls](../../verification/phase3/P3GeneralFileCases.lean),
seven earlier native regressions, 94 support tests and a repeat of 25
audit and hygiene tests including the new fixture-discovery check.
The 191 flat fixtures include 132 Surface alone, 45 earlier alone and
14 with equal observations. Of 28 ordinary bundled examples, eight
still have a reading. The first unresolved judgment for or-else-lists
moved to import scope. The two no_alloc examples reach an unsupported
active file policy. The remaining first stops are package declarations
(7), signatures (4), bodies or instantiation (4), file syntax (1) and
mixed language (1). The two other project configurations are separate.

**Stage 4 embedded slice headers.** [Record rules](../../verification/phase3/P3GeneralRecords.lean)
now keep the allocation, generation and offset of a referenced integer
slice through record construction, projection, storage and copying.
A zero-length header can be displayed without reading a nonexistent
element. The [field proofs](../../verification/phase3/P3GeneralFieldProofs.lean)
bound header replacement by the enclosing record and track restrictions
through nested projections. Immutability covers the reachable headers
on that path. It does not freeze a separate writable alias. Replacing a
protected header in a mutable copy by a writable view refines only that
slot in the sequential continuation. Earlier copies keep their permissions.

The [command cases](../../verification/phase3/P3GeneralFieldCases.lean) cover
padding, omitted initializers, nested copies, fixed arrays, swaps, calls,
results and field replacement. The Mac passed 15 tests including the 11
new valid fixtures and five modified programs with diagnostics checked at
both sites. The reader scan found no changes to the 191 existing readings.
All 11 additions have a Surface reading. The bundled slice_access example
now gets through its struct declaration and stops in the signatures.
The `rr-*` checkpoint passed the dependency audit of 18,557 Lean
declarations, 866 inputs plus three original example files, 95 support
tests and the 94-rule inventory. The 202 flat fixtures comprise 143
Surface alone, 45 earlier alone and 14 in agreement. Of 28 ordinary
bundled cases, the same eight have readings. First stops for the
others now include six package declarations and five signatures.
The production completeness gate still refuses certification.

**Stage 4 procedure views.** [Direct calls](../../verification/phase3/P3GeneralGeneric.lean)
can check a retained procedure again for the subset of inferred slice
parameters supplied through protected aliases. The key retains declaration
identity and formal order, including for recursive calls. Each `#ro` or
`#mut` qualifier applies to its own name in a group. The returned
permissions must agree with the retained returns and resolved call.
A name omitted by a blank destination still occupies a result slot.
See the [proofs](../../verification/phase3/P3GeneralViewProofs.lean) and
[command tests](../../verification/phase3/P3GeneralViewCases.lean).
Generics combined with inferred protection, escaping references through
other aggregates and joining distinct permission paths remain open.

**Disagreement.** When a two-slice result is bound with `a, _ :=`
and the first result is read-only, the compiler rejects the writable
alias at the right position. In two probes it also emits an incorrect
assignment-count message, including after `or_panic`. The paired read-only
binding succeeds. See `test_viewcall_restrictions` and
`test_viewcall_keep_protected_result` in the [Mac tests](../../verification/phase3/test_pilot.py).
No compiler change is included in this definition pass.

The `q-*` checkpoint passed 18,621 Lean declarations with their
dependencies, 881 inputs plus three bundled files, 95 support tests,
a repeat of 26 audit and hygiene tests with the expanded report and
15 Mac regression tests. The latter cover 13 positive programs, two
read-only controls and nine modified programs. No prior reading changed
in the scan. The 215 flat fixtures include 156 Surface alone, 45 earlier
alone and 14 in agreement. Eight of the 28 ordinary bundled programs have
a reading. The other two bundled configurations remain separate.

The [reader report](../../verification/phase3/surface_audit.py) now lists
sibling declarations that independently fail in the same environment.
For the four signature stops it identifies seven of 18 signatures.
For the five body stops it identifies nine of 15 retained declarations.
It does not extrapolate to unchecked bodies, generic instantiations or
syntax that failed earlier. The `slice_access` program now passes all
seven signatures. The two procedures containing `copy` and `main`
remained open at that checkpoint.

**Stage 4 — overlapping writes and borrowed arguments.** The
[copy rule](../../verification/phase3/P3GeneralSequence.lean) reads the
whole shorter extent before writing. The [interval proofs](../../verification/phase3/P3GeneralCopyProofs.lean)
allow either ordering of offsets into one backing, self-copy and empty
ranges. They preserve the untouched prefix, suffix and byte length. A
`fn` may copy a slice input into local storage. A `#mut` requirement is
checked at the call even though the body still receives a protected
parameter. [The command proofs](../../verification/phase3/P3GeneralCopyCases.lean)
cover successful default allocation, cloning and cleanup on integer
slices. A source rule for returning an owned slice from a pure helper
remains open. The [slice guide](../slice-access.md) now agrees with the
compiler on the need for explicit allocation or forwarding an owned result.

The Mac suite passed 22 programs, two qualifier controls and ten negative
variants with source spans checked under ordinary build, run and vet. The
integrated `cp-*` checks passed 906 inputs plus three bundled files,
18,749 Lean declarations with dependencies and 99 support tests. The
release floor still lists 94 rules and 1,123 tests. The incomplete
production definitions still fail the readiness check, as intended.

**Coverage correction.** The [observation check](../../verification/phase3/P3GeneralReplayChecks.lean)
now uses the original request when checking the ownership-contract
fixtures, requires every generated history to agree and distinguishes
negative decisions from execution. All 237 flat fixtures yielded a
finite result, 177 through Surface alone, 40 through earlier readers
alone and 20 with equal observations through both. All 20 agreements
are also [kernel checked](../../verification/phase3/P3GeneralIntersections.lean).
There are 26 separate fixture setups.

At the `cp-*` checkpoint four of 28 ordinary bundled requests replayed with the expected output.
They are `comptime_modes`, `implicit_returns`, `pure_callbacks` and
`string-repetition`. Earlier counts of eight included `big_comptime`,
`big_numbers`, `big_operators` and `big_runtime`. Their `thor:big`
dependency is missing in the one-directory model. All four run on the
Mac. A modeled rejection for that reason cannot establish successful
execution. Of the 24 open cases, the first stop is package declarations
in six, bodies in five, missing dependencies in four, signatures in
four, file selection in two and syntax, import scope and mixed inputs
in one each. Keep `demo` and `publish` separate. The two copy procedures
in `slice_access` now pass. Only `main` of its seven bodies still stops.

**Stage 4 — installed packages and exact arithmetic.**
The installed collection now has its own directory inventory. Direct
numeric owners, checked replacement, text parsing, signed and unsigned
conversions and ordinary numeric specializations use the shared state.
The local command tests passed on 17 small programs and the unchanged
`big_runtime` and `big_operators` examples. Ten negative variants passed
source-span checks on build, run and vet. Every positive test checked
the executable and `thor run` in checked, assertion-disabled and
unchecked optimized builds, vet and unmodified standalone Odin.
[The proofs](../../verification/phase3/P3GeneralBigProofs.lean) cover
the header codec across supported sizes, fresh storage before release,
zero representation and failed replacement. [Command cases](../../verification/phase3/P3GeneralBigCases.lean)
apply the same interpreter to each input. [Controls](../../verification/phase3/P3GeneralBigLimits.lean)
test original package identities and reject incorrect observations.
Empty or incomplete readings do not count as diagnostic proofs.

The integrated `bn-*` checks passed 928 inputs plus five bundled files,
18,958 Lean declarations with dependencies and 100 support tests. The
scan found a finite observation on each of 254 flat fixtures. Surface
alone accounted for 194, earlier readers for 40 and both agreed on 20.
Six of the 28 ordinary bundled requests match their expected output.
First stops for the other 22 are seven bodies or instances, six
package declarations, three signatures, two file selections and one
each in syntax, constant initialization, import scope and mixed inputs.
The 26 separate fixture setups and two separate example configurations
remain outside this single-directory scan. No production credit changes.

**Stage 4 — local host execution and constant values.** The
[host evaluator](../../verification/phase3/P3GeneralHostScalar.lean)
now consumes typed exact values and returns their canonical digits.
[Local requests](../../verification/phase3/P3GeneralSurface.lean) and package
initializers close over the same reachable declarations. A local
`#run` requires a resolved direct call and a closed expression. An
argument can contain another request. The host checks both arms of
runtime conditionals. No call may use a runtime variable in place of
a constant. [The witness](../../verification/phase3/P3GeneralLocalHost.lean)
requires a finite host execution with no output, unchanged shared state
and no references in the returned value. Each discard in a loop consumes
its position without introducing a lexical name.

[Source cases](../../verification/phase3/P3GeneralLocalCases.lean)
and [controls](../../verification/phase3/P3GeneralLocalLimits.lean)
cover arithmetic over exact constants,
nested calls, a pure callback, a host result copied at runtime,
closed loops and cleanup. Eleven programs passed direct executable
and run comparisons under three build configurations, vet and standalone
Odin. Seven diagnostic edits have matching ranges across build, run
and vet. The integrated `hr-*` checks passed 941 inputs plus six bundled
files, 19,064 Lean declarations and dependencies, 100 support tests
and the unchanged release floor. The production readiness check still
refuses completion.

**Recorded disagreement.** Change `product :: proc` to `product :: fn`
in [the factorial case](../../verification/phase3/fixtures/staging-hostloop/main.thor).
The model executes the closed loop and returns the same observation.
The current compiler rejects `Integer(i)` because its function checker
cannot track the new allocation on each visit. The CLI test requires
that precise diagnostic while the gap remains. If accepted, it requires
the correct output in all three configurations. The proof establishes
the behavior of this example in the reference, without establishing
a universal ownership result for loops.

The updated scan reports finite observations for 264 flat fixtures.
Surface alone accounts for 202, earlier readers for 40 and both agree
on 22. The new pair of agreements is kernel checked. `big_comptime`
brings the bundled total to seven of 28. The 21 open first stops
are seven bodies or instances, six package declarations, three
signatures, two file selections and one each in syntax, import scope
and mixed inputs. Separate configurations are unchanged.

**Stage 4 — local records and embedded numeric owners.** The
[layout](../../verification/phase3/P3GeneralRecords.lean) gives local types
a declaration identity and keeps the source spelling for display.
Immutability uses the current type environment. Field initialization
retains direct numbers by value. A whole record copies the headers.
A projected numeric destination can change its own ticket and release
its backing, never the parent allocation. [The header proofs](../../verification/phase3/P3GeneralEmbeddedProofs.lean)
account for native offsets, ticket identity and generation. The logical
digits occupy a separate allocation. This does not expose or verify
the private representation of Odin's arbitrary precision backend.

[Ten packages](../../verification/phase3/P3GeneralEmbeddedCases.lean) have
ordinary command witnesses, including the full `big_numbers` example.
The Mac tests checked the 64-bit layout, output in all three configurations,
run, vet and standalone Odin. Nine invalid source edits have diagnostic
and span checks. Three [lifetime controls](../../verification/phase3/P3GeneralEmbeddedLimits.lean)
prove a reachable invalid access at the exact original site when a
shallow copy is read or destroyed after release or replacement. No native
execution of those invalid paths is required. A direct copy made before
release remains valid. The integrated `ag-*` evidence covers 953 inputs
plus seven bundled files, 19,126 Lean declarations with dependencies,
12 focused tests and 100 support tests. The scan counted 273 finite
flat fixtures, split between 211 from Surface alone, 40 from earlier
readers alone and 22 matching overlaps. Eight of 28 bundled packages
have matching output. Twenty remain open, including six body or instance
stops. The release floor holds and the readiness gate remains closed.

**Stage 4 — exact number fields.** [Conversion and layout](../../verification/phase3/P3GeneralDecimal.lean)
now serve both the resolved rules and the source evaluator. A numeric
value is captured before evaluating its width. The field accepts a
native integer width only and checks its mathematical value before
narrowing. A width outside the signed machine range traps at the width
expression. [Lean checks](../../verification/phase3/P3GeneralNumericFields.lean)
show that the mathematical conversion is defined exactly for the accepted
specifications, with explicit precision for rational general notation.
This statement does not promise sufficient memory to allocate the result.

The old definition applied numeric signs, precision and zero padding
to exact string fields and forced decimal punctuation for alternate
fixed and general output. Native checks and the formatting rules
distinguish text, numeric conversion and unit separation. The corrected
definition selects a binary unit before rounding and preserves wide
native integers without conversion through a smaller word.
[The command witnesses](../../verification/phase3/P3GeneralNumberCases.lean)
cover all 12 fixtures. [Changed outcomes](../../verification/phase3/P3GeneralNumberLimits.lean)
test duplicate and skipped calls, rounded carries, sign, truncation,
invalid edits and the live frame at both width traps. The `nf-*` evidence
checks 970 inputs plus seven bundled files, 19,476 Lean declarations
with dependencies, 13 focused tests including nine diagnostics and
100 support tests. The release floor is unchanged. Of 285 flat fixtures,
223 use only Surface, 40 use only earlier readers and 22 overlap and
agree. The bundled set stays at eight matching and 20 open.

**Stage 4 — source locations.** [The comparison](../../verification/phase3/surface_audit.py)
now identifies original imports, declarations and signatures. When a
procedure body fails, it also tries top-level statement prefixes in
the original environment. The statement after the longest successful
prefix is a hint. It need not itself be wrong. The reader still judges
the complete program. The `ft-*` scan adds 28 locations across 16
of the 20 open bundled packages. The other four stop at selection,
mixed source or syntax. Removing just the new fields yields exactly
the previous `nf` report. Tests cover file identity, UTF-8 boundaries,
CRLF and consistency with the failed stage. All 102 support tests
passed, the floor held and the readiness check still refused completion.

**Stage 4 — slice storage.** The [literal reader](../../verification/phase3/P3GeneralSurface.lean)
now distinguishes a mutable or runtime local from an immutable literal
of known integers. [Image frames](../../verification/phase3/P3GeneralStaticBacking.lean)
are private to a run. The declaration site and its specialization select
one backing, shared through repeated and recursive calls. User headers
have neither write authority nor the release ticket. A local unwinds
after its defers. Empty literals have the native nil header. The
[command examples](../../verification/phase3/P3GeneralLiteralCases.lean)
include an immutable result and subview that remain valid after return.
[Negative proofs](../../verification/phase3/P3GeneralLiteralLimits.lean)
require a feasible trace at the exact access site for seven violations.

**Production disagreement.** The compiler emitted static data for both
returned immutable constants. The execution pass in vet expired the
backing at block exit and returned 3. The correction queries the same
storage decision as lowering. Only a directly modeled integer literal
can use it. Each execution retains its own table of declaration identities.
It cannot justify a write or a release. Other literal views still expire.
The added command tests check storage and output separately from the
compiler's diagnostic locations.

**December 20 review.** Reversing just the source patch reproduced all
five prior input hashes. The four files in the runtime verdict group
cover source selection, allocation and exit, literal formation and copy,
and element assignment. The fifth, `readonlydata.rs`, queries the existing
eligibility rule. No release dispatch, search limit, theorem statement,
proof body, routing or coverage floor changed. The review updates only
those five file entries and the resulting manifest digest. The Part C
check passed with 100 proved, four conditional and 51 reserved.

```text
e1886c3bb989fa7d2d3aa017d8bd3672cdbd748cdb3efabae0844044f8a73cc2
```

**Local checks.** The normal `thor` command on this Mac now uses the
tested binary. Six positive and ten negative vet controls gave the expected
verdict and exit code. A regular build and run also passed. All 30 bundled
examples reported safe with no reported leaks in the default configuration.
This tests the compiler separately from the independent definitions.
All 283 targeted regressions, 18 command tests and 102 support tests
passed. The floor held and readiness still correctly refused completion.
The regression for an escaping static slice reads both values directly.
Importing `core:fmt` in the same test also introduced a separate unverified
SDK initializer when assertions were disabled. Tests with output still
exercise the import.

**Computed lengths.** The [operand](../../verification/phase3/P3GeneralComprehend.lean)
for `make([]int, n)` now uses ordinary typed expression evaluation.
A call providing the length runs once, after control reaches the expression.
The [memory rule](../../verification/phase3/P3GeneralSequence.lean)
previously allocated a block even for zero bytes. The default Odin runtime
returns nil there. The rule now agrees for both make and an empty clone.
A real zero-length subview retains its address. A negative length can pass
the static checker. The checked runtime traps at the call. The
[general proofs](../../verification/phase3/P3GeneralCopyProofs.lean)
separate those outcomes, a representable positive extent and an opaque
overflow step. Five source cases and four invalid edits passed focused
checks. In the standalone parameter-length case the production vet
judgment is still undetermined. The reference observation and a compiler
safety verdict are separate checks.

**Combined comparison.** All 24 command tests and 102 support tests
passed after both slice changes. The 22 added fixture packages have
finite observations. All 285 previous routes and observations stayed
unchanged. In the resulting 307 packages both readers agree on 23,
the earlier reader alone handles 40 and the new one alone handles 244.
These are examples. The independent bundled scan still checks eight
outputs and leaves 20 requests open. Of the latter, seven first stop in
a body or specialization, six at package declarations, two at signatures,
two at file selection, and one each at syntax, imports and mixed source.
`demo` and `publish` require separate configurations. The hint for
`slice_access` moved from line 44 to the slice of records on line 98.
`imports` now reaches `sorted`. In `scoped_owners` the first stop moved
from signatures into the procedure body. There are 29 hints across 16
bundled requests. A hint helps locate a missing rule and carries no proof
credit.

**Integrated checks.** The clean Phase 3 rebuild checked all 621 modules
and 19,630 theorem declarations including generated ones. The audit matched
995 inputs and the seven additional bundled source files. The resulting
comparison agreed byte for byte with the incremental pass. The separate vet
proof run checked 34,475 theorems, all four generated Rust tables and
the Odin guards. All 405 samples agreed, including 16 unsafe and eight
undetermined verdicts among the 80 three-way decisions.
Local evidence is in `sl-*` under `dist/validation/phase3-proof-sheet`.
The original coverage criterion remains open.

**Stage 4 — returned slices.** The [origin judgment](../../verification/phase3/P3GeneralDelivery.lean)
distinguishes a constructed result, a scheduled cleanup and an
unsettled obligation. The [proofs](../../verification/phase3/P3GeneralDeliveryProofs.lean)
show that descending through a finite graph finds a closed subset within
one more pass than the number of initial candidates. They also show why
a direct transfer cannot discharge an unrelated debt. The scope marker
preserves the actual header. A writable view alone cannot establish
release authority. A caller may still attempt the wrong cleanup.

The [examples](../../verification/phase3/P3GeneralDeliveryCases.lean)
cover direct construction, protected and writable inputs, cloning,
named and implicit transfers, recursive calls, packed results with
discards, loop exits and evaluation of print arguments before reading
their current backing. The [controls](../../verification/phase3/P3GeneralDeliveryLimits.lean)
separate nine failed derivations from eight modeled invalid accesses
with actual traces. The checker on this path is intentionally partial.
Pure multiple-slice results, reassignable headers, general heap graphs
and explicit allocator responses are still open.

All 29 command tests and 102 support tests passed. The 27 valid programs
matched their expected outputs in three build profiles, with direct
execution, through `thor run` and with standalone Odin. Compiler diagnostics
matched the nine edits on build, run and vet. Only vet was invoked for
the three invalid lifetime controls in the command suite. Keep the
reference safety result separate from the current vet verdict. The
exploratory vet run left 23 of the 27 positive examples undetermined.
The model also locates invalid release attempts on returned borrows
where the compiler's vet verdict was undetermined.

Across 334 flat fixtures both readers now agree on 25, the earlier
one alone handles 39 and the general reader alone handles 270. The
only change among the original 307 was `owners` reaching agreement.
The additional overlap is `owncall-implicit`. The eight matching bundled
outputs and 20 open requests are unchanged. The 26 hints across 16
requests now point to `make([dynamic]int)` on line 15 of `scoped_owners`
and a helper taking a pointer on line 36 of `pure_calls`. Neither advance
closes the whole example. Keep `demo` and `publish` separate.

The integrated dependency audit covered 625 modules, 1,026 source and
fixture inputs and 19,795 theorem declarations including generated ones.
The seven external bundled sources matched. The full production check
continues to report incomplete definitions. See `ow-*` under
`dist/validation/phase3-proof-sheet` for the local evidence.

**Stage 4 — dynamic integer arrays and argument timing.** The
[shared rule](../../verification/phase3/P3GeneralGrow.lean) keeps a
separate header and backing generation. The
[proofs](../../verification/phase3/P3GeneralGrowProofs.lean) recover
the same header after a copy and cover sufficient capacity, preservation
when shrinking and the loss of old views on replacement. A scoped
variable releases its current backing on exit. The
[examples](../../verification/phase3/P3GeneralGrowCases.lean)
distinguish the scalar and spread growth policies, a copied slice and
a retained header address. An ordinary scalar parameter captures
`len(a)` before a later append. Odin can pass the length word by
address to `fmt.println`, which observes the updated value. Retaining
an address must evaluate its index only once.

The 44 new programs and unmodified `scoped_owners` matched output
when built and launched directly, through `thor run` and in standalone
Odin. Build and run covered all three profiles. Two edits matched the
compiler diagnostics at the offending operand in build, run and vet.
The 46 command tests passed. A further vet-only test covers the six
[invalid transitions](../../verification/phase3/P3GeneralGrowLimits.lean).
The reference locates stale views after append and reserve, self-spread
after a move, reading an expired header copy and two duplicate cleanup
attempts. The Mac vet verdict was undetermined in all six. No invalid
lifetime case was run as native code. Four checked trap examples
separate invalid sizes, an out-of-range element and an empty pop.

All 334 earlier flat readings and observations stayed unchanged.
Across 378 fixtures both readers agree on 26, the original reader
alone handles 39 and the general reader alone handles 313. Nine
bundled outputs now match. The sole advance is `scoped_owners`.
There are 19 open single-directory requests with 25 source hints
across 15 of them. Keep `demo` and `publish` separate. The 102 support
tests, translation floor and integrated audit passed. The audit
checked 1,074 inputs, eight external bundled sources and 20,002 theorem
declarations including generated ones. See `grow-*` under
`dist/validation/phase3-proof-sheet`. The production completeness
check still reports open definitions.

**Stage 4 — scalar addresses and helper effects.** The model now
borrows an integer or Boolean place without its release ticket.
Caller-owned slice literals retain their backing until the scalar
result arrives. A scoped allocation pays for its own cleanup only.
These rules also compose in closed `#run` requests. The
[source theorem](../../verification/phase3/P3GeneralHelperProofs.lean)
proves every reachable ordinary helper satisfies the structural effect
check, including through recursion. This uses all retained edges,
including dormant branches. The proof does not assert termination
or replace the access and lifetime judgments.

**Corrected model error.** The executable rule loaded a compound
destination too early. With `x := 5` and a helper that sets `x` to 9
and returns 3, `x += change(&x)` gives 12 while `x = x + change(&x)`
gives 8. The new rule and capture theorem require both operands once
in written order before loading the place. This agrees with the
[arithmetic rule](../../verification/phase3/P3GeneralArithmetic.lean)
and the compiler.

All 55 [positive cases](../../verification/phase3/P3GeneralHelperCases.lean)
matched direct execution and `thor run` in three profiles and standalone
Odin. The 18 edits matched the rejection and source span on build, run
and vet. A separate vet-only test covered the six invalid lifetime
[controls](../../verification/phase3/P3GeneralHelperLimits.lean).
The model locates each invalid transition. Current Mac vet reported
four definite lifetime findings and two relocation uncertainties, with
an overall undetermined verdict on all six. No invalid lifetime case
was executed natively. A trap test retains the index effect before a
failed address computation.

The 378 prior flat readings and observations are unchanged. Of 433
fixtures, 26 agree across both readers, 39 are covered by the original
alone and 368 by the general reader alone. Nine bundled outputs match
and 19 remain open. Both `pure_calls` and `extrema` now stop in constant
initialization. There are 22 source hints across 13 other requests.
Keep `demo` and `publish` separate. The 102 support tests, translation
floor, byte checks on 1,133 inputs and eight external sources, and
integrated audit of 20,292 theorem declarations passed. See `ptr-*` in
`dist/validation/phase3-proof-sheet`. The full production check still
reports incomplete definitions.

**Stage 4 — finite binary operations and fixed equality.** The
[arithmetic rules](../../verification/phase3/P3GeneralFloatOps.lean)
round typed operations at the operand width and use exact ratios for
untyped decimal expressions. The
[proofs](../../verification/phase3/P3GeneralFloatProofs.lean) give an
independent specification of nearest-even selection for a scaled
square root, prove uniqueness and check the width and canonical
representation of a restored host value. Tests cover the exponent
calculation, subnormals, ties, width conversions, both signed zeros and
unsupported results on skipped and reached paths. No complete IEEE
or native SDK conformance theorem follows.

**Two corrected model errors.** A direct ordinary library call in a
mandatory initializer needs authorization. `K :: math.sqrt(9.0)`
cannot inherit permission from an unrelated `#run`. The same call can
run in a known pure body. Separately, fixed-array comparison can keep
a stored operand's address through the evaluation of its right side.
For `a := [4,5]`, if `change(a[:])` writes 8 to the second element and
returns `[4,5]`, then `a == change(a[:])` yields false. An earlier
independent copy yields true. Direct Odin agreed in checked and
optimized builds. Keep the target ABI distinction between a parameter
passed by value and an indirectly passed array.

**Validation.** The [command proofs](../../verification/phase3/P3GeneralFloatCases.lean)
cover 49 new fixtures and the unchanged `pure_calls` example. All 50
matched the executable and `thor run` in three profiles. Mac vet
reported 31 safe including `pure_calls` and 19 undetermined. The
[negative cases](../../verification/phase3/P3GeneralFloatLimits.lean)
and compiler tests include 19 invalid edits with expected diagnostic
fragments and spans on build, run and vet. All 433 prior fixture
observations are unchanged. Of 482 flat fixtures, 26 agree across
both readers, 39 use the prior reader alone and 417 the general reader
alone. The bundled count rose to ten matching outputs and 18 open
requests. Keep `demo` and `publish` separate. There are 22 source
hints across 13 requests. The integrated check covered 20,266 theorem
declarations including generated auxiliaries. Byte checks on 1,186
inputs and nine external sources, 103 support tests and the translation
floor passed. A formatting proof now reduces just its own operation
under the existing limit. The production gate still reports incomplete
definitions. See `fp-*` in `dist/validation/phase3-proof-sheet`.

**New standalone disagreement.** The unchanged direct Odin check
passed on 43 inputs. On `pure_calls` and six smaller programs, Thor
used a checked procedure in a private SDK mirror through an
`ODIN_ROOT` override. With just the agreed collection paths Odin
cannot find that member of `core:math`. The independent
[SDK reproduction](../../verification/phase3/standalone_sdk.py)
exits with failure on all seven. The ordinary regression separately
checks the missing declaration, emitted call and mirror. Keep this
compiler discrepancy visible for the production work. The standalone
requirement has not changed.

**Stage 4 — ordered reductions.** The [new rule](../../verification/phase3/P3GeneralExtrema.lean)
uses the ordinary argument evaluator. Fixed expansion captures a value.
The final slice argument captures a header, with the contents read at
the reduction. Only a slice supplies an optional status, even if a
preceding scalar guarantees a nonempty set of candidates. Untyped
seeds convert at the chosen element type. Local declarations shadow
the builtins and qualified math calls need a resolved import.
[Lean](../../verification/phase3/P3GeneralExtremaProofs.lean) proves the
result belongs to the input and bounds every candidate for arbitrary
nonempty sequences of signed platform integers. Other proofs distinguish
empty and seeded calls, finite signed-zero ties, borrowed text, effects
and the time of the slice read.

**Validation.** The [command proofs](../../verification/phase3/P3GeneralExtremaCases.lean)
connect 27 new fixtures and the unchanged `extrema` example to the
three ordinary command duties. Local build, executable and run tests
passed for checked, assertion-disabled and unchecked optimized profiles.
All 28 outputs matched direct Odin with collection paths only. The
27 new fixtures gave 15 safe and 12 undetermined vet verdicts.
[Controls](../../verification/phase3/P3GeneralExtremaLimits.lean) cover
six wrong observations and 12 invalid edits. All 12 reported the expected
source span and error fragment in build, run and vet. The earlier 482
fixture observations were unchanged. Of 509 packages, 26 agree in both
readers, 39 use the prior reader alone and 444 the general reader alone.
Only `extrema` changed among the bundled inputs. Eleven have a matching
output, 17 are open and two need separate configurations. The
integrated dependency check covered 20,535 theorem declarations
including generated auxiliaries. Byte checks covered 1,217 inputs
and ten external sources. The 103 support tests and the translation
floor passed. The readiness check still reports incomplete production
definitions as required. See `ext-*` in `dist/validation/phase3-proof-sheet`.

**Stage 4 — owned strings and SDK calls.** The
[retained result rules](../../verification/phase3/P3GeneralDelivery.lean)
cover formatted text, empty text, explicit clones, aliases, checked
forwarding, selection, named ownership and early cleanup. The host now
takes a [byte snapshot](../../verification/phase3/P3GeneralLabelProofs.lean)
and releases the original window before publishing a result. A hidden
borrowed arm can no longer pass through an owned return. The overlap
test caught a separate defect in the older reader. It charged an empty
literal as borrowed storage and attempted to free it. Both readers now
distinguish a literal from a zero-length allocation and agree on the
empty result. [Controls](../../verification/phase3/P3GeneralLabelLimits.lean)
substitute a borrowed nonempty literal and change alias and cleanup
order. The previous `decisions` case now runs through both readers.

[Service calls](../../verification/phase3/P3GeneralSequence.lean) resolve
through the file-local import environment. A sorted copy uses a live
integer window and fresh storage. The [proofs](../../verification/phase3/P3GeneralSortProofs.lean)
cover signed ordering, multiplicity, round-trip bytes for arbitrary
signed words, partial parsing and overflow. The integer conversion
keeps the last valid prefix on failure. Named arguments run in written
order before positional binding. Destructuring and optional fallback
observe the status. The [tests](../../verification/phase3/P3GeneralSortCases.lean)
and [controls](../../verification/phase3/P3GeneralSortLimits.lean)
also cover sibling visibility, shadowing and malformed arguments.

Mac command tests passed for 64 new fixtures and the original
`switch_comparisons` and `imports` programs. These compare checked,
assertion-disabled and unchecked optimized execution, vet and standalone
Odin with collection paths. All 36 invalid edits had the expected
diagnostic spans in build, run and vet. The comparison found 49 equal
observations on the common domain, 38 earlier-only and 486 general-only
across 573 flat fixtures. Thirteen of 28 flat bundled programs have
matching output, 15 lack an observation and two further configurations
remain separate. The dependency audit checked 21,153
theorem declarations, including generated auxiliaries. Byte checks covered
1,287 inputs and 12 external bundled programs. The 103 support tests and
the translation floor passed. The production readiness gate still
reports incomplete definitions. See `sort-*` and `label-*` in
`dist/validation/phase3-proof-sheet`.

**Stage 4 — retained allocation policy.** [Selection](../../verification/phase3/P3GeneralSourceFiles.lean)
keeps the origin of `#+vet no_alloc`. [Headers](../../verification/phase3/P3GeneralHeaders.lean)
carry the file or procedure restriction to the declaration site.
The [effect rules](../../verification/phase3/P3GeneralAllocation.lean)
inspect retained operations, deferred actions, recursion, sibling files,
concrete specializations and stable local callback assignments. The
[graph proof](../../verification/phase3/P3GeneralAllocationProofs.lean)
characterizes the accepted roots for every finite graph. A failed
policy check entails a path to an allocation or an unresolved operation.
Either prevents a successful reading. Only the first is an allocation
demand. The proof covers the extracted graph and the gate in the
reference reader. General extraction fidelity and the shipped compiler
remain separate obligations.

Command tests and [positive cases](../../verification/phase3/P3GeneralAllocationCases.lean)
exercise the original `no_alloc` source and 45 new fixtures. The
[controls](../../verification/phase3/P3GeneralAllocationLimits.lean)
separate two malformed attributes from 29 retained effect failures.
Local build, run and vet returned the expected primary spans for all
31 edits. All 55 pre-existing allocation tests passed. A host string
published to a runtime binding now receives owned storage. A static
binding retains literal bytes. An explicit delete must count as a
potential allocator action, even when its operand came from the caller.
The reference rules now distinguish it from retirement of compiler
slots and model a direct `delete(make([]int, n))` at cleanup time.

The first comparison exposed a lost reading for `label-cleanup`.
The obligation for a string survives an intervening scalar binding.
[Frame proofs](../../verification/phase3/P3GeneralLabelProofs.lean)
preserve it across retirement of an unrelated slot. Replaying the
complete set restored agreement for `label-cleanup` with no other
changes to the prior 573 fixture results. Of 618 flat fixtures, 62
give equal observations in both readers, 38 only in the earlier reader
and 518 only in the general reader. Fourteen of 28 flat bundled
programs now give the expected output. Only `no_alloc` changed
classification. `demo` and `publish` still need separate configurations.
The audit now distinguishes import lookup from attribute attachment.
`parameter_contracts` stops at the unsupported `@(vet_ignore={.pure})`
attribute on line 35. `no_alloc_io` reaches the `core:os` import.

The Lean dependency check covered 21,693 theorem declarations including
generated auxiliaries. Byte checks covered 1,340 inputs plus 14 source
files from 13 bundled programs. All 105 support tests and the translation floor passed.
The 27 audit tests and source comparison also passed after correcting
the attribute hint. All four owned-string command groups passed again,
including the repaired cleanup and host publication controls. The
production readiness gate correctly stays open. See `eff-*` in `dist/validation/phase3-proof-sheet`.

**Coverage index.** `python3 -m verification.phase3.definition_audit --json`
now includes `surface_links`. At this checkpoint 55 of 94 rule rows
in 24 of 41 families directly cite the general source reader. Broader
model proofs, tests and reader evidence in other namespaces are separate.
Three links were restored to existing trap, sequence indexing and
implicit return tests. Of the 39 rows without direct citations, 28
describe partial source readings, nine concern implementation and two
concern the vet commands. This index helps locate missing links. No
row earns completeness from a citation.

**Stage 4 — strings inside records.** A field holds a header. Assigning
or copying the record leaves the backing alone. [Storage](../../verification/phase3/P3GeneralTextHeader.lean)
uses a persistent read-only image for inline bytes and retains the
existing backing for a runtime string. A zero-initialized header means
empty text. [The codec](../../verification/phase3/P3GeneralTextHeaderProofs.lean)
preserves byte count and storage generation without giving a borrowed
projection write or release permission. [The write proof](../../verification/phase3/P3GeneralWriteProofs.lean)
recovers the complete written value at any in-bounds offset, given
positive pointer width and intact references in the source. It also
connects string field stores directly to subsequent projections.

[22 examples](../../verification/phase3/P3GeneralTextHeaderCases.lean)
cover mixed fields, arrays, named aliases, nested copies, assignment,
field evaluation order, UTF-8, deferred reads and function arguments.
[Controls](../../verification/phase3/P3GeneralTextHeaderLimits.lean) include
12 source changes with no successful reading, three wrong observations
and four reachable invalid reads in the formal machine. All 12 edits
failed at the expected diagnostic spans in local build, run and vet.
I corrected the diagnostic test helper to use UTF-8 byte offsets,
including a span after `café`. All 17 other affected test groups passed.
A separate conversion of `"π"` to an integer in `caption-alias`
also highlights the following comma in all three commands. Keep the
end of that compiler diagnostic open. The test helper cannot repair it.

The compiler also accepts the [additional return case](../../verification/phase3/fixtures/caption-return/main.thor).
The reader still needs field-level ownership transfer and cleanup for
a freshly formatted label returned inside a record by a `fn`. Keep
the unsupported result separate from a proven rejection. All 23 sources
passed ordinary command tests including checked, assertion-disabled and
unchecked optimized build and run, vet and standalone Odin. The compiler
reported undetermined on the vet runs. The positive source proofs and
these compiler verdicts concern different claims.

The comparison retained all 618 previous fixture routes and observations.
Of 641 inputs, 62 agree on both paths, 38 use the earlier reader,
540 use the general reader and the additional return stays open.
Fourteen of 28 flat programs still have matching output. Both
`default_callbacks` and `rust_migration` now reach signature selection
past the `Person` and `Snapshot` declarations. The missing signatures
are `sorted` with its generic default comparator, and `explicit`,
`captured` and `seconds` with type parameters or an SDK type.
The `demo` and `publish` configurations remain separate.

The dependency audit checked 21,856 theorem declarations including
generated auxiliaries. Byte checks covered 1,368 inputs plus 14 source
files from 13 bundled programs. All 105 support tests passed and the
translation floor still matches 94 rules and 1,123 tests. The readiness
gate correctly reports incomplete production definitions. See `br-*`
in `dist/validation/phase3-proof-sheet`.

**Stage 4 returned records.** The [delivery checker](../../verification/phase3/P3GeneralAggregateDelivery.lean)
starts a pure function with no owned inputs. Local aliases refer to a
common origin. All normal returns must account for outstanding origins
and establish ownership of each supplied string or integer slice field.
A direct recursive edge requires all candidate bodies to pass. A nil
field needs no release. A copied record refers to the same generation
and release ticket as its source. Only explicit cleanup of an owned
header can use the ticket. A second release or a subsequent byte access
must fail. Deferred deletion selects the final header.

The first draft rejected two valid repeated owners. [Pure delivery](../../verification/phase3/P3GeneralPromotion.lean)
now handles repetitions in declaration order. If a pure result includes
the same backing twice, the second field gets independent storage. A
procedure return can still preserve the alias. The paired row tests
observe this difference by changing one element. The [general proofs](../../verification/phase3/P3GeneralAggregateDeliveryProofs.lean)
cover revocation, distinct generations after copying, the outstanding
obligation on both branches and the body check on a pure producer.

[26 new programs](../../verification/phase3/P3GeneralAggregateDeliveryCases.lean)
cover ordinary copies, nested returns, recursion, unnamed and named
results, mixed fields, deduplication, and late binding on cleanup.
The [controls](../../verification/phase3/P3GeneralAggregateDeliveryLimits.lean)
exercise 13 rejected edits, 15 reachable failures at specific access
sites and four incorrect alternative outputs. Only the formal machine
runs the lifetime violations. The 13 invalid declarations were tested
for error text and spans in build, run and vet. All five local command
groups passed, including the previous string fields, all three build
profiles and unmodified standalone Odin. Vet reported undetermined
on the 26 new sources. The independent definitions do not grant
production vet credit.

Of 667 focused fixtures, 62 give equal observations through both
readers, 38 use the earlier reader alone and 567 use the general
reader alone. The only previous outcome that changed is
`caption-return`, now handled by the general reader. All bundled
observations and first stops are unchanged. Fourteen of 28 flat
examples have matching output. Two more need separate configurations.
The inventory covers 94 rules and 332 contexts. Only 55 rule rows
directly cite the general source reader, with partial coverage.

The dependency check covered 21,780 theorem declarations including
generated auxiliaries. Byte checks covered 1,400 inputs and 14
files from 13 bundled programs. All 105 support tests passed and the
translation floor matches 94 rules and 1,123 tests. The readiness
gate still reports incomplete production definitions. See `rt-*` in
`dist/validation/phase3-proof-sheet`.

**Stage 4 explicit type arguments.** [Parameter binding](../../verification/phase3/P3GeneralHeaders.lean)
distinguishes `$T: typeid`, `x: $T` and `$N: int`. The first requires
a type in the correct source position. The second infers a type from
a value. The third supplies a compile-time constant. [Routing](../../verification/phase3/P3GeneralOperands.lean)
associates names before removing compile-time positions. A type
argument is resolved in the caller, type-dependent defaults in the
specialization. Named ordinary arguments retain their written order.
The host, runtime and callback checks share the [key decoder](../../verification/phase3/P3GeneralGeneric.lean).

I found a gap in the model on `f(int,4)` with a staged integer and
an omitted default of type `T`. The old staged path required a written
value at every position. The same runtime routing now handles staged
and ordinary calls. The [proofs](../../verification/phase3/P3GeneralTypeProofs.lean)
show that a common successful key implies the same value arguments
and the same types for every variable. Removing type and value slots
retains operand order, source sites and uniqueness.

The [40 new sources](../../verification/phase3/P3GeneralTypeCases.lean)
include dependent constants, width distinctions, nominal record types,
recursion, callbacks and host evaluation. The [controls](../../verification/phase3/P3GeneralTypeLimits.lean)
include invalid signatures, missing arguments, bad keys and deliberately
incorrect output and event order. All 19 bad source edits raised the
expected errors at the expected spans under build, run and vet.

For all 40 sources, the built executable and `thor run` produced the
expected output under checked, assertion-disabled and unchecked release
settings. Standalone Odin matched without source edits. Native vet
reported 16 safe and 24 undetermined, each checked independently of the
output. Sixteen earlier test groups passed again.

All 667 previous focused observations and reader selections stayed
unchanged. Of 707 total, 62 agree across both readers, 38 use the earlier
reader alone and 607 use the general reader alone. Fourteen of 28 flat
bundled programs still have matching output. In `rust_migration` the
signatures of `explicit` and `captured` now resolve. The only unresolved
signature is `seconds` with its `time.Duration` input. This does not
establish the nested body of `captured` or the rest of that project.

The audit found a stale dependency on the previous staged-call helper.
It now checks type association, constant selection and removal of the
compile-time slots separately. The updated audit checked 21,961 theorem
declarations including generated auxiliaries, 1,443 inputs and 14 files
from 13 bundled programs. All 105 support tests passed. The translation
floor still matches 94 rules and 1,123 tests. The production readiness
check still reports incomplete definitions. Evidence is in `ty-*` under
`dist/validation/phase3-proof-sheet`.

**Stage 4 lexical groups.** [Nested declarations](../../verification/phase3/P3GeneralEnclosure.lean)
are collected at each procedure body's outer scope. Constant dependencies
can resolve forward but must make progress. A child sees its own
parameters, the group's statically checked constants and its visible
declarations. A parent's runtime variables are absent. A sibling can
be called before its declaration. A package procedure cannot acquire
a caller's local bindings.

Each level retains the enclosing specialization under a separate tag.
Lookup checks both source site and enclosing substitution. Direct and
indirect calls, host requests and discovered instances share that
identity. The [proofs](../../verification/phase3/P3GeneralLexicalProofs.lean)
recover the two parts of the key, establish separation and parameter
shadowing, and check the static environment inherited by siblings.
The model now also handles finite binary-to-integer casts through
type parameters and truncates the rounded value toward zero. It
leaves an unrepresentable result open. Explicit Boolean conversions
do not relax implicit argument checking.

The [70 positive programs](../../verification/phase3/P3GeneralLexicalCases.lean)
include the nested type conversion from `rust_migration` at both
integer and floating types. The native output from build and run
matched across all three profiles. Standalone Odin matched without
edits. Vet reported 33 safe and 37 undetermined. The native checks for
24 invalid edits confirmed the error and span in build, run and vet.

Local declarations now use the same calling convention as package
declarations. Under the modeled ABI, a two-word argument observes its
earlier copy across a write through an alias. A larger argument passed
directly can observe the updated backing. Both effects survive the
move into a local declaration. The signature and record layout proofs
now select the same enclosing key as body discovery. A negative
control reverses two catalogues for the same source site, with
different field types, then removes the matching entry.

**Open compiler comparison.** The [pureLocal and pureDirect controls](../../verification/phase3/P3GeneralLexicalLimits.lean)
change the inner `proc` of `nested-bridge` to `fn`. Reading an
outer `$N:int` in `return x+N` produces 5 and 8 in the model. All three
commands reject the reference to `N` and the expression `x+N`, with or
without `#run`. Passing the same constant explicitly succeeds. A local
constant also works. This remains a disagreement about the checked
function. Reading a parent's runtime variable from a local procedure
is independently invalid. The [comparison test](../../verification/phase3/test_pilot.py) records both diagnostic spans
and checks the result if the compiler succeeds.

Both readers together now give finite observations on 777 focused
sources. All 707 older observations and reader selections stayed
unchanged. There are 62 matching observations in both readers, 38 in
the earlier reader alone and 677 in the general reader alone. Fourteen
of 28 flat bundled programs match. The first uncovered declarations
and statements for those programs did not change. In particular
`rust_migration` still stops at `seconds`, with a distinct SDK type in
its signature. Two more bundled requests need separate configurations.

The final dependency check covered 22,276 theorem declarations including
generated auxiliaries. The byte check covered 1,517 inputs and 14 files
from 13 bundled examples. The 105 support tests, 19 earlier native
groups and seven assertion-hygiene tests passed. The translation
floor matches 94 rules and 1,123 tests. The full readiness gate still
reports incomplete production definitions. Evidence is in `nest-*`
under `dist/validation/phase3-proof-sheet`.

**Stage 4 nominal scalars.** [The scalar rules](../../verification/phase3/P3GeneralScalars.lean)
separate the declared identity from the representation used to store a
scalar. Forward aliases, file-local SDK names, generic keys, named
results and staged values preserve that identity. The [proofs](../../verification/phase3/P3GeneralNominalProofs.lean)
cover representation agreement, fixed-width wrapping, canonical bytes
after successful decoding, signed division into seconds and nanoseconds
and the disjoint identities of package declarations and SDK types.
The decoder rejects embedded references. No universal encoding and
decoding inverse is claimed. The model keeps typed constant range
errors distinct from runtime wraparound. A mutable local occupies a
slot and compound updates capture the destination before the right
operand and read the slot after that operand.

[Cases](../../verification/phase3/P3GeneralNominalCases.lean) and
[controls](../../verification/phase3/P3GeneralNominalLimits.lean)
include two files importing the same type under different names,
unrelated types with the same layout, changed results, signed zero,
small floating values, integer limits and exact duration text. At
±9,007,199,254,740,995 ns, rounding seconds and the signed remainder
separately gives ±9,007,199.254740994 seconds. Converting the whole
nanosecond count first gives a different result.

The 68 new native programs passed ordinary build and run comparisons
in checked, assertion-disabled and unchecked optimized configurations.
Vet reported 31 safe and 37 undetermined. The 37 edited sources failed
at the checked spans. In two edits an analysis limitation is reported
before a missing import name or wrong argument type. Preserve that
diagnostic limitation. The `nominal-timed` case reproduces the private
SDK mismatch in `core:time` as well as the seven earlier `core:math`
cases. The strict standalone check still fails on those eight inputs.

The two readers give 845 finite focused observations. Of these, 62
match in both, 38 use the earlier reader alone and 745 use the general
reader alone. No previous selection or observation changed. The
bundled comparison stays at 14 matching and 14 open flat requests,
plus two separate configurations. The first uncovered construct is
now `return auto_cast value` in `rust_migration` and the `Kind` enum in
`switch-results`. The audit has 55 rows in 24 families directly citing
the general reader, out of 94 rows in 41 families. Citations are
partial evidence. Full source coverage is still open.

The command proof uses canonical file order. A separate test
reverses the already prepared files and obtains the same typed
result, while the loader refuses that order as a command witness.
The kernel checked 22,672 declarations with dependencies, including
generated auxiliaries. The byte comparison covered 1,590 inputs and
14 files from 13 bundled examples. The 105 support tests, the updated
28-test definition audit and seven assertion-hygiene tests passed.
The translation floor matches 94 rules and 1,123 tests. The full
gate still reports incomplete production definitions. See `nm-*` in
`dist/validation/phase3-proof-sheet`.

**Earlier native regression groups.** The six positive groups
and type argument rejections passed. In the lexical rejection group
the initial `mixedcap` build correctly identified `unknown`, then
reported a backend SIGTRAP in Odin `dev-2026-10:8169255b9`. The
result was 133 instead of the required 1. Both rejection groups
passed without edits on a separate rerun. Five more isolated Thor
builds and five direct Odin builds of the same source text all
returned 1 with the expected error. The cause remains undetermined.
Keep this failure visible and retain the strict exit-code test. See
`nm-previous.log`, `nm-rerun.log` and `nm-mixedcap.log`.

**Stage 4 enum layout.** [Resolved integer enum fields](../../verification/phase3/P3GeneralEnumLayout.lean)
advance from the last declared value. An explicit assignment resets
the counter, even after the maximum representable code. Successful
formation preserves the names in order and checks uniqueness and range.
Numeric values may repeat. The lookup theorem characterizes the first
matching name or the absence of any name, including an unlisted zero.
Use this ordered list when the reader starts processing enum types.
The model takes already evaluated explicit initializers. It does not
yet evaluate named dependencies or resolve `.member` against a context.

The ordinary enum test compares Odin and Thor under three build
profiles and checks five invalid changes with build, run and vet.
The independent local comparison covered 19 cases in checked and
unchecked Odin. The kernel checked 22,692 declarations and their
dependencies. The input check covered 1,591 files and the same
bundled sources. The 83 workbench, audit and assertion-hygiene tests
passed and the release floor is unchanged. The 845 focused source
observations and bundled results are from the previous checkpoint.
The enum layout has no new source coverage credit. Evidence is in
`em-*` under `dist/validation/phase3-proof-sheet`.

**Stage 4 enum, mixed record and field promotion checkpoint.** The
[header rules](../../verification/phase3/P3GeneralHeaders.lean)
evaluate integer members with earlier members in scope. The body
reader handles qualified names, contextual selectors and conversions.
[Coverage](../../verification/phase3/P3GeneralEnumProofs.lean) depends
on the set of declared codes, so renaming, permuting and adding aliases
cannot change exhaustiveness. Display still chooses the first name.
An exhaustive result switch on an unnamed code without a default
traps at the switch. A default handles such codes but does not make
a nonpartial switch exhaustive over missing declared codes.

[Inline fields](../../verification/phase3/P3GeneralInlineScalar.lean)
link stored descriptors to semantic types. Recovery requires the
correct width and no hidden references. [Promoted parameters](../../verification/phase3/P3GeneralUsingCases.lean)
distinguish read-only value projections from borrowed places on a
pointer. A borrowed field sees whole-record replacement and writes
through another alias. Leaving the callee does not retire the field.
The source rule restricts pointer promotion to plain inline fields.
General using statements, broad shadowing, reference-bearing records
behind promoted pointers and arbitrary constant expressions remain open.

The 97 new positive programs passed the ordinary Mac command tests,
including checked, assertion-disabled and unchecked optimized builds,
run, vet and standalone Odin. The shipped vet reported 85 safe and
12 undetermined. The latter were `numeric`, `qualified`, `doubled`,
`generic`, `stage`, `type`, `aliasrecord`, `fhalf`, `large`, `delayed`,
`genericrec` and `mixed`. The kernel checked the examples and
[changed outcomes](../../verification/phase3/P3GeneralEnumLimits.lean).
A changed outcome test requires a finite result at the same replay
bound as its positive counterpart. An incomplete run cannot pass it.
The 29 invalid edits were refused by the reader. The compiler tests
checked the cause and source bytes on build, run and vet separately.
One additional example stays open. In `enum i16 {high = 32767, next}`
the host toolchain returns 32768 for the constant converted to int
and −32768 through a stored enum. It rejects the explicit 32768
initializer. The reference requires representability and leaves the
implicit overflow without a reading. Do not infer a rejection from it.

All 845 previous observation and selection results are unchanged.
Of 942 focused packages, 63 match in both readers, 38 use the prior
reader alone and 841 use the general reader alone. Fourteen of 28 flat
bundled requests still have matching output. Two other configurations
remain separate. The audit has 56 direct language citations in 25
families. The newly cited `names-using` row covers parameters only.
The Lean audit checked 23,088 declarations with dependencies and
the input comparison verified 1,694 files. Nine earlier native groups,
seven assertion-hygiene tests and 106 support tests passed. The
translation floor is unchanged. The full gate still reports incomplete
production definitions. See `ek-*` in `dist/validation/phase3-proof-sheet`.

**Stage 4 — grouped constants and skipped stores.** The
[group rule](../../verification/phase3/P3GeneralConstantGroups.lean)
chooses a single active arm in the incoming environment. The declarations
in that arm then join the ordinary work list. A sibling can refer to a
later sibling or to another declaration that itself depends on an earlier
member. Unresolved dependencies never select the default. Each group
opening and each binder contributes one unit to the resolution budget.
The [proofs](../../verification/phase3/P3GeneralGroupProofs.lean) cover
source positions, ordering, arity, group cost, and independence from extra
resolution passes at local scope. Local groups shadow outer names before
resolution. Blank positions require an initializer but create no binding.

The first proof attempt incorrectly treated directory listing order as
the prepared source order. The revised three-file test checks all six
listings against one filename-sorted package for build, run and vet.
A separate test checks the resolver directly with all six source orders.

[Cases](../../verification/phase3/P3GeneralGroupCases.lean) exercise
nested dependencies, package scope, specialization, different result
arities on inactive arms, parallel assignment and the effects of skipped
stores. [Controls](../../verification/phase3/P3GeneralGroupLimits.lean)
check bad result lists, binding errors, circular selectors and incorrect
outcomes. The reader has results for all 62 new fixtures and all 942
prior observations are unchanged. Fourteen of 28 bundled requests have
matching output. A direct `#config` selector and local type alias groups
remain examples of uncovered syntax.

**Nonreturning arms.** In the source rule, an unshadowed call to
`unreachable()` or a literal-message `panic` or `panic_contextless`
can end the arm without supplying a value or a store. A user procedure
with the same name still goes through ordinary call checking. The
negative controls cover malformed operands, missing result types,
a void procedure shadowing the builtin, and actual trap sites. The
source path still needs general nonreturning signatures, indirect calls
and arbitrary evaluated messages.

**December 21 review.** Section 7 of the [spec](../language-spec.md)
requires a skipped switch assignment to evaluate its destinations once.
The shipped compiler had omitted them on a selected `#switch` break.
With one computed index the count was zero, with two it was also zero.
The production fix shares destination capture with ordinary switch
assignment. Map capture evaluates the key without reading the entry or
inserting it. Generic assignments that already captured their destinations
do not repeat the work. The native control also checks pointer expressions,
negative indices and a selected store. Checked, assertions-disabled and
unchecked optimized runs passed on this Mac.

Compared the original `rust/src/switches.rs` against its prior reviewed
digest. Only that member of the switch group changed. Updated the
release source entry, the two affected Part C input digests and the
review references. The statement inventory, proof tasks, routing and
release floor are unchanged. The Part C check passed with 100 proved,
four conditional and 51 reserved. The current development fingerprint is

```text
755b5caf4eb66d9b1d94b1c94707305fd8e82035dc73528fce908b929034d592
```

**Command checks.** On this Mac all 62 new packages passed build and
execution and `thor run` under three profiles, the ordinary vet verdict
check and a fresh standalone Odin run. All 31 invalid edits were rejected
at the expected source spans by build, run and vet. The first native run
hit an Odin internal assertion in `test_closure_frames_and_pinned_addresses`.
Four isolated repeats and the full 104 switch and index tests passed
unchanged. The cause of the initial failure remains unknown. The 106
support tests passed. The expanded audit and assertion-hygiene suites
passed 37 tests together.

After installing the tested binary, the usual shell resolved `thor` to
`~/Thor/thor`. Build and run printed `[1, 2] 2` for the
two destinations and vet returned undetermined. One destination printed
`[1, 2] 1` in every profile. See `sw-cli.log` and the other `sw-*` logs
in `dist/validation/phase3-proof-sheet`.

**Recheck.** Lean checked 23,374 declarations and their dependencies.
The input comparison verified 1,762 files. The release floor still covers
94 rules and 1,123 tests. The production readiness check continues to
refuse approval. The separate 189 baseline obligations and seven joint
proof questions remain open.

**Reading the totals.** Of 1,004 focused cases, 64 have observations
from both readers, 38 only from the prior reader and 902 only from
the general reader. Since the 618-case checkpoint (`eff-routes.json`),
the count of complete bundled outputs has stayed at 14. Three of the
other 14 now get past package declarations. The first gap for
`default_callbacks` is now signature construction. For
`rust_migration` and `switch-results` it is now inside a function.
The nested `demo` package and configured `publish` request remain
separate. Neither fixture totals nor the first gap in each program
provide a denominator for a completion percentage.

**Previous gap.** The first uncovered source in `switch-results` moved from
the package-level group at line 37 to a switch assignment on line 74.
The same pattern with two integer destinations and a nonreturning arm
now has a reading. For the actual mixed return, a mutable string local
must have an addressable two-word header. Preserve its backing across
assignment. Copying the header does not transfer release authority.
Then check cleanup of an anonymous owner discarded from a result list.
Keep the remaining legal counterexamples visible, including nested
collections and contracts.

**Stage 4 — mutable string headers and blank results.**
[New examples](../../verification/phase3/P3GeneralHeaderCases.lean)
include the unedited `switch-results` package. The package and 67 small
programs passed the Mac profile comparisons. The new rules distinguish
retiring a local slot, releasing its current payload and borrowing the
backing of a record field. A whole local copy can carry the same existing
release ticket. It cannot create a second one. Blank positions keep
their type obligations, evaluate once and clean up selected temporary
strings and integer set literals after evaluating the row. The
[proofs](../../verification/phase3/P3GeneralHeaderProofs.lean) and
[controls](../../verification/phase3/P3GeneralHeaderLimits.lean) check
permission, order, selected arms, scope exit and precise access sites.
Twenty-one bad edits were rejected by build, run and vet. Nineteen
require the expected source span. For two incompatible blank results
the compiler currently points at the other arm. Keep that diagnostic
gap open.

The overlap check caught a real difference in final storage for
`header-blankalone`. The earlier calls reader dropped both results
without the temporary cleanup performed by Thor. Rechecking the two
readers after correcting it restores agreement for that input. A plain
comprehension or manual `f!` string still produces an owned result
even in a discard. Both readers now check this separately.
For the earlier display proof the trace now includes the two local
header slots. The two big-number examples need more steps in their
individual finite executions for slot creation, loads and retirement.
No compiler or vet limits changed.

**Stage 4 — cited access traces.** A [report](../../verification/phase3/P3GeneralTraceLocation.lean)
takes a command with overlays and the normal file selection. If it
succeeds, a reachable failed access ends at the primary site. The
history preserves every preceding site, in order, including duplicates.
Each cited excerpt and its two coordinates come from the exact file
reply used to build the source model. Lack of a complete reading or a
replay ending without such an access cannot establish safety. The
[tests](../../verification/phase3/P3GeneralTraceCases.lean) cover unsaved
helper edits, byte and UTF-16 units, multiple files, multiline spans,
bad offsets, duplicate paths and exhausted replay. The coordinate rule
handles CRLF. The simple token reader still excludes CRLF in the body
and non-ASCII comments. Generated helper maps, caller metadata, mandatory
rejection diagnostics, debugger and TLS correspondence remain separate.

**Recheck.** The corrected overlap test and all 1,071 focused inputs
have a finite observation. The 1,004 previous route and outcome
classifications were unchanged. Seventy now agree in both readers,
38 run only in the earlier one and 963 only in the general reader.
The unmodified `switch-results` was the only change across the 28 flat
bundled requests. Fifteen have matching output and 13 are open. Treat
`demo` and `publish` separately. The comparisons use individual finite
observations and do not establish universal agreement.

Lean checked 23,708 declarations and their dependencies. Input validation
compared 1,834 files, with separate checks for bundled source bytes.
The dependency check now requires the switch reader with separate test
and result rules, the projection and discard functions and the header
read and release operations. The former single-reader wrapper was no
longer on the ordinary path. The 108 support tests passed. After adding
the location proofs the 85 targeted tests including assertion hygiene
passed. The ten discard controls matched the allocation tracker under
checked, assertions-disabled and unchecked release profiles. The floor
still covers 94 rules and 1,123 tests, with no new production credit.
See `mh-*` in `dist/validation/phase3-proof-sheet`.

**Stage 4 — declaration policy and nested scopes.** The general
source path now retains advisory targets at the original binder sites.
Imports use the import keyword. The scanner separates physical and
implicit semicolons, retains initializers and automatic cleanup, and
checks each named member of a group. A reference to an intentionally
unused name can prevent a reading even in an uncalled procedure, a
runtime branch with a false condition or a sibling source file. An
advisory ignore permits subsequent use. The advisory table for the
selected source has unique sites, and a resolved forbidden use remains
a mandatory diagnostic under every ignore set. The checker can reduce
both contextual sets and legacy quoted lists inside Lean's kernel.

A second issue was in the common declaration rules. A block had been
checking availability against *all* visible local names, so it could
not read legal shadowing. Inner declarations now see the previous
binding during initialization. Later reads use the inner binding, a
second declaration in the same scope stays blocked, and the outer
binding is restored on exit. The tests exercise parallel declarations,
a pointer to the previous slot, conditionals, ranges, switches, defer
and differently qualified bindings.

The initial strict checks passed for 39 programs and 37 deliberately
changed inputs. The compiler accepted the 39 in all three profiles,
with the expected output from the built image, direct run and
standalone Odin. Vet verdicts are checked separately. Each negative
edit required the expected diagnostic and source span in build, run
and vet. Cross-file references and repeated edits have separate tests.

The unreferenced-name check is a sufficient condition only. Names
in some labels and interpolations, shadowing in unmodeled binding
positions, and unevaluated selectors can prevent a derivation. The
reader does not license a compiler rejection from that fact. An
annotation inside a conditional declaration whose scope can escape
its branch still needs a proper selection judgment. General edit
selection, warning completeness and correspondence with every TLS
diagnostic remain open.

**Stage 4 — range binders and per-file bounds.** In a loop such as
`x := 3; for x in 1..<x { fmt.println(x) }; fmt.println(x)`, one reader
had interpreted the header as a membership test on the outer `x`.
It reported only the final 3. The two readers now report 1, 2, 3.
[The range proofs](../../verification/phase3/P3GeneralRangeScopes.lean)
relate inferred and explicit machine integer binders. Both endpoints
are resolved before introducing the binder. The controls retain true
membership tests and distinguish shadowing from a repeated declaration.

The general reader used to lose `/*odin-bounds*/` while tokenizing.
[The marker proof](../../verification/phase3/P3GeneralBoundsMode.lean)
connects successful package reading to the bytes immediately following
the package identifier. File selection preserves that suffix. Each
declaration gets its own file's policy. Negative constants under native
bounds and statically reversed nonnegative slice endpoints can no longer
get a successful reading through those access rules. A failed reading
still does not prove a particular rejection. Runtime negative indices
in checked mode must produce the expected trap at the original access
in the [controls](../../verification/phase3/P3GeneralBoundsCases.lean).
The mixed-file tests distinguish the caller's mode from the callee's.
The [specialization proof](../../verification/phase3/P3GeneralSpecializedBounds.lean)
keeps an already protected slice intact under every substitution. The
general reader previously dropped that type while specializing a
different parameter. Both readers now agree on the original generic
`migrated` request as well as its fixed-parameter sibling.

There are three relevant permissions here. The native tests establish
that a function can read its input through `alias := xs`, rebind that
local to `xs[:2]` and then read a different last element. It still
cannot write through the alias. Creating that same mutable alias from
an explicit `#ro` input or a `:>` binding is an error. The general
reader supports the immutable aliases and views. Supporting a rebindable
header without granting permission to write through it needs a distinct
rule. The earlier reader handles the plain read. Neither reader currently
delivers an observation for that header replacement.

The 1,110 positive fixtures have 975 observations solely in the general
reader, 36 solely in the earlier readers and 99 equal observations in
both. No input lost its prior reading. Five additional overlaps agree,
including `shadow-slot` and `migrated`. The 28 flat bundled requests
retain 15 finite observations and 13 open cases. `parameter_contracts` gets past its
ignore annotation and now stops at the procedure type declaration on
line 16. The other two bundled requests have different layouts.

A separate counterexample remains visible as `reverseStillOpen`.
After `row ~:= make([]int,3)`, a reversed relative slice
`row[-1:-2]` traps. The two models agree on output and the exact
bounds stop, including the source span. Their live storage records
differ in allocation identities, tickets and type descriptions.
Strict observation comparison still fails. This needs a justification
of storage equivalence or a correction to the rules. The positive
fixture count does not include this control.

**Checkpoint checks.** The strict Lean rebuild and dependency review
passed for 23,927 theorem declarations including generated auxiliaries.
The input comparison checked 1,881 files. All 15 selected Mac command
tests passed. These include 45 observations of mutation errors across
five direct and aliased inputs, three commands and three build profiles,
with file and span checks. Negative runtime bounds tests only ran with
bounds checks enabled. The 115 supporting tests passed. The last 85
audit, workbench and assertion checks were rerun after registration.
The translation floor still matches 94 rules and 1,123 registered
tests. The production readiness check still reports incomplete.
Evidence is in `dist/validation/phase3-proof-sheet/an-*`. No compiler
or vet implementation was changed in this checkpoint.

**Query and constraint checkpoint.** The general source path now resolves
`thor:intrinsics/result_type_of` with qualified, selected and wildcard
imports. The [query rules](../../verification/phase3/P3GeneralQueries.lean)
type the invocation and its arguments. They retain the ordered results
and dependencies but add no executable call to the enclosing body.
A package declaration can depend on another query in a later file.
The final signature table must confirm the entire provisional selection.
Graph closure visits instances used only for their type. A bad body
can therefore prevent a reading even if its call cannot run.

For `where`, reconstruct type and value arguments from the same
specialization key as the body. A type alias shares its target's
identity. A distinct type does not. Membership, negative membership
and integer intervals use the already defined operations. Unknowns
cannot satisfy negative clauses. The reader admits lists of clauses
and top-level conjunctions, requiring every clause to succeed.

[Composition checks](../../verification/phase3/P3GeneralQueryComposition.lean)
exercise a generic function with callbacks of two types, an owned
return forwarded through a helper, and a compile-time interval bound
used for runtime set construction and lookup. This exposed two cases
where the model admitted too much. A `::` type declaration could depend
on a local runtime value. Check the selected tree again with only the
formal bindings visible. An inline query still sees current locals.
A marked string declaration with an explicit type bypassed the syntax
restriction on scoped owners. Now all single marked declarations need
`~:=` or `~:>` before any specialized initializer can consume them.

The model leaves computed target selection in a static declaration
open when a calling context must be established. It handles a callback
formal and handles computed single-result calls in inline annotations.
Overload competition, arbitrary predicates, dependent defaults, local
queries that need new instances, more general result layouts and
selection between alternative errors remain open.

The replay of 1,133 positive fixtures has 995 observations solely
from the general reader, 35 solely from the earlier readers and 103
equal observations in both. The unchanged `query` fixture gained a
second observation. All 1,110 earlier results were preserved. The 23
new programs include five cross-feature cases. All 28 comparable
bundled programs retained their prior status, 15 with matching output
and 13 open, with no change to the source hints. Two additional
bundled programs still need different package layouts.

The comparison now explains the 35 earlier-only fixtures under
`prior_only`. Sixteen stop at a body or specialization. The nine
declaration-policy stops all involve contracts. Four stop at package
declarations, four at signatures, one at constant initialization and
one at a mixed-language package. A stop is the first missing rule.
It does not give a bound on the work behind that rule.

**Checkpoint validation.** The integrated Lean review checked 24,066
theorem declarations and dependencies, including generated auxiliaries.
The byte comparison verified 1,911 input files. The 23 new programs
and the existing query example have ordinary command obligations.
The new controls make 33 source changes and separately check altered
outputs. All 46 selected Mac tests and 115 supporting
tests passed, including checked, assertion-disabled and unchecked
release builds of the new positive programs. The diagnostic checks
include 23 changes across build, run and vet. The 87 focused audit,
workbench and assertion tests passed after the reporting changes.
The comparison module reached the test runner's wall clock limit with
two builds active. It passed separately under the original proof
settings, then all dependent modules and the final audit passed.
The floor still matches 94 rules and 1,123 registered tests. Production
readiness still fails as intended. See `dist/validation/phase3-proof-sheet/qu-*`
for evidence. No compiler or vet implementation changed.

**Stage 4 formatting helpers.** The [format call rules](../../verification/phase3/P3GeneralFormatCalls.lean)
start from the resolved package member. They bind formal parameters
without rearranging evaluation. Both `value` and `width` can contain
arbitrary supported expressions. Resolve static options before executing
either. For the two overloads, a positional Boolean grouping parameter
and an integer width occupy different positions. A user allocator stays
outside this reading, with its position in the signature reserved.

The [order proofs](../../verification/phase3/P3GeneralFormatProofs.lean)
compose the operand executions with rendering and allocation in the same
heap and continuation. A named width written first runs first. A direct
temporary is released after the result is built in both argument orders.
The [command cases](../../verification/phase3/P3GeneralFormatCases.lean)
include width-first interpolation, retention across a return, a borrowed
argument whose owner is subsequently released, a selected import and a
reduction over a slice. The existing `library` and `selections` fixtures
now have matching full finite observations from both readers.

The [negative cases](../../verification/phase3/P3GeneralFormatLimits.lean)
include 19 edits that must withhold a successful reading. Eighteen
fail local `thor check`. The nineteenth supplies `context.allocator`,
which is valid and still outside the model. A negative runtime width
traps at the width expression after both arguments execute. Reversing
the release and copy in `format-api-recycle` gives the model an exact
failure trace. The worktree compiler reports an
undetermined vet verdict on that variant. Only static analysis examined
that variant. Explicit allocators, other operand types, custom providers,
buffer destinations and allocation failure remain open.

**Replay after formatting.** Of 1,154 positive fixtures, 1,001 have an
observation only from the general reader, 33 only from the earlier
readers, and 120 from both in agreement. There are 21 new fixtures.
The only existing outcomes that changed were the two agreements above.
The bundled result remains 15 matches and 13 open out of 28, plus two
configurations outside that comparison. The decrease in missing citations
does not close any of the 189 remaining baseline obligations.

**Formatting validation.** The Lean audit checked 24,178 declarations
and their dependencies. The input comparison checked 1,936 files and
the additional bundled sources. All 23 native package tests passed for
the checked, assertion-disabled and unchecked optimized profiles, with
vet and a standalone Odin replay. The command tests also checked 11
diagnostic mutations under build, run and vet, plus the alias verdict.
All 117 supporting tests passed. The 87 focused checks passed again
after the final proof registration. The floor still lists 94 rules
and 1,123 tests. The incomplete-production check failed as expected.
The evidence is under `dist/validation/phase3-proof-sheet/fh-*`.
No production compiler or vet implementation changed.

**Stage 4 procedure contracts.** The [source projection](../../verification/phase3/P3GeneralContractProjection.lean)
now uses the same resolved expression tree as execution. The
[package rule](../../verification/phase3/P3GeneralContractProgram.lean)
checks all retained bodies, including uncalled procedures. Its keys
distinguish read-only instances of one procedure and separate temporary
bindings for several results on one line. Contract annotations coexist
with `unused` and `no_alloc`. The
[proofs](../../verification/phase3/P3GeneralContractProofs.lean)
connect the successful package check to the ownership, allocation and
helper checks. Unsupported operations, unknown effects and failed
linkage withhold a reading. This establishes the presence of the
judgments. [Each retained instance](../../verification/phase3/P3GeneralContractAgreement.lean)
uses the summary resolved from its own source annotation and the code
projected from its own body. General soundness of the projection remains open.

**Replay after contracts.** All 1,176 positive fixtures have finite
observations. There are 1,004 on the general path alone, 145 agreeing
on both paths and 27 on the earlier path alone. Only the six existing
flat-slice cases changed from earlier-only to agreement. The new 22
[contract cases](../../verification/phase3/P3GeneralContractCases.lean)
include cross-file calls, conflicting loans, returned views, transfer
to the caller, delayed release, caller cleanup and repeated conditional
calls. All bundled outcomes and stops are unchanged. The
[controls](../../verification/phase3/P3GeneralContractLimits.lean)
distinguish four failures to link a summary from 26 concrete effect
failures. The local compiler rejected all 30 on the expected source text
under check, build and vet. All 30 native contract tests passed, including
the 22 new positive fixtures. No compiler, vet or search limits changed.

**Validation after the contract pass.** Lean checked 24,305 theorem
declarations and their dependencies. The input comparison matched 1,966
files. All 117 supporting tests passed. The later 88 focused checks,
including the new distinction between a missing link, an incomplete
effect judgment and a concrete cause, also passed. The release floor
remains at 94 rules and 1,123 tests. The production completeness check
still refuses credit. Evidence is under
`dist/validation/phase3-proof-sheet/ct-*`. The totals overlap and
measure distinct checks. They do not measure the percentage of legal
programs covered.

**Open discrepancy.** In `contractSizedResult` a procedure declared
with `.return_owned` returns `make([]int, size)` and is called with 4.
The model yields 4. Local `thor check`, `build` and `vet` all report
an unsupported body at the allocation. The constant-sized control
passes. Keep the positive source judgment separate from the compiler's
current verification limit.

**Stage 4 nested integer slices.** The [row representation](../../verification/phase3/P3GeneralNested.lean)
stores an ordered sequence of headers. Each slot points to an independent
allocation generation. Replacing a row does not affect a previously saved
header. A read-only load drops release authority. A mutable load preserves
the one existing ticket, including when multiple slots hold the same
row. [The proof](../../verification/phase3/P3GeneralNestedProofs.lean)
covers arbitrary rank, aligned extents in the default allocator profile,
nil, empty cuts, authority and projection bounds. [Literal construction](../../verification/phase3/P3GeneralNestedSurface.lean)
evaluates each initializer once from left to right and keeps implicit
backings through deferred cleanup. The contract filter now distinguishes
a genuine adjacent `#run` inside a group from an identifier called `run`.

The [26 positive cases](../../verification/phase3/P3GeneralNestedCases.lean)
passed the native pilot, including changes to a later slot during
iteration, shallow replacement, cleanup through a saved reference and
an ordinary variable called `run`. The [negative controls](../../verification/phase3/P3GeneralNestedLimits.lean)
separate 12 static errors from seven reached lifetime violations.
Each static mutation failed on the expected token under check, build
and vet. Only the reference model evaluated the invalid memory operations.
Replay preserved every prior route and observation. Of 1,202 positive
fixtures, 1,029 have a general observation only, 146 have both and 27
have only an earlier one. The bundled count stays at 15 matching
observations. The next missing operation in `comprehensions` is one-level
spread at line 49. The 88 focused checks and the unchanged release floor
passed. The strict audit checked 24,464 theorem declarations and their
dependencies, and 1,997 input files matched. Evidence is under
`dist/validation/phase3-proof-sheet/nk-*`. All 118 supporting tests
passed. The readiness check still refuses production completeness.

**Stage 4 one-level spread.** [Runtime and host construction](../../verification/phase3/P3GeneralSpread.lean)
copy integer values or map entries once per selected visit, in order.
A later write cannot retroactively change those values. [The proofs](../../verification/phase3/P3GeneralSpreadProofs.lean)
cover batch order, map replacement, dynamic length and the table of
allowed source shapes. [The controls](../../verification/phase3/P3GeneralSpreadLimits.lean)
compare `flatten` through both readers, exercise a skipped versus a
reached expired row, and distinguish key replacement from sequence
concatenation. The [shared host evaluation](../../verification/phase3/P3GeneralLocalHost.lean)
returns only the bytes of the completed constant array. Local constants
can refer to later declarations. The first replay exposed a regression
in `embedded-recsite` when a later outer type hid the child declaration.
[Child scopes](../../verification/phase3/P3GeneralBlockVisibility.lean)
now resolve their own static names independently.

All 43 new native cases passed. Each of 15 static mutations failed on the
expected token for check, build and vet. The 1,245 positive fixtures yielded 1,068
observations just from the general reader, 151 in agreement and 26
from the earlier reader alone. No fixture lost its result. Both
readers now agree on `flatten`. The separate source
`[..row[-1:] for row in rows if len(row)>0]` receives a constant-slice
error in the compiler, while `[..rows[i][-1:] for row,i in rows if len(row)>0]`
succeeds. The model yields `[2, 3]` for both. Full and nonnegative cuts
of the binder expose the same discrepancy. Keep the model's valid
source rule. Spreading a nested slice into an outer result of row
headers and spreading boolean arrays are still outside the reader.

**Stage 4 live row contracts.** The [owned table proof](../../verification/phase3/P3GeneralRowOwners.lean)
relates the headers in live `[][]int` storage to a checked `.drain`
exit. It identifies which aliases lose their lifetime and preserves
the outer owner. [A source test](../../verification/phase3/P3GeneralRowOwnerCases.lean)
derives that exit from the original `clear_rows` declaration using
the earlier reader. All 21 storage controls passed. These include
duplicate and borrowed owners, replacement, reissuing ownership and
reusing an address. This proof requires distinct, releasable rows.
It does not supply the annotated caller or classify nil or borrowed
entries as language errors.

**Local validation, including the row proof.** The strict Lean audit
checked 24,719 declarations and dependencies against 2,047 inputs.
The 88 focused checks and the 118 supporting checks passed. The suites
overlap. The translation floor matches 94 rules and 1,123 tests. Evidence
is under `dist/validation/phase3-proof-sheet/sp-*`. The separate production
readiness check still reports incomplete definitions and the worksheet
has 71 draft proof slots. Neither is part of the stage 4 count.

**Progress over a fixed set.** Between the `nm` and `sp` replays the
number of positive cases needing only the earlier reader fell from 38
to 26. Complete observations of the flat bundled programs went from
14 to 15 of 28. Further tests added during that period also exercise
the new behavior. A larger passing test count alone cannot measure
the remaining work on arbitrary interactions.

**Stage 4 strategy.** The [completion criteria](translation-phase3.md#stage-4-completion-criteria)
separate a missing formal definition, missing composition and a missing
executable case. Prioritize the first two and keep the example replays
as independent tests. No change to the source domain, command behavior,
or later production obligations. The collection work now uses typed
columns, independent of the integer reader.

**Stage 4 row callers.** [Procedure construction](../../verification/phase3/P3GeneralRowProgram.lean)
now checks annotations on a closed table of row helpers. It uses the
general reader's actual procedure and parameter identities, including
multi-file calls and uncalled declarations. [Caller analysis](../../verification/phase3/P3GeneralRowCaller.lean)
distinguishes live row aliases from the outer header, follows both
outcomes of boolean guards and runs scheduled cleanup at scope exit.
[The source theorem](../../verification/phase3/P3GeneralRowBoundary.lean)
connects elaboration to each projected body and every exit. Given the
fully owned entry headers, the action semantics retires exactly the
rows for `.drain`, then also the outer slice for active `.consume`.
It retires nothing for inactive consumption. This theorem does not
derive the fully owned entry hypothesis for all executions.

All 18 new programs passed ordinary build, run, vet, and native Odin
replay, including the checked and unchecked profiles. Eighteen mutations
reported the expected source span on check, build and vet. Removing
only the final outer release exposed an overly strict definition. The
model now distinguishes a leak in a `proc` from a broken row contract.
The final heap and ownership report both distinguish one retained
allocation from none. Vet accepts both inputs and reports possible
leaks only for the former. Compiler limits remain for saving an alias
before a drain and conditional consumption of nested rows. Those cases
have separate model tests.

**Checks for this batch.** The local Lean audit checked 24,933 theorem
declarations and their dependencies against 2,077 inputs after a timed-out
module was rerun and two colliding test names were disambiguated. The
118 supporting tests and 88 overlapping focused tests passed. The
final reader replay agreed with the earlier snapshot on all 1,263
positive cases. 1,085 had general evidence alone, 152 had both and 26
had earlier evidence alone. Fifteen of 28 flat examples had general
observations. The translation floor matched 94 rules and 1,123 tests.
The production readiness check remains open as expected. Evidence is
under `dist/validation/phase3-proof-sheet/dr-*`.

**Stage 4 destination ownership.** [Transfer](../../verification/phase3/P3GeneralRowTransfer.lean)
and [placement](../../verification/phase3/P3GeneralRowPlace.lean)
connect active and inactive helper exits to ownership of a stored
integer row. The former ticket expires on the active path, even for an
alias into the middle of a row. The empty-slot check rejects partially
overlapping references. The [regressions](../../verification/phase3/P3GeneralRowTransferCases.lean)
distinguish an allocated zero-length row from nil even at zero slot
and generation. [Delivery](../../verification/phase3/P3GeneralRowDelivery.lean)
selects the bound destination by formal identity and checks the actual
heap slot. [Source helper tests](../../verification/phase3/P3GeneralRowDeliveryCases.lean)
cover both outcomes, stale slots, permissions, aliasing the payload and
retries. The map from formals to caller places, space reservation and
later changes of owning slots still need a general source treatment.
The general reader's `contract-owns` gap remains open.

**Stage 4 typed collections.** [Typed columns](../../verification/phase3/P3GeneralGatherShape.lean)
support arbitrary layouts, including independently typed keys and
values. [Visits](../../verification/phase3/P3GeneralGatherVisits.lean)
connect filters and producers to the control relation. [Captured
batches](../../verification/phase3/P3GeneralGatherCaptured.lean) exhibit
a run for any admissible batch sequence. This establishes that these
success rules can be used without requiring a reader for every type.
[Backing](../../verification/phase3/P3GeneralGatherBacking.lean) connects
ordered spreads to real reads. Tests cover stale and zero-width views,
filtering, permissions, repeated equal keys with distinct backing,
non-reflexive comparisons, panic order and allocation failure. Open
questions include supplying the source iterator, comparing keys in the
actual heap, deriving outstanding construction buffers and serializing
static results. The 46 collection and native comparison tests passed.
The Lean dependency audit checked 25,108 declarations at this checkpoint.

**Stage 4 review index.** [Family questions](../../verification/phase3/semantic-review.md)
identify representative rule boundaries and inputs needed for
composition. The definition audit links all 332 registered contexts
to 38 language families, one command family and two later implementation
families. The grouping is stable under removal of the general reader
citations. It does not assign completeness by counting those citations.
The earlier 189 open obligations and 71 draft proof slots are separate
production accounting.

**Stage 4 caller bindings.** The [address rule](../../verification/phase3/P3GeneralRowBinding.lean)
and [placement proof](../../verification/phase3/P3GeneralRowBindingCall.lean)
derive a borrowed `^[]int` slot from the resolved actuals and formal
identities. The [two exits](../../verification/phase3/P3GeneralRowBindingCommit.lean)
now include existence of a successful store and recovery of the
recipient's release authority. This uses a prepared pair and a checked
exit. It does not prove reachability for a particular argument or
compose simultaneous demands. The [controls](../../verification/phase3/P3GeneralRowBindingCases.lean)
include stale operands, duplicate positions, name order, result packs
and the distinct list destination. All six native ownership tests passed,
including the new reordered named arguments on both guard outcomes.

**Local evidence.** The updated Lean audit checked 25,184 declarations
and their dependencies, with 2,089 input files matched to the working
tree. The initial supporting run passed 118 tests. The final focused
rerun passed 104 tests, including the additional controls for independent
family evidence and complete context membership. These runs overlap. A fresh replay matched the previous JSON byte for byte on
1,263 positive fixtures and the flat bundled selection. This is expected
because the new proofs do not extend the executable reader. The release
inventory still lists 94 rules and 1,123 tests. The production readiness
check still refuses to certify completeness.

**Stage 4 list growth.** The [descriptor relation](../../verification/phase3/P3GeneralRowCapacity.lean)
requires the live prefix to match the ordered owners. The [reserve
rule](../../verification/phase3/P3GeneralReserve.lean) preserves those
headers through relocation and invalidates old views of the backing.
[Single-row append](../../verification/phase3/P3GeneralRowAttempt.lean)
uses spare capacity or requests space. A refusal leaves both the
container and payload ownership intact. [Checked paths](../../verification/phase3/P3GeneralRowRetry.lean)
relate the helper body to the result for one demand. [Controls](../../verification/phase3/P3GeneralRowListCases.lean)
include recovery after any finite number of retries, popped slots with
old bytes, duplicate owners and stale inputs. The Lean audit checked
25,305 declarations and matched 2,098 inputs. All 22 local ownership
tests in the focused run passed. The native comparisons exercise
growth to 21 rows and reuse after a pop in checked, assertion-disabled
and unchecked optimized modes.

The contracted helper accepted an order and contents check on both
fields of each row. In separate probes the current compiler rejected
`total += row[1]` inside the cleanup loop and `cap(list)` beside
`len(list)`, reporting unsupported ownership checks. These are limits
of the compiler's accepted caller forms. The successful probes do not
establish support for those two variants.

**Stage 4 calls and returns.** The [joint rule](../../verification/phase3/P3GeneralJoint.lean)
checks simultaneous obligations on one exit and excludes overlapping
reservations. The [activation rule](../../verification/phase3/P3GeneralActivation.lean)
uses a reached state, the first matching return of this invocation
and a continuation from that same state. The controls exercise a transfer,
a different invocation, an earlier matching exit, a wrong result and a
spliced continuation. [Call stack](../../verification/phase3/P3GeneralCallScope.lean)
now derives these boundaries from the actual project table and control
state. A [recursive call](../../verification/phase3/P3GeneralCallScopeCases.lean)
at the same source location and a pending defer cannot supply the outer
return. Translating the resulting typed packs to paths remains open.

**Stage 4 callback composition.** A [static signature](../../verification/phase3/P3GeneralCallable.lean)
retains result names through reassignment and explicit nil. Omission
permits a default. [Dispatch](../../verification/phase3/P3GeneralDispatch.lean)
uses the current implementation, including its specialization and
transitive effects. The focused native checks exercised three assignments
and 59 related cases. The eligible candidates and their ranks, validity
of captured environments and completeness of the resolved call graph
still need derivation from source.

**Stage 4 constraint selection.** [Eligibility](../../verification/phase3/P3GeneralConditions.lean)
now filters proposals before ranking. Resolved type membership compares
identities, including aliases and nominal types. Integer substitution reads
the selected key in the signed 64-bit fragment. Unknown and mixed operands
do not disqualify just one candidate and silently select another. Fixed a
model mismatch where an implementation table could replace a header with
the same key and different result labels. [Controls](../../verification/phase3/P3GeneralConditionCases.lean)
exercise ranking in both orders and reject that substitution.
[Call policy](../../verification/phase3/P3GeneralCallPolicy.lean) uses the
selected key for the host job and its transitive effects. A discarded
arm bypasses selection. In an active arm, incomplete evidence, no
eligible candidates and a tie have separate outcomes.

**Stage 4 staged results and commands.** [Tree delivery](../../verification/phase3/P3GeneralPublication.lean)
now connects the result inventory, the serialized cells and the caller's
reconstruction in both directions. Two equal payloads can have separate
owners. A repeated destination, an extra cell or an altered reference
cannot witness the same delivery. [Nested work](../../verification/phase3/P3GeneralCommandLink.lean)
uses a common profile and passes the actual reply and host state forward.
[Checks](../../verification/phase3/P3GeneralCommandCases.lean) cover host effect
order, inactive and retained work, malformed results, divergence, an
ineligible callback and an alternative path missed by a successful run.
[Successful materialization](../../verification/phase3/P3GeneralMaterialize.lean)
constructs the image and an allocation for every owner of a correct
single result. [Repeated evaluations](../../verification/phase3/P3GeneralSerialCases.lean)
get separate generations even with an identical allocation site.
Source derivation of the owner ledger, allocator refusal, wire encoding,
the set of host jobs and the actual consumer remain open.

**Stage 4 dynamic list arguments.** The [descriptor store](../../verification/phase3/P3GeneralListDescriptor.lean)
uses the same lexical slot and inline projection route across call frames.
Reloading uses the current backing object. [Binding](../../verification/phase3/P3GeneralListBinding.lean)
selects the typed operands after argument reordering and checks the
actual append events against one declared transfer. [Controls](../../verification/phase3/P3GeneralListBindingCases.lean)
separate the address of the descriptor from a stale copy of its contents
even when growth reuses the same numeric allocation slot. Both outcomes
of the [source helper](../../verification/phase3/P3GeneralListExitCases.lean)
have witnesses. The native 21-row comparison now covers named operands
in reverse order as well as positional operands. Both it and the pop
case passed in the focused rerun. This result still assumes a canonical
typed inline place and a valid starting owner inventory. It does not
establish validity for arbitrary paths through other backing allocations.

**Connection to general contracts.** The [two-argument projection](../../verification/phase3/P3GeneralListPaths.lean)
derives the `.take` requirement, including loss of the original authority
on success, from the actual matched pair and the projected event history.
It uses the original access paths and the flag with its declared name.
[Both outcomes](../../verification/phase3/P3GeneralListPathCases.lean)
of the parsed helper have witnesses. An opposite flag, a different label,
a missing transfer on success and a transfer on refusal fail the controls.
Supplying the physical region and event projection remains separate from
deriving those inputs from a full reached history.

**Local verification for this pass.** The strict Lean dependency audit
checked 25,928 theorem declarations and compared 2,127 local inputs
against the elaborated copies. The review separates the list of roots
from its required dependencies to avoid code generator recursion limits.
There is a regression for split lists, unrelated names and disconnected
roots. The six test groups passed 260 tests in total (122 supporting,
59 pilots, one assignment test with three variants, 38 compile-time mode,
20 constraint and 20 result ownership tests). The final recheck of 92
supporting tests also passed. The source reader replay was byte-identical
to the prior report. The translation floor matched 94 rules and 1,123
registered tests. This counts registrations, not executions. The expected
completeness check still reports incomplete production definitions.
The local reports use the `df-` prefix under
`dist/validation/phase3-proof-sheet`. No changes to the production compiler,
verification limits, example programs or Windows environment.

**Source history evidence.** The [row program selector](../../verification/phase3/P3GeneralRowProgramSites.lean)
preserves package selection and the parsed body. The [call-site proof](../../verification/phase3/P3GeneralRowCallSites.lean)
identifies the caller visit that issued the operation. Actual parameter
bindings use the callee's declaration order. A direct move and an
indexed move have different obligations. For indexed moves the
receiver's prior sequence comes from earlier successful transfers to
that declaration only. The proof checks both the binding and the
physical list contents, including generations. [The prefix proof](../../verification/phase3/P3GeneralRowPrefixes.lean)
prevents a missing label from being treated as a nameless temporary
on a reachable branch. [The settlement rule](../../verification/phase3/P3GeneralOwnerSettlement.lean)
applies to any tracked history. For a correct pure return the last
generation must have been freed or be reachable in the result.
For the closed caller the return path carries no owners.

The two original programs have two and three paths. The two-list
case has four. Nine consecutive appends have eleven paths with
successful insertion counts 0 through 7, 8 twice and 9. One path
refuses growth after eight inserts. The other eight-insert path
refuses the initial allocation once and then succeeds. The final
path moves the backing from 128 to 256 bytes. Controls reject all
12 changed installation histories and 10 invalid resize checks.
The strict Lean audit checked 26,309 theorem declarations and 2,167
matching inputs. All 128 local tests passed (35 compiler pilots and
93 supporting tests). The pilots include both original fixtures,
the reordered call, independent receivers and ninth insertion. The
new cases compare checked, assertion-disabled and unchecked optimized
builds, ordinary run, JSON vet and standalone Odin output. They permit
an undetermined verdict. The translation floor remains 94 rules and
1,123 registrations. The production completeness check still correctly
refuses completion. The local reports have prefixes `os-` and `df-` in
`dist/validation/phase3-proof-sheet`.

A separate [set of typed place controls](../../verification/phase3/P3GeneralSourcePlaceCases.lean)
covers nearest binding, nested borrows, distinct activations, type
specialization, read-only projections, released storage and transfer
without deallocation. The place controls initially collided with the
filename of the grouped-index tests. Both modules were restored under
distinct names, rebuilt, audited and checked against the original
grouped-index pilots. The workbench now reports the duplicated module
or missing generated registration by name.

These proofs concern the closed caller and the already defined safety
and command relations. They do not establish the general compiler
theorem. Multiple effects in one helper, overwritten or popped entries,
arbitrary external inputs and flags, general indirect calls and combined
frame updates remain open. No production code, shell installation,
search limits or remote environments changed.

**Where the readers still stop.** The replay classifies the first
unresolved operation in each example. These counts exclude the separate
`demo` package tree and `publish` project configuration. A single
program may need multiple additional rules.

| First unresolved step | Earlier reader only | Bundled programs |
| --- | ---: | ---: |
| Body or specialization | 13 | 5 |
| Declaration policy | 0 | 0 |
| Package declarations | 4 | 3 |
| Signatures | 7 | 1 |
| Constant initialization | 1 | 0 |
| Mixed-language source | 1 | 1 |
| Import scope | 0 | 2 |
| File syntax | 0 | 1 |
| Total | 26 | 13 |

**Next.** Use the [family questions](../../verification/phase3/semantic-review.md)
to distinguish missing source semantics from interpreter omissions.
Connect the initial descriptor table and permissions to general source
places and account for views into relocated storage across helpers.
Keep the three mixed reader stops (`contract_rows`,
`row_contracts` and `row_results`) as independent implementation evidence.

**What a stop means.** Distinguish three questions. Do we have a
meaning for the operation on resolved inputs? Do the language rules
determine those inputs from the surrounding program? Can the executable
reader evaluate that particular example? A gap in the last check is
evidence to investigate the first two. An independent, complete rule
may also be specified by a relation. Neither exhaustive example replay
nor the proof about the shipped compiler is the stage 4 exit criterion.
For instance, the bundled `comprehensions` program gets through integer
map and slice spreading and stops at `first: map[int]string`. The
new typed rule specifies copying the references of string values. The
reader's integer representation still cannot execute that case.

**Design checkpoint.** The [source type](../../verification/phase3/P3GeneralTypes.lean)
can express maps over arbitrary key and value types. The [concrete
representation](../../verification/phase3/P3GeneralValues.lean)
specializes some collections, and [spread](../../verification/phase3/P3GeneralSpread.lean)
uses a pair of 64-bit integers for map entries. This adds work at the
boundary between general rules and executable checks. Prioritize a
type-directed account of values, copies and storage effects at that
boundary. Use the specialized implementations to test it. Keep a
source rule open if it still relies on an unspecified operation.

The open example frontiers include
procedure type declarations in `parameter_contracts`,
callback defaults, nested and typed collection storage, deferred loops,
recursive types, contextual casts, package imports, mixed files and
parallel execution. None of the totals measures how often a legal
combination of supported source forms still fails to compose.

**Open compiler discrepancy for type queries.** Changing `first(9)` to
`second(9)` in [the acyclic chain](../../verification/phase3/fixtures/query-chain/main.thor)
makes the type of the input to `second` depend on the result of that
same invocation. The positive source rules withhold a result. A local
`thor build` stopped with a worker stack overflow. This needs a cycle
diagnostic in the compiler. Keep this case in the model controls and
the valid chain in the native tests. The model control alone cannot
certify a production rejection.

**Open compiler discrepancy.** A selector depending on one of its
own results is circular. On this Mac, the following input caused
`thor check` and `thor vet` to terminate with a stack overflow instead
of diagnosing the cycle. Keep the circular selector distinct from
acyclic references between selected result expressions. The source
model must leave unresolved selection pending, never choose the default
by falling through an unknown selector.

```odin
package main
import "core:fmt"
A,B :: #switch B {case 5:1,5
case:2,6}
main :: proc() {
    fmt.println(A,B)
}
```

Initial observations are in `sw-pilot.log` and `sw-deps.log` alongside
the checkpoint evidence. No new coverage is credited for these probes.
The bundled program also uses a discarded temporary set. Keep contextual narrowing,
other SDK services, numeric power and typed iteration open in
`rust_migration`. No whole-program result follows from the new headers.

Keep arbitrary block-local declarations, broad shadowing,
and dependent callback defaults open. Keep user defers changing a pure
result before promotion, arrays of owners, mixed exact numeric and
managed fields and multiple managed outputs open. Named and distinct layouts,
aggregate fields and nested containers, callbacks and contracts, imports
and mixed-language projects remain open. The I/O variant needs input and
error outcomes. Retain the unsupported controls for generic policy roots,
callback joins, combined file options and missing diagnostics. Use
examples to test those families.

Keep general enum and distinct-type reductions, builtin aliases, arbitrary
writable non-integer slice storage, nonfinite floating results,
nested collection layouts, pointer-bearing aggregate fields, general
header reassignment, allocator errors, static rejection, project
discovery and cross-reader overlap open.

**Remaining coverage.** Both reader orders still leave the bundled
[collection comprehension example](../../examples/comprehensions/demo.thor)
open. See [`Surface.Tests.remaining`](../../verification/phase3/P3GeneralPending.lean).
Keep these cases as tests of the definitions. The wider rule families still
need their source-to-rule bindings, exact configurations, effects
and diagnostics described in the [review](../../verification/phase3/definition-review.md).
The new source exercises are independent of the release reader
selection and of production correspondence.

**Stage 3 file policy.** [Dialect](../../verification/phase3/P3GeneralDialect.lean)
chooses native or relative bounds at the occurrence, with distinct
outcomes for a bounds trap and an unchecked invalid access. Map keys,
enumerated arrays and pointers retain their own native rules.
[Rename](../../verification/phase3/P3GeneralMigration.lean) relates lexical
uses by declaration identity and keeps reflected and linked spellings.
Its capture test rejects an existing inner binder with the proposed new
name. The 44 local compiler tests, 76 support tests and Lean audit of
600 inputs and 15,617 declarations passed. See
`dist/validation/phase3-proof-sheet/dialect-*`. General file selection,
native interpretation and deriving the correspondence of source
occurrences remain open. A follow-up review found that the resolved tree
allowed a statement fallthrough inside a value switch. The following checkpoint fixes this.

**Stage 3 selection and optional results.** [Choice](../../verification/phase3/P3GeneralChoice.lean)
uses the shared evaluator for eager interval bounds, lazy alternatives,
enum coverage and assignment skips. Statement fallthrough is legal even
past the last arm. A value arm cannot fall through. The previous model
got both cases wrong. Native Odin and Thor both printed 11 then 22 in
the last-arm check. [Optional](../../verification/phase3/P3GeneralOption.lean)
covers Boolean and nilable status, discard alignment, failure-only
defaults, panic locations and named-slot propagation. This assumes
correctly typed and resolved operands, disposal actions and a native
comparison dictionary. The model still needs to derive those inputs.

The [combined fixture](../../verification/phase3/fixtures/choice-order/main.thor)
matched the expected trace when built and run under the three profiles
and when run as standalone Odin. All four commands rejected the mutated
value arm at line 26, column 15. Vet on the original reports undetermined
and a cleanup warning for unstructured control flow at the statement
fallthrough. No allocation in that branch requires disposal. Preserve
that precision limit in the audit. The 126 choice tests, 48 optional
tests, combined fixture, 76 support tests and Lean audit of 605 inputs
and 15,743 declarations passed. Logs are under
`dist/validation/phase3-proof-sheet/{choices,choice-order,optional}-*`.

**Stage 3 aggregates.** [Collection](../../verification/phase3/P3GeneralCollection.lean)
defines element context, constants, membership and spread reduction.
[Arithmetic](../../verification/phase3/P3GeneralArithmetic.lean) distinguishes
padding, native operations and recursively paired fields. A compound
assignment selects its location before the right operand, then reads
the current value. A local mutation probe printed 12, 12 and 100 for
record addition, integer addition and power. [Iteration](../../verification/phase3/P3GeneralIteration.lean)
checks the exact index at each reached iteration, orders comprehension
effects and separates construction failures from user traps.
[Tables](../../verification/phase3/P3GeneralTable.lean) distinguish a logical
key from its stored representative. The algebra assumes stable native
key identities. Nonreflexive keys, actual storage codecs and allocator
implementations still need treatment. The 238 operand tests, 10 vet set
ownership tests and 76 support tests passed. The Lean audit checked 610
inputs and 15,958 declarations. See the `operands-*` and `table-*` logs.

**Stage 3 names and calls.** [Names](../../verification/phase3/P3GeneralNames.lean)
checks public exports and file-local openings. Its overload selection
requires one best eligible declaration, conditional on the native ranking.
[Application](../../verification/phase3/P3GeneralApplication.lean) keeps
written evaluation order separate from parameter order, automatic caller
metadata, inferred helpers and unevaluated result types. Type defaults
can refer to prior inputs. The callable's type and query results come
from the same head. A manual probe `f(y=tick(2),x=tick(1))` printed
2 then 1 while the first argument capture was `tick(1)`. The 141 import
and callback tests, 106 metadata, generic and parallel mapping tests,
76 support tests and Lean audit of 613 inputs and 16,121 declarations
passed. See `calls-*` and `arguments-*`. Derivation of eligible overloads,
native conversions, original spans and canonical spellings from raw
syntax remains open.

**Stage 3 ownership and permissions.** [Lifetime](../../verification/phase3/P3GeneralLifetime.lean)
separates permission, the current owner's ticket, and physical liveness.
[History](../../verification/phase3/P3GeneralHistory.lean) connects a
segment of actions to the same reachability relation used by vet.
[Pure](../../verification/phase3/P3GeneralPure.lean) tracks named storage
through replacement, relocation and publication after user defers.
[Agreement](../../verification/phase3/P3GeneralAgreement.lean) checks
resolved ownership clauses on normal paths and accounts for outputs
in the caller. Returning a view never supplies a whole owner. The
tests distinguish an overwritten guard, an old alias after a move,
a repeated output owner and a native return snapshot. The audit
passed on 618 inputs and 16,259 declarations, with 142 ownership and
76 support tests passing. See the local `ownership-*` logs.
These rules need all relevant activations, actual binding events,
complete access paths and final result components. A summary with
missing instances cannot establish the language-wide guarantee.
Relating these inputs to arbitrary source and keeping the result
contents intact through promotion still require work.

**Stage 3 numeric, library and compile-time rules.** [Exact](../../verification/phase3/P3GeneralExact.lean)
uses digits and mathematical fractions before lowering. The expanded
size check precedes exponentiation on a source decimal.
[Format](../../verification/phase3/P3GeneralFormat.lean) orders the
snapshot, width, output and cleanup and implements exact decimal
rounding. [Staging](../../verification/phase3/P3GeneralStage.lean)
distinguishes skipping, runtime fallback, mandatory failure and host
work. Rebuilding a result preserves reachable reference paths with
fresh generations. [Services](../../verification/phase3/P3GeneralService.lean)
relates reductions, selection, mapping, ordering, zipped columns,
scoped allocators and logical input streams to the common objects.
315 local compiler tests, 76 support tests and the Lean audit of
624 inputs and 16,475 declarations passed. See `services-*` logs.
These definitions are relative to selected specializations, typed
operands, caller-supplied allocators, the scheduler and the documented
Odin services. They do not yet derive each format option, digest
stream, custom formatter, layout, ownership path and host eligibility
judgment from arbitrary raw source.

**Stage 3 policy and publication.** [Source boundaries](../../verification/phase3/P3GeneralOrigin.lean)
and [commands](../../verification/phase3/P3GeneralJudgment.lean) separate active
native forms from extensions and make children and types explicit.
[Policy](../../verification/phase3/P3GeneralPolicy.lean) covers transitive
allocation restrictions, diagnostics, edits across configurations and
editor positions. [Publication](../../verification/phase3/P3GeneralSafety.lean)
checks all prefixes, all normal exits and nested result references.
The audit passed for 630 inputs, 16,722 declarations and 76 support tests.
340 of 341 focused checks passed on the first run. The serial clean vet
kernel audit exceeded its old four-minute suite timeout. Rerunning it
with time for the current module count and a parent-owned temporary
directory. Search bounds and individual kernel checks are unchanged.

**Stage 3 transitive obligations.** [Functions](../../verification/phase3/P3GeneralFunctions.lean)
uses concrete substitutions and callback slots, checks all reachable
specializations and protects preexisting allocations on every prefix.
An inspected header-only relaxation cannot authorize a backing access.
An audit of the model found that matching the delivered bytes alone
could omit an output owner or list an unrelated owner. The new
[occurrence inventory](../../verification/phase3/P3GeneralSafety.lean)
requires each source and caller path to have a matching delivery and
every delivery to be used. The audit passed for 632 inputs and 16,755
declarations. All 211 focused tests and 76 support tests passed.
See `functions-*` in the local evidence. The inputs still require
faithful specialization, complete edges, layout and effect facts.

**Stage 3 integration.** [Contexts](../../verification/phase3/P3GeneralContexts.lean)
distinguishes two syntactic arguments from a single expression delivering
two results. The earlier typing interface erased this distinction.
It now keeps the pack boundaries and lets only the selecting rule splice
them. The command proof covers a different tree at each admitted entry.
[Native key operations](../../verification/phase3/P3GeneralKeyOps.lean) separate
representative storage from equality and handle nonreflexive comparisons.
71 additional local tests passed. Lean checked 634 inputs and 16,785
declarations. See the [extension guide](../../verification/phase3/README.md#definitions-first-extensions).

**Audit tool review.** On a clean rebuild, `ThorSemanticEffects` ran
before its import `ThorParsedPure`. Corrected the dependency order and
added a fast preflight and mutation control. The original proof register
and all 513 modules are retained. Reviewed the change against the frozen
hashes. Reversing just the order and the inventory check reproduced the
old script exactly. The only changed Part C inputs are the audit driver
and its source manifest entry. No theorem, rule, proof submission,
dependency allowance or route changed. The regenerated source,
index, bridge and goal modules match byte for byte. The December 19
fingerprint further down is historical. The Part C review before the slice storage update was

```text
a18954679e6f1a6db3764d92853e314efcd9d1aac4b85d35f2c47c8fc60afdbe
```

All 76 support checks, the release inventory check, the 634-input
Lean audit and the Part C check passed against the refreshed review.
Part C still reports 100 proved, four conditional and 51 reserved.
The separate clean 513-module audit then passed.

**Stage 4 register and overlap.** The [rule review](../../verification/phase3/definition-review.md)
and [audit](../../verification/phase3/definition_audit.py) join 94 rules,
41 families, 83 forms, 31 operators, 741 occurrences in 332 contexts
and 612 context-to-rule links. They keep the 29 restricted contexts
separate from the 189 open baseline obligations and seven remaining
composition questions. The report is generated by
`python3 -m verification.phase3.definition_audit --json`.
Negative controls change spellings, meanings, proof links, native nodes,
exclusions and obligations. The proof workbench invokes this audit.

The [overlap proof](../../verification/phase3/P3GeneralOverlap.lean)
covers every retained child at arbitrary depth, including unexecuted
arms. Source occurrences now carry enclosing substitutions. Previously
two instantiations of the same site could not have different operations.
[Controls](../../verification/phase3/P3GeneralOverlapCases.lean) reject
a missing or changed second specialization even where execution skips
it. [The matching ordinary case](../../verification/phase3/fixtures/retained-arm/main.thor)
passed for build, run, direct Odin, vet and the changed-source controls.
Vet currently abstains on the valid input. Check, build, run and vet
pointed to the bad instantiation on line 6 and its use on line 11.
The three build profiles, 86 support tests and the Lean audit of 637
inputs and 16,802 declarations passed. See `stage-four-*`,
`retained-pilot.log` and `definition-review.json` in the local evidence.
All 193 preexisting example tests passed in 1,151 seconds. See
`audit-examples-pilot.log` and `clean-audit-pilot.log`. No release claim
follows from matching all rows.

**Stage 4 callable tables.** The [package proof](../../verification/phase3/P3GeneralPackage.lean)
now constructs both tables, including indirect and recursive lookup,
from the selected headers and retained typed bodies. It requires the
declared result pack for every bound argument environment. The
[negative cases](../../verification/phase3/P3GeneralPackageCases.lean)
change the key, result count and a cold arm. They passed. The clean
513-module audit passed in 1,210 seconds. The standalone definition
audit now also rejects a change to the kind of restriction, even if
the number of restricted contexts stays the same.

**Stage 4 command integration.** The [reference proof](../../verification/phase3/P3GeneralReference.lean)
now follows a prepared request through reads, discovery and demanded
host work. For plans built from these rules, a valid answer is equivalent
to reaching the selected package with exactly its effects, runtime
observations and attempted memory accesses. A successful query cannot
stand in for a failed query. The [program case](../../verification/phase3/P3GeneralReferenceCases.lean)
steps through a call into a separate declaration and checks the trace,
return and final storage. The `package-*` evidence covers 641 inputs,
16,851 Lean declarations and 87 support tests. Forming this plan for a
given raw project remains a premise.

**Stage 1 foundations.** The
[operand rules](../../verification/phase3/P3GeneralTerms.lean) distinguish
type operands, mathematical constants, values and destinations. A place
has a slot, layout, route and a cell in the existing heap. Its reads and
writes use the same generation and attempted-access events as vet. The
[permission rules](../../verification/phase3/P3GeneralPermissions.lean)
separate inline storage from borrowed backing at arbitrary depth. Field
replacement changes the new value's permissions only at that path.
Parameter tests in the reader used the spelling of the name in four
places. A shadowing local could be mistaken for a parameter. Use the
declaration site within the active instance instead. The shadowing
fixture now prints 103, 13, 2 in the model and ordinary commands. Marking
the local immutable produces two distinct write sites and the correct
inner declaration. All eight focused compiler tests passed. The updated dependency graph
rebuilt, the audit checked 582 inputs and 14,917 theorem declarations and
the 76 support tests passed. See `dist/validation/phase3-proof-sheet/scope-*`
for the local logs. These counts include support lemmas. They do not
count covered language forms. The common interfaces assume resolved
types and well-formed paths. Which source constructs produce them, the
full conversion rules and the inherited Odin boundary belong to stages
2–4.

**Stage 2.** [Control](../../verification/phase3/P3GeneralControl.lean)
now gives nested syntax a common stack with an activation counter and a
linked table. [Order](../../verification/phase3/P3GeneralOrder.lean) and
[execution](../../verification/phase3/P3GeneralExecution.lean) prove
sequencing, short circuit on exits, call entry and cleanup under an
arbitrary continuation. A nil-target proof separates checked traps
from unguarded attempted calls after argument evaluation. A comparison
with the compiler corrected the initial draft for named returns. The
caller receives values captured *before* the deferred statements run.
Later deferred reads can still see updated slots. This holds on both
explicit and bare returns in the nested regression. [Deterministic-path checks](../../verification/phase3/P3GeneralDeterminism.lean)
require every possible initial state and rule out reachable choices.
A negative control proves a failing alternative remains observable even
when the first execution succeeds. The [tree](../../verification/phase3/P3GeneralTree.lean)
and [linker](../../verification/phase3/P3GeneralLink.lean) now compose
independently resolved declarations across files. The unique selection
and permutation proofs preserve identity and substitutions. Recursive
calls use separate parameter slots. All retained direct references are
checked for presence even inside a skipped branch. This does not select
overloads or verify arbitrary arguments against a signature.

**Link checkpoint.** The linked-recursion and deferred-return
fixtures passed, including standalone Odin, ordinary build, run, vet and
negative controls. The 15 translation-pass tests and 76 support tests
passed. The Lean audit checked 594 inputs and 15,336 theorem declarations.
Logs are in `dist/validation/phase3-proof-sheet/link-*`. The translation
inventory still matches 94 rules and 1,123 test references. Its completeness
gate still refuses to issue a production proof. The next pass integrated the switch
and named-return rules into the tree. A resolved term supplied by a test
is not a definition of its source.

**Stage 2 composition checkpoint.** [Formation](../../verification/phase3/P3GeneralFormation.lean)
checks retained branches independently of execution. It distinguishes an
abrupt exit from zero normal results. [The scalar instance](../../verification/phase3/P3GeneralTyped.lean)
checks operands and result counts, including multiple results and callback
application. [Composition checks](../../verification/phase3/P3GeneralTypedCases.lean)
exercise nested calls, shadowing, cleanup, switch ordering and wrong
argument lists. The dependency audit initially flagged a missing direct
proof reference to the arm traversal. Added arm-order and selection
theorems. The repeat audit passed on 597 inputs and 15,509 declarations,
as did all 76 support tests. Logs are in
`dist/validation/phase3-proof-sheet/typed-*`. Source validity requires more
than a shape derivation. Purity, authority, general native types and
diagnostic selection remain separate obligations. No completeness result
is claimed for the full language.

**Earlier foundation checkpoint.** The shared [item place](../../verification/phase3/P3GeneralPlaces.lean)
captures the header, key, source site and file policy once. Ordinary loads,
simple writes and parallel assignments reuse it. The previous split sent a
single grouped base to name lookup, leaving `(row)[i]` unsettled. Expressions
now use one recursive layer. Kernel checks include the address and permissions,
the selected branch, a skipped RHS on a bad destination, and the resulting
trace and heap for all three ordinary command obligations. Seven focused
compiler tests passed, including checked, assertion-disabled and unchecked
runs. The local compiler can still report undetermined on the grouped
example. The dependent Lean modules rebuilt successfully. The [foundations](../../verification/phase3/README.md#definitions-first-foundations)
now cover arbitrary logical counts and strides, address arithmetic, typed
reads and writes, projection through protected paths, lexical identity,
restoring callers, callback compatibility, result order, and integer bounds.
A separate coverage theorem distinguishes missing language rules from
divergent computation. This first checkpoint passed the kernel audit on
573 inputs and 14,653 theorem declarations, and all 76 support tests passed.
Do not interpret a recognized shape or an executable reader limit as a
language verdict.

### 8.13C–D · Phase 3 · production definitions

[Revised roadmap](translation-phase3.md) saved. **Phase 3 remains open.**
All ten categories have checked representative proofs. The current
inventory has a restricted source reading in all 83 source entries,
plus two command policies and nine implementation connections. New
[exact arithmetic](../../verification/phase3/P3NumberDelivery.lean)
and [literal value hashing](../../verification/phase3/P3ValueHashDelivery.lean)
reach the ordinary build, run and vet duties. The
[extended classification](../../verification/phase3/P3ActiveSource.lean)
still proves that the missing source interpretation affects valid
inputs. The [worker reader](../../verification/phase3/P3WorkerSyntax.lean)
covers directly named slice jobs, with a [proof over every prefix](../../verification/phase3/P3WorkerHistory.lean)
of the supported call sequence and [ordinary command consequences](../../verification/phase3/P3WorkerDelivery.lean).
[Parallel
mapping](../../verification/phase3/P3MapDelivery.lean) now distinguishes
feasible callback schedules from safety over every allowed prefix.
The executable reader covers integer jobs and integer results. The
wider shape rules still need to be connected to general dispatch.
The
[shared ticket model](../../verification/phase3/P3TicketHistory.lean)
now links handle operations to the existing lifetime laws. The
[cache equivalence](../../verification/phase3/P3CacheInterface.lean)
splits history reasoning into exact packet replay, reached native
responses with termination, and comparison with isolated execution.
[Trace erasure](../../verification/phase3/P3CacheErasure.lean) relates
these duties to ordinary build, run and vet on the original host.
The [graph definition](../../verification/phase3/P3GraphContract.lean)
relates discovery, allocation and pointer relocation on cyclic records
to the shared heap. The [arena proof](../../verification/phase3/P3ArenaHeap.lean) connects a
linked chain of scopes to the heap interpreted by runtime and vet.
A separate
[ordinary worksheet](../../verification/phase3/P3PrimaryFields.lean)
now isolates the six duties for build, run and vet on inputs whose
meaning is fixed. It does not require assuming standalone or edit
correctness. The new [deployment requirement](../../verification/phase3/P3Provision.lean)
prevents all six duties from being satisfied by an empty installation.
[Observer erasure](../../verification/phase3/P3HostTrace.lean) preserves
ordinary results on the original host model. [Process observations](../../verification/phase3/P3ProcessDelivery.lean)
now derive executable behavior, post-handoff status and vet evidence
from transitions. The concrete host and production correspondence still
need binding. There are two
separate measures of readiness. [Source dependence](../../verification/phase3/P3ActiveSource.lean)
tests whether a missing rule can still change the interpretation of a
specific program. The latest [constant rules](../../verification/phase3/P3Constants.lean)
resolve the repetition and concatenation controls.
[Interpolation](../../verification/phase3/P3RichDelivery.lean) resolves
the previous simple f-string control. Printing a floating-point literal
still reaches the unbound rules. [Vet replay](../../verification/phase3/P3VetDelivery.lean)
now requires a sound answer and agreement with the recorded analysis.
[Startup](../../verification/phase3/P3VetPath.lean) excludes impossible
input bytes. [Flag handling](../../verification/phase3/P3VetConfigDelivery.lean)
limits definite verdicts without suppressing independent lifetime warnings.
These checks do not supply the missing definitions. The
[worksheet](../../verification/phase3/worksheet.py) contains 77 proof
fields. Five have proofs about the loader and one about command selection,
leaving 71 draft proof holes. The driver is derived from the prepared project.
The reviewed assembly also derives the SDK projection and resource reader
from the draft outputs. The resolver now consumes the original snapshot
and the computed packet list. The [source classifier](../../verification/phase3/P3RealizePlan.lean)
now derives from the same language input. Four assembly inputs remain
for binding, lowering, native settings and diagnostics, and the cache codec.
The [shared process service](../../verification/phase3/P3Station.lean)
now links native results to compiler requests. The sender derives ordinary
native commands, flags, retries and permitted text repairs. Its response
[decodes stderr](../../verification/phase3/P3OutputDecode.lean),
[selects declarations](../../verification/phase3/P3DeclProofs.lean)
and [rebuilds the location map](../../verification/phase3/P3RemapProofs.lean).
The source snapshot, file identities, parser remainder and final notice
policy still need to be bound. The
[attempt proof](../../verification/phase3/P3ChildRoute.lean) recovers the
last successful compiler process in the isolated model. Caller directory and settings survive all five
modeled passes. The independent installation now shares availability
across ordinary build, run, vet, check and generation. Platform
observations still need binding. [Source classification](../../verification/phase3/P3SourceRoute.lean)
can now be established by matching individual plans and host steps.
An all-input proof still needs the missing source and tool definitions.
[Caller metadata](../../verification/phase3/P3Capture.lean) now reaches
runtime and host calls. The [edit counterexample](../../verification/phase3/P3CaptureEdit.lean)
shows why preserving locations in diagnostics alone is insufficient.
The missing-package rules preserve the original import and diagnostic
priority across directories. Plain build, run and vet share one independent
source interpretation, including linked packages with plain records,
aliases and recursive generic calls. The staging extension now checks
scalar host requests, including a dependency on a later helper, nested
directives and known dead branches. The source model now includes
ordered compile-time switches, conditional declarations and imported
integer and Boolean constants. The new active and inactive cases passed
on the Mac. Vet also reported two pairs of findings in skipped arms.
The ownership judgment covers pure functions returning and forwarding
a single allocated slice, fresh replacements, deferred releases of the
final binding and loops with a stable ownership state.
Signed indexing and slicing use the captured header. Checked bounds
traps now have build, run and vet consequences. Per-name slice permissions
propagate over the linked call graph. A runtime barrier on a read-only
argument exposes a new compiler counterexample. Direct flat slice
contracts now check bodies, callers and direct forwarding helpers.
The destination and row checks now interpret both helpers and
a closed caller, including every feasible append outcome. The
slot and list examples have build, run and vet consequences. The Mac
compiler declines one additional live row alias that the model can prove.
The new joint command theorem covers all verdicts and mandatory
rejections without assuming any command succeeds. The inventory counts above include the later library work. The source reader and runtime now
share an ordered parallel assignment plan for mixed lexical, field
and integer-slice destinations. Runtime switches, intervals and ternaries
now use the same control and staging rules. Per-file Odin bounds now survive
specialization in the signed integer slice fragment. Membership, extrema,
integer powers, simple record arithmetic and generic predicates now have
shared source cases. The [diagnostic probe](../../verification/phase3/operator_diagnostics.py)
records a missing static rejection and a misleading predicate location.
Additional source rules, the trusted tools and the implementation
witnesses are still incomplete. Two valid generation counterexamples
remain. The collection directory defect also affects ordinary build, run
and vet. An invalid by-value recursive record caused a compiler abort.
See the [workbench](../../verification/phase3/README.md) for the
reproducers and the [remaining production work](../../verification/phase3/README.md#proof-worksheet).
The release baseline and Phase 2 inputs stay pinned. Mac only.

#### Phase 3 checkpoints in order

**3.1 in progress.** The isolated Lean build imports all 100 completed
Phase 2 declarations without the reserved template. P3History, P3Storage
and P3Control compiled with warnings fatal. They distinguish finite,
silent, productive and stuck runs, track view authority and generations,
and use explicit call/loop/cleanup continuations. Tests include address
reuse, saved returns, skipped arms, nested defers and traps. These
semantics still need concrete source and target readers.

**3.1–3.2 pilot.** P3Meaning proves progress and disjoint judgments
and derives FinalLanguage from a target reader. P3Pilot checks exact
source and output fixtures, the driver table and arithmetic for arbitrary
word widths. This example is separate from the full source domain.
The Mac tests exercised unoptimized, assertions-disabled and unchecked
optimized builds, cache off and warm, a source map and original diagnoses.
Generation alone can emit an unresolved expression token for an illegal
write. The user confirmed that generation-only behavior should remain.
Require the checked invocation to reject at the original source and the
deferred artifact to be unusable as a runnable program. Keep success for
valid programs mandatory for both commands.

P3Rank supplies one rank construction for all five machines. Every
reachable nonterminal step still has to prove a finite continuation.
The checked equivalence rejects a stuttering loop even with a default
zero height. P3Commands keeps valid generation identical and adds a
separate deferred-error theorem with no executable fallback. Three
local pilot tests passed, including Odin's refusal of the generated
error token. The normal check locates the declaration and the write.

**3.2–3.4.** P3Physical checks exact overlay, single-file and directory
reads, support filtering, and a decreasing work-list measure even for
cyclic package requests. Active import extraction is still separate.
P3Source embeds the literal text of 380 pinned production files. P3Revision
checks three generated Rust tables and the scalar implementation against
the text and proves its closed scalar dispatch theorem. The 147 additional
library modules outside the Phase 2 import set also compiled locally.
Source identity alone does not interpret arbitrary Rust or Odin.

**Cache and register work.** P3Journal proves staging isolation, restart
and cancel behavior, correct visibility after commit, and preservation
of packet provenance. P3Replay extends the result to dependent lookups
and physical edits. Proving real writer provenance and the decoder's
agreement remains necessary. P3Register and the generated P3Index attach
1,608 distinct earlier propositions and their checked terms to the
scoped claims and attach Phase 2 results to production assignments.
Lean checked equality with the 1,190 keys in order. Scope evidence
cannot replace the extent of an open claim. The premise walk passed
on the initial module set. A truncated pointer copy now loses its
reference, and pairing a generation request preserves flag-like values.

**Reader and pass composition.** P3Interface now derives the five start
claims, all 31 transition forms from progress and terminal soundness, the
final target and original report lemmas and the conditional delivery join.
The interpretation and machines are parameters here, not production
bindings. P3Frontend reads interleaved build tags from the original
bytes before scanning, preserves non-inserted token positions, and
connects packet order and conditional registration on supported syntax.
P3Delivery checks output name uniqueness, helper identity, byte origins
and the last actual invocation across retries. All five Mac calibration
tests passed, including warm-cache tag changes and Unicode offsets.

**Calibration and cumulative chain.** P3Calibration closes Universal
and CheckedDelivery for two fixed source files with a normalized private
name and independent raw readings. Both accepted and rejected requests
are inhabited. A shifted diagnostic fails. This is a model of the pilot,
not a theorem about executing the Rust binary. P3Order proves argument
and callback sequencing, early escape, nested unwind and schedule effects.
P3Diagnostic records clipped exact spans versus whole generated spans.
A range pair alone lost that distinction. P3Delivery now projects the
entire lookup graph mathematically. A local raw-mode test confirmed
that the 45-byte generated marker maps to the one-byte original at byte
83. P3Chain proves uniqueness of the through-route and relates each
actual cold cut to the same ordinary request, conditional on Cases.

**Register and joins.** P3Extent records internal cut conditions and
through-routes on the full input domain. Generated P3Bridges checks
all 47 original types, the four joins and the stronger command result
under explicit Conditions. Eight register and bridge tests passed.
The incremental premise walk covered 1,475 theorem declarations.
The remaining source and execution parameters are visible at the root.
The ticket obligations still need a per-requirement adequacy review.

**3.7–3.8 delivery.** The new sender models success, failures, explicit
refusal, diagnostic edits and module retries. Lean proved that a completed
send has the actual last command and bytes and unchanged build settings
and compile-time trace. Earlier Successful alone allowed an edited bundle
to change the host history or the set of files. The sender prevents this.
This correction is to the verification model. The clean workbench up
through P3Bridges passed the dependency walk on 1,504 declarations.

**Read-to-publication connections.** P3Load constructs the queue
from the classified command, visits active imports and captures replies
through the settings stage. A changed captured answer invalidates reuse.
Lean checked physical provenance of every disk entry through the full
walk. Flag decoding, extra settings and failure reports are still inputs.
P3Publish and P3Shipping prove that the initial helper bytes and captured
resource names are the ones presented to the first launch. They compose
with P3Send through the final revision. The actual helper behavior
and the validity of edits remain separate.

**3.5 project connections.** P3Project ties active headers, packet
construction and import dependencies to P3Load. Declaration and name
slot sites are separate. The resolver and body analyzer use the same
catalog, including file ordinal and active flags. The graph relation
requires two-way reference agreement. Its nodes are exactly the reachable
specializations and its result is unique independent of the amount of
work allowed. This covers successful derivations of the earlier grammar.
The existence of such derivations on arbitrary valid Thor is still open.

**Root and trust boundary.** P3Root connects the three new pass
machines to the original cases and P3Native's execution trace. A success
requires a build from the literal sources and a run of that exact
invocation. Reporting a failure after delivering a runnable result does
not count as a refusal. The processor's semantics and event extraction
remain parameters. An Odin reader can no longer consult the source map
when deciding validity. Only a trap location is remapped after execution.
P3Storage now drops partial pointer representations on writes as well
as on reads. These changes are to the verification model only.

**User decision and open compiler bug.** For **valid** source, require
standalone Odin in the original generation output, before edits or retries.
Keep generation-only handling of **invalid** source as above. Mac
reproducer for the valid case is `main :: proc() { if true { value := 1 } }`
in package main. Ordinary check succeeded with a warning. Transpile
succeeded and Odin rejected its output. The compiler guide documents
the native unused policy in raw mode. That does not excuse the plain
generation mismatch. P3Standalone proves the strengthened consequence
and its counterexample lemma. Leave the production bug open for separate
repair. No change to the reviewed compiler revision.

**Proof work list and regression run.** The [workbench](../../verification/phase3/README.md)
lists data dependencies separately from 74 proof premises. The command
`python3 verification/phase3/check.py --goals` renders their Lean types.
All 21 tests passed on the Mac, including 9 against the native compiler.
The independent `standalone.py` check correctly fails for unused_block
on initial, isolated and warm runs. The quad control passes each time.
No register or production hole has been promoted to release evidence.

**Standalone delivery follow-up.** The first clean development build
checked 1,917 theorem declarations. On review, the final selected buffer
could still differ from the files the user received. P3Receipt now uses
the printed entry and an exit-time filesystem snapshot. P3Native ties
them to the terminal step of the same invocation. P3Standalone.physical
reads each byte back and checks the independent target judgment with
the original options. The new settings premise brings the proof list
to 75. Incremental kernel audit passed. All 25 Python tests passed,
including the two-file directory control. Both controls pass all three
standalone modes. The independent unused-local check continues to fail
in each mode. These changes concern the proof and its tests only.

**Scope and native policy.** P3Witness replaces arbitrary nonempty
examples with concrete minimum inputs. The original warning case and
the arithmetic control must be accepted in both generation and its paired
check. The immutable write must be rejected by the checked invocation.
The independent audit requires the warning source text literally and
the read-back conclusion. The latest clean development build passed,
checking 1,971 theorem declarations and dependencies. The pinned floor
still matches 94 rules and 1,123 tests. Work.Goals still takes Parts.

The host Odin is dev-2026-10:8169255b9. With caching off, the generated
unused_block.odin was byte-for-byte the original. Odin's direct refusal
of the original at 2:28 is independently reproducible without Thor.
Witness.needsChange shows the general consequence conditional on a native
refusal. Supplying the generated collection mappings did not change this
refusal. The checked command preserved a side-effecting initializer exactly
once in checked, assertion-disabled and optimized unchecked profiles.

**Dependency distinction.** Independent Odin checks of basic, parallel,
imports, big_numbers, switch_comparisons and no_alloc failed when no
collection paths were given. The same files passed with the three
collection roots in their generated manifest. These probes used no
backend edits. Entry and collection resolution must remain separate
from permitting repairs to the generated files.

The local workbench and pilot suite now has **31 passing tests**.
The dependency test runs unchanged package trees in all three modes
with collection settings only, checks the generated dependencies outside
the printed directory and rejects unrelated options. All 18 checks
passed. The independent strict bare-file check still returns nonzero on
the unused-local example. The issue is recorded separately from the
choice about whether generated collection paths count as standalone.

**3.3 intermediate obligations.** P3Cut removes all four independently
chosen intermediate language parameters. A snapshot, checked graph,
lowered tree or bundle inherits every valid origin's public interface,
permitted contexts, required choices and host restrictions. Shared
contexts must have a common observation. Diagnostics on a shared state
must work for every rejected origin. The equivalent prefix law still
requires success on all valid input, including when no state was
produced. The converse for a common target is checked. This is a
transport argument. The original source and final target readings
must still be independently defined. The conditional root type-checked
after the replacement.

**Execution and replay.** The ordinary result now comes from the native
execution of Revision.sources. P3Extraction derives all replay requests
from those same instructions. For every demanded invocation require a
finite derivation and equality at each read with the response computed
from the concrete disk, preceding edits, current dependency task and
actual world. No alternative request script or result function is accepted.
Lean proved replay equality, rejection of a stale response even if ignored,
ordering across two dependent reads and exclusion of a silent compiler
loop. The kernel walk passed over 2,025 theorem declarations, including
independent restatements of all four cuts and the native/cache link.
The processor, codec, actual response observation and writer premises
still require a production binding. No compiler change or Windows run.

**3.7 and 3.10, composition.** The modeled emitter never enters storage
or worker states. P3Emission now proves the twelve progress and exit
clauses for all six labels from two substantive obligations about the
resource reads, output names and the common meaning of each result.
P3Execution proves equivalence between preservation and the execution
law on the actual decoded programs, including the host trace, ABI, entry
states, permitted and required runs. Worker ordering, ownership at return
and a single coherent infinite schedule have separate regression proofs.
P3Extent.Together requires all interacting facts on the same admitted
isolated route and actual invocation. All 47 original conditional bridges
still elaborate. The conditional work list has 65 premises. The new audit
passed on 2,071 theorem declarations. The runtime results are conditional
on the source and target readings. Worker scheduling and the full readers
still require independent specification.

**3.1, 3.7–3.9, observable files.** P3Origins derives original files
from the effective source read trace. The checked diagnostic theorem
connects all primary and related spans to actual bytes even for the
paired check. P3Surface makes the target reader an adaptive computation.
The independent audit now requires successful reads on the complete
exit filesystem with the same program and behavior, or a completed
native refusal for unusable intermediate text from invalid input.
An aborted lookup cannot prove rejection. Tests cover new members in
imported packages, a changed absence and unrelated files. The incremental
kernel audit passed over 2,099 declarations. The work list has 66 premises.
These are definitions of the observation boundary. The two complete
readers and the compiler's extraction still need to be fixed.

**3.4–3.5 · inventory and configuration.** The clean build including
P3Inventory checked 2,115 declarations and their dependencies. The
packet inventory requires the active files in order and checks copied
bytes against actual slices. Additional P3Options and P3Origins checks
bring the local incremental audit to 2,149. The expected target policy
now comes from the independent source reading. Compiler option decoding
must agree with it. A round trip preserves the boundary between flags
and collection pairs, including empty arguments and embedded delimiters.
The concrete option policy remains open.

**3.9 · statement independent of the auxiliary passes.** P3Statement.Full
uses the fixed language and toolchain and evaluates the exact reviewed
tree. P3Entry retrieves one file or the full package before interpretation.
P3Consequence proves existence of executions, deterministic agreement
and the warning counterexample under the actual byte and rejection
premises. The same process cannot pick a different exit tree. Work.discharge
allows six auxiliary proof witnesses without giving the author a choice
of language or toolchain. The incremental kernel check passed for 2,266
declarations. The fixed language and toolchain are still parameters.

**3.5, 3.8 and 3.10 · production links.** Single-file names no longer
acquire a leading slash when the modeled directory key is empty. P3Inventory
requires every active syntax tree to have exactly the independently observed
bytes. The clean build with these checks passed for 2,271 declarations.
P3Launch additionally requires agreement with the actual last native
command, including its executable, arguments, entry and environment after
retries. The new launch premise raises the number of proof fields to 67.
The incremental audit covered 2,294 declarations. The proof index in the
workbench links representative results for all ten categories. The Mac
workbench, pilot and assertion hygiene suite passed all 41 tests. The
separate standalone command still fails as intended on the recorded bug,
with both controls passing. No release credit.

**3.4 and 3.10 · configuration and audit.** The collection name model
proves first-free selection and preservation of existing lookups. The
native test passes with spaces, consecutive collisions and skipped suffixes.
The [subset probe](../../verification/phase3/dependencies.py) checked all
48 combinations on six generated packages. Basic, parallel, imports and
switch_comparisons required the three declared collection paths. No_alloc
and big_numbers needed the two runtime paths. The unused-local issue is
independent of these paths. Before freezing the external Odin configuration,
decide whether the declared collection paths accompany the files.
The [handoff map](../../verification/phase3/handoff.py) checks the 94
rules, 189 open items, 54 production requirements and seven intersections
against the original routes. Its link to proof fields is a navigation aid.
The Lean audit separately follows projection references from Work.discharge.
The earlier result cannot pass the same test because it lacks the final
invocation check. The local workbench, pilot, assertion hygiene and
Phase 2 checks passed all 67 tests. Translation inventory still matches
94 rules and 1,123 registered tests. These are separate counts.

**Earlier clean rebuild · Phase 3 remains open.** A clean development
run of `python3 verification/phase3/check.py` on this Mac compiled
the 147 additional imports and checked 2,319 theorem declarations and
their dependencies. It found all 67 premise projections in the body
graph of `Work.discharge`. No admissions. `--require-complete` refuses
promotion. This count includes imported and auxiliary results.

**3.4 · independent input.** P3Argv proves command grouping preserves
every word. P3Input determines the requested entry, effective flags,
collection shadowing and original bytes before the language reading.
P3Load checks the driver's root and policy against that selection.
A Mac probe revealed that simply changing the verb to check for
`transpile -o:speed` gives a usage error even on valid source. The
model now uses a checked build when needed and retains the optimization
flag. The invalid fixture must be diagnosed at byte 83. No changes
to the compiler. The following clean audit includes these changes.

**3.1, 3.7–3.9 · scope and native settings.** P3Fair fixes compiler
scheduling. Every finite sequence of task offers, any prior edit history
and every interference stream have a fair extension. The source and
target policy now carry the working directory, selected executable and
command. P3Odin constructs a direct invocation on the returned root
and uses the same independent Odin engine as a checked launch.
It models bare invocation and supplied dependency paths separately.
The latter uses the manifest location only. Lean checks that changing
its contents alone cannot change the directory lookup. Platform
projection and compiler correspondence still need proofs.

**3.9–3.10 · direct consequences and audit.** The paired diagnostic
must match an original source cause. P3Exact also proves that the
two warning witnesses read the actual fixture bytes, that any finite
sequence of choices extends to a fair schedule, and that the
independent native reader must finish to establish rejection of generated
intermediate text. The latest clean rebuild on this Mac checked 2,473
theorem declarations and their dependencies, including all 67 premise
projections. These are conditional proofs. The release gate still
refuses promotion. The Phase 3, pilot, assertion hygiene and Phase 2
test groups passed all 71 cases. The inventory matches 94 rules and
1,123 registered tests. The repeat dependency probe agreed on all 48
settings. Both controls passed three standalone modes. The known
unused-local example failed at 2:28 in all three, as before. The
compiler and vet were left unchanged. No Windows access.

**Independent syntax · December 19.** The previous packet obligation
allowed any otherwise well-formed compiler packet when the independent
reader returned no tree. It now requires an exact ordered parse of the
complete walk, including inactive file decisions. This is a conclusion
for *every* accepted request. The independent reader evaluates the
arguments, follows imports and derives the trees before applying the
remaining language rules. Its finite traces stabilize at every greater
depth. An unanswered read, a missing package and an incomplete tree
remain distinct. [Statement.interpreted](../../verification/phase3/P3Exact.lean)
proved that for a valid request the residual judgment receives the
unique fully parsed view. The first incremental Lean audit passed all
67 projected premises. These premises remain to be proved.

**Dependency closure and reverse direction.** The path decoder now
reduces in the kernel, including surrogate pairs. The import walk uses
the complete tree, keeps SDK references out of the source queue unless
overridden and preserves first lookup after options have been put in
reverse priority order. `Reach.closure` proves both inclusions for
every completed walk. `Reach.source` carries the result to all admitted
valid inputs. `Statement.fromTree` recovers the judgment of the original
source from a complete project with no compiler hypothesis. A fresh
Phase 3 build checked 2,642 theorem declarations and their dependencies
and all 67 premise projections. The additional kernel check for the
reverse direction passed. All 71 regression tests passed, and the
inventory matches 94 rules and 1,123 tests. No changes to compiler or vet.

**3.4–3.5 · lexical resolution.** Filtering of runtime test files now
uses the resolved directory, including aliases that cross the runtime
root in either direction. The binding reader reconstructs source
positions, frames and slots from each selected packet. It proves the
first eligible local and enforces direct writes to unconditional locals
in the source judgment. Every checked route must account for the
same slot. Grouped names, shadowing, the immutable write at bytes 83–84,
scoped syntax, inactive arms and UTF-8 location controls passed.
Generation receipts also use UTF-8 and handle root directories. The
incremental kernel audit checked 2,724 declarations and all 67 premise
projections. No claim that the compiler meets these obligations.

**3.1, 3.5–3.6 · admission and required host jobs.** The resource
condition now fixes a tool profile, a physically readable entry and a
finite source store. Excluding such a request for nontermination
requires an actual infinite host execution after successful preceding
jobs. The compile-time evaluator uses no fixed fuel bound. Proofs
connect each accepted schedule, returned values, final shared state
and ordered effects to standalone generation in both directions.
Tests cover trapped, divergent, reordered, duplicated and missing work.
A single protected write requires its exact diagnostic with the right
related slot. The incremental audit checked 2,853 declarations and all
67 premise projections. All 71 Python regression tests passed.

**3.9–3.10 · independent language requirement.** A reference
[Book](../../verification/phase3/P3Standard.lean) specifies options and
meaning directly for each platform and raw input. It cannot consult the
candidate interpreter, compiler result or cache history. The public
`Standard.Correct` statement requires delivery on those requests without
assuming model success. [Transfer](../../verification/phase3/P3Transfer.lean)
proves that the 67 operational requirements together with four new
adequacy requirements imply the public statement. The latter require
the same domain in both directions, exact initial settings, the same
permitted calls and possible and required outcomes, and the correct
source errors. An empty reference, a warning turned into an error or
a direct native rejection of valid output cannot satisfy this handoff.
The incremental audit checked 2,909 declarations and all 71 projections,
including a negative control. The handoff schema is now version 2.
The reference is still a parameter. Filling it using the compiler being
verified would make the claim circular.

**3.1 and 3.10 · minimum source rule and author worksheet.** The
literal rule now covers inferred and explicit integer locals, mutable
and immutable bindings and arbitrarily nested Boolean branches. For
these inputs the theorem requires standalone delivery and normal
effect-free execution without an interpreter validity hypothesis.
A declaration directly in the procedure body can pass without a
warning. The new test requests explicit vet there. Nested unused
declarations trigger the native diagnostic under ordinary options.
The warning counterexample still fails standalone checking at 2:28
in initial, cache-disabled and repeated runs. Both controls pass.

[The draft](../../verification/phase3/worksheet.py) has 67 operational
and five source fields. `Sheet.exactSheet` proves both directions.
The incremental kernel audit checked 3,013 declarations and all 72
projections. A draft has placeholders only for propositions. Supplying
the external reference and tools and constructing the internal witnesses
still require definition work. The checked reconstruction uses hypotheses
and contains no admissions. No production proof or release status changed.

**3.8–3.10 · direct paths.** [P3Paths](../../verification/phase3/P3Paths.lean)
proves preservation of the final explicit path for arbitrary user keys
and collisions, including `thor`. Source and target map each user key to
the same value. The target mapping has no duplicate keys. The flag
grammar preserves arbitrary path values, including embedded equals signs.
The native control exercising both
generated-name collisions and repeated overrides passes when the
directory is named `last`. Odin also accepts the original file with
`last=a`, but Thor generates an illegal import path for both `library`
and `thor`. The separate [probe](../../verification/phase3/import_paths.py)
exposes that failure in all three cache modes and in the checked command.
Keep both counterexamples on the record. No compiler code changed.

**Local validation.** The 78 tests across the Phase 3 workbench,
native pilots, assertion hygiene and Phase 2 checker passed. That total
includes checks identifying the precise failures. The separate standalone
and import compatibility probes still exit 1. The release inventory
still matches 94 rules and 1,123 registered tests. The path subset probe
tested all 48 combinations across six examples. Two examples needed two
collection paths, and four needed three. The clean Lean rebuild checked 3,042
theorem declarations and their dependencies. It recovered all 72 worksheet fields. The local
draft, inventory and test reports are in
`dist/validation/phase3-proof-sheet/`. Regenerate them with the
[workbench instructions](../../verification/phase3/README.md#reproduce).

**3.8–3.10 · accepted policy and ordinary commands.** The standalone
claim now fixes the original settings plus required project, runtime
and user collection mappings. No new behavioral options, editing or
retry are permitted. Bare checking remains a test control.

[Command observations](../../verification/phase3/P3Client.lean) tie
publication, launch and verdict to the same invocation. A link result
is invalidated by a new invocation or selection. Publication and spawn
must use those bytes. Run requires exactly one child and carries the
program's exit status through a separate continuation. The checks
distinguish returning 17 from failure to compile. The
[verdict model](../../verification/phase3/P3Verdicts.lean) requires a
reachable failure at the last reported site for unsafe and covers all
reachable attempted accesses for safe. Gaps and leaks stay distinct.
The proof worksheet now has 67 operational, five reference and four
command fields. The command and memory models still need their actual
source and native interpretations. No compiler changes or Windows work.

**3.1–3.2 · fixed scalar reference.** The [source definition](../../verification/phase3/P3Reference.lean)
takes precedence over the unfinished language definition for the
default 64-bit single-file scalar grammar. The byte reader characterizes
its input exactly. The proof covers immutable binding chains of arbitrary
length. The arithmetic uses target-width modular semantics and the
independent result agrees with named slot evaluation. The plain command
tests select the file from a closed directory and prove no other rule
can replace its answer. The conditional production theorems now give
consequences for package calls, executable publication, child execution
and memory verdicts without assuming successful classification.
The [native fixture](../../verification/phase3/fixtures/arithmetic.thor)
also runs through direct unedited Odin checking and a separate behavioral
test harness. The worksheet has 76 open proof fields. Their types and use
are checked. The remaining reference, toolchain and implementation
definitions still have to be supplied.

**3.9 · memory proof interface.** Lean proves that access safety on
every reachable prefix is equivalent to a startup and transition
invariant. The tests include an unbounded loop with an unreachable bad
state, a stale view after address reuse, an omitted call frame, a wrong
failure location, a search gap and independent fallback coverage. The
model requires an actual feasible path for an unsafe verdict. There is
no change to the search budget or to the executable.

**Previous local check.** The clean Lean build inspected 3,245 declarations
and their dependencies and found all 76 fields in the worksheet theorem.
All 84 tests passed across the workbench, native pilots, assertion hygiene
and Phase 2 checker. The serialized inventory regenerated the same draft.
The latest test and proof logs are in `dist/validation/phase3-proof-sheet/`
as `ordinary-suite.log` and `lean.log`.
The release inventory still matches 94 rules and 1,123 test registrations.
The independent readiness check continues to refuse approval. The two
compatibility probes remain red. Plain build, run and vet accept the unused
local with a warning. All three fail at the import with a single
`-collection:library=last=a` option. Original Odin succeeds with the same
source and option. The plain control works with `last`. No retries or edits
were used for direct Odin checking.

**3.1, 3.5–3.6, 3.9 · one source execution for all three commands.**
[Flow](../../verification/phase3/P3Flow.lean) projects a single
instruction sequence into runtime observations and attempted accesses.
An access requiring unavailable external information rules out a safe
verdict. It cannot by itself prove an error or waive output requirements.
A fault has an actual execution prefix. Prior observable effects survive.
[Plan](../../verification/phase3/P3Plan.lean) fixes selection, source
settings and execution of demanded host jobs. Only a genuinely infinite
job leaves a prepared supported request unanswered.

[Blocks](../../verification/phase3/P3Blocks.lean) and its
[interpreter](../../verification/phase3/P3BlockSteps.lean) fix a second
grammar under the 64-bit default profile. It composes lexical scopes,
four integer declaration forms, arithmetic, assignment, tests, loops,
output, slice storage, views, return and deferred release. The same
source fixtures have kernel and command checks. The first prints 10
and leaves its initial visible heap unchanged for every argument list
and stdin. The finite proof rules out other results and divergence.
The second has a stale read. The command comparison caught and corrected
the entry trace interval in the reference. All six spans agree. The
third requires an immutable-write error in a skipped branch.
The native tests do not execute the invalid access.

**3.9–3.10 · handoff schema 4.** The independent input is now
`remainingSource : Flow.Source`, replacing `remainingBook`. The
[fixed binding](../../verification/phase3/P3Reviewed.lean) derives
the verdict graph and observations from one runtime. The
[shared command theorem](../../verification/phase3/P3SameProject.lean)
uses the same decision for the same plain project even under different
cache histories. It preserves launch settings and arguments separately.
It applies to all remaining plans, conditional on the compiler theorem
and the correctness of those definitions. Lean checks the actual use
of build, run, vet and rejection projections. The 76 proof fields
stay unchanged. No rules have been promoted to release coverage.

**Checked locally.** The clean Lean rebuild inspected 3,672 theorem
declarations and dependencies, verified the common command connection
and found all 76 fields in the conditional theorem. All 88 workbench,
command, assertion hygiene and Phase 2 tests passed. The schema 4
inventory regenerated the same draft. The translation inventory matched
94 rules and 1,123 registrations. The independent readiness check
still refuses approval. Logs and the draft were refreshed in
`dist/validation/phase3-proof-sheet/`. No compiler sources changed.

**3.1, 3.5–3.6, 3.9 · calls and shared storage.**
[Reading](../../verification/phase3/P3CallSyntax.lean) builds the
package table before [expression checking](../../verification/phase3/P3CallExpr.lean).
The [body rules](../../verification/phase3/P3CallBody.lean) and
[activation machine](../../verification/phase3/P3CallSteps.lean)
cover forward calls, multiple files, recursion, short-circuit
operators, early returns, slice arguments, nested effects and deferred
release within a restricted grammar. Arbitrary nesting of calls
does not require a compiler search limit. Unrecognized forms delegate
the entire project. Ordinary build, run and vet use the same decisions.

[Source proofs](../../verification/phase3/P3CallTests.lean) establish
a unique result for every startup of the composed call example.
The observable lines are 2, 3 and 29. Both allocations are gone.
The current Mac vet conservatively reports undetermined here. A second
example has a stale read in a helper. Lean reproduces the seven
reported original spans. The native test uses vet only for that case.
[Command proofs](../../verification/phase3/P3CallProofs.lean) derive the
required executable behavior, child exit and verdict restrictions
under the general compiler theorem. These implications do not establish
correctness of the compiler itself. [Other checks](../../verification/phase3/P3CallCases.lean)
cover changed argument order, precedence, invalid signatures,
source offsets in an inactive arm and malformed package input.

**Checked locally.** The clean Lean build inspected 3,975 theorem
declarations and their dependencies. In addition to all 76 worksheet
fields, it traced each call example to the appropriate ordinary command
obligation. All 91 Mac workbench, command, assertion hygiene and Phase 2
tests passed. The translation inventory matched 94 rules and 1,123
registrations. Both the draft and its inventory reproduced byte for byte.
The 189 open entries in the original coverage register remain open.
Those entries and the 76 worksheet fields are different accounting
schemes. Neither is a percentage of completed language semantics.
The readiness check still refuses approval. Current local evidence is in
`dist/validation/phase3-proof-sheet/`. Compiler and vet sources stayed
unchanged during this pass.

**Linked packages and finite loading.** [Discovery](../../verification/phase3/P3Discovery.lean)
bounds the requests a finite effective store can generate, including
duplicates and cycles. It proves termination of the actual selection
pass of the model through settings and journal capture, for arbitrary
drivers and every permitted file set. The draft now applies
`Load.progresses` for the four loading branches. Their four exit proofs
remain separate. [Graph replay](../../verification/phase3/P3PackageProofs.lean)
reduces equality of the loaded source lists, including order and exact
bytes, to agreement on outgoing imports of the reference files.
This does not assume equality of all parser results on unrelated files.

[The fourth source rule](../../verification/phase3/P3PackageLink.lean)
selects ordinary local and collection imports, including file-local
aliases, named selections, wildcard imports and their retained
qualifiers. It links the previous call interpreter by physical directory
identity. [The fixture](../../verification/phase3/fixtures/modules) reaches
the same leaf through two paths. Its reference output is `21` for all
startup arguments and input bytes. Overriding the leaf changes the
output to `24`. The native tests exercise the same edit and restoration,
all three build profiles, vet and direct Odin. Visibility checks
diagnose three invalid uses at line 7, column 17.

**Definition review.** Each of the 94 rules has exactly one primary
[assignment](../../verification/phase3/definition_map.py) across 19 families
in the work list. The categories are 14 with partial source coverage,
69 requiring further source semantics, two for command behavior and
nine for implementation work. These are planning categories. Some have
useful lower-level proofs. None has new release credit. Missing,
duplicate and stale assignments fail the development tests.

**Checked locally.** A clean Lean build checked 4,154 theorem declarations
and their dependencies. The source and packet readers agree on all
outgoing edges in the three-file example. A reader omitting both
dependencies fails the comparison. The audit reached the build, run and
vet fields from the new command consequences. All 94 Mac tests passed,
then all 30 workbench tests passed with the added inventory test (95
distinct cases across both runs). The translation inventory matched 94
rules and 1,123 registrations. The final inventory regenerates both
the draft and the checked worksheet byte for byte. The production gate
still refuses approval. Evidence is in `dist/validation/phase3-proof-sheet/`.
No compiler or vet changes in this pass.

**Typed package extension.** [Record layout and resolution](../../verification/phase3/P3Types.lean)
and [closure over concrete calls](../../verification/phase3/P3Instances.lean)
cover file-local aliases, nominal records with scalar fields or nested
records, positional and named construction, projections, grouped
type variables and recursion. An unvisited generic body no longer
passes through unchecked. A lookup must match the symbol and all
concrete argument types. General proofs cover substitution, field
updates, instance origin and argument order at dispatch. The
[example](../../verification/phase3/fixtures/specialize) uses five
instances across three files. The independent model produces lines
`2`, `3`, `2` and proves all its attempted accesses valid. The public
command consequences remain conditional on production correctness.

The [inventory](../../verification/phase3/definition_map.py) now has
20 families, with 15 partial source rules, 68 further source rules, two
command rules and nine implementation rules. The new partial assignment
is `fn-specialize`. None of these counts proves completeness. A separate
invalid variant with `Reading` containing itself by value caused a Mac
build to abort. The restricted layout reader declines that graph.
It still needs an independent source diagnostic and compiler repair.

**Mac regression checks.** All 97 tests passed across the Phase 3
workbench and native pilot, Phase 2 checks and assertion hygiene.
The new program gave the required output on build and run in checked,
assertion-disabled and unchecked optimized modes. Vet reported `safe`.
Odin ran the unmodified transpile output using collection mappings.
Changing the type selection, record initializer or imported body changed
the output as expected. Four rejected edits produced locations in the
original files. The release inventory still matches 94 rules and 1,123
registrations. This was an inventory check, not a run of all those tests.
The development worksheet still has 72 proof placeholders.

**Clean Lean audit.** Checked 4,357 theorem declarations and their
dependencies, all 76 worksheet projections and the dependencies of the
three generic command proofs. The audit and regression logs, inventory
and draft are in `dist/validation/phase3-proof-sheet/`. The separate
production check still refuses approval because independent definitions
and proofs are incomplete. The compiler and installed commands are
unchanged.

**Compile-time requests.** [Source policy](../../verification/phase3/P3Policy.lean)
and [execution](../../verification/phase3/P3Schedule.lean) now handle
closed plain results, nested requests and known guard decisions across
the four modes. In required and debug modes a pure condition can be
needed to discover an active directive even if optional folding is off.
The model now keeps the runtime computation while using the host answer
to test reachability. It does not promote immutable runtime inputs to
constants. [General proofs](../../verification/phase3/P3StageProofs.lean)
show that increasing the scheduling budget beyond the site count cannot
change the schedule and that acceptance is equivalent to a finite
replay with the same behavior. Every successful trace has distinct
keys from the original sites. This does not bound helper execution.

[The staged case](../../verification/phase3/P3StageTests.lean) executes
five requests, skips three and produces `6`, `9`, `10`. Checked,
assertion-disabled and unchecked optimized build and run agree on this
Mac. Odin ran the standalone output with dependency paths only. The
source semantics establishes safety. The shipped vet abstains at
`#run`, an outcome the soundness contract allows. Changing the guard
makes the reference to `base` at bytes 341–345 illegal. Lean derives
the original operand and requires rejection under the command contract.
Build, run and vet all point to those exact bytes in the Mac test.
The inventory now assigns 17 rules to partial source coverage, 66 to
source work, two to commands and nine to implementation across 21
families. These counts measure areas, not percentage completion.

**Mac regression check.** The combined run of the Phase 3 workbench,
native pilot, Phase 2 checks and assertion hygiene passed all 99 tests.
The staged module adds 29 kernel examples, including mutations of the
guard, the transitive runtime barrier, operand legality and the host
result type. The separate inventory check matched 94 rules and 1,123
registrations. The production readiness check still refuses approval.

**Clean Lean check.** Checked 4,712 theorem declarations and their
dependencies, including all 76 worksheet fields. The staged command
proofs depend on the build, run, vet, invalid and rejected obligations.
The worksheet and obligation inventory regenerated byte for byte. Logs,
inventory and draft are in `dist/validation/phase3-proof-sheet/`. This
is development evidence only. The compiler and shell command are unchanged.

**Phase 3 · compile-time selection.** [Rules](../../verification/phase3/P3Choice.lean)
and [proofs](../../verification/phase3/P3ChoiceProofs.lean) cover the
first matching arm, missing earlier decisions, grouped labels and
exclusion of known duplicate ranges. A selected `when` contributes its
bindings to the enclosing scope. File-local conditions are resolved
before import discovery. In a linked body, constants follow the actual
import selection. [Command proofs](../../verification/phase3/P3CalibrationCases.lean)
now use either the direct call path or package discovery, with the
same execution plan in the direct case. The 53 kernel examples include
changes to transitive inputs and rejected malformed alternatives.
The definition inventory now has 18 partial source rules, 65 still
needing source coverage, two command and nine implementation rules.
These counts measure areas touched, not completeness.

On the Mac the [example](../../verification/phase3/fixtures/choice/main.thor)
printed 13 and 15 under the three profiles. A one-threshold change
produced the expected error at bytes 580–585 for build, run and vet.
The imported constant edit produced 21, 9 and 21 in sequence. Vet
also warned about possible leaks and unverified lifetimes in inactive
arms at 22:21 and 34:11. Record this separately from verdict soundness.

**Check of the selection rules.** A clean Lean build inspected 4,867
theorem declarations and the dependencies of all 76 worksheet fields,
including the new command proofs. All 102 combined tests and the added
import-edit test passed on the Mac. Regenerating the worksheet and
inventory produced identical bytes. The rule inventory matched 94 rules
and 1,123 registrations. The production check still refused approval.
Logs are in `dist/validation/phase3-proof-sheet/`.

**Phase 3 · owned slice results.** The [ledger](../../verification/phase3/P3Owners.lean)
tracks loans, whole owners, aliases and full views. It checks each
represented return against previous and pending releases. Its
[proofs](../../verification/phase3/P3OwnerProofs.lean) cover exit
accounting, invalidation through aliases and preserving the result
window across an internal return. The [example](../../verification/phase3/fixtures/owners/main.thor)
produces 4 and 8. The [command checks](../../verification/phase3/P3OwnerTests.lean)
also use a borrowed return and an edit that releases the first owner
too early. The 20-step source trace ends on the helper read at bytes
63–68, after a second allocation at the same site. Vet abstained on
the direct edit on the Mac. Only vet received the invalid runtime
variant. The source model does not accept a safe verdict for that edit.
Primary and related spans match in the tested refusal cases. An
additional caller diagnostic can follow a rejected helper. Full
diagnostic ordering is outstanding.

The first ownership definition lost the original read-only binding
across a runtime barrier. The [corrected rule and regressions](../../verification/phase3/P3ReadOnlyCases.lean)
preserve that origin through repeated barriers. The Mac tests confirm
the write and related declaration spans through a view and a chain of
aliases. This was a model correction. No compiler revision changed.

**Ownership checkpoint.** All 107 combined tests passed. After adding
the retained-alias test, the 38-test focused run also passed, including
the workbench and assertion hygiene. These runs overlap. A clean
development build inspected 4,974 theorem declarations. Rebuilding
the affected modules after the read-only change and rerunning the
full dependency inspection checked 5,007 declarations and all 76
worksheet fields. All workbench Lean sources and fixtures matched
the inspected inputs. The draft and inventory reproduced exactly.
Only the separate draft contains the 72 proof placeholders. The
94-rule inventory and 1,123 registrations match. The production check
still correctly refuses approval. Logs and regenerated files are in
`dist/validation/phase3-proof-sheet/`.

**Final bindings and stable loops.** Replaced early capture of a window
with a pending lexical slot. Static ownership and runtime execution
now read the current value at exit. An outstanding old owner survives
reassignment as a separate obligation. [Scope proofs](../../verification/phase3/P3ScopeProofs.lean)
cover cleanup, return and ownership preservation through any number of
accepted back edges. [The command example](../../verification/phase3/P3RenewTests.lean)
produces 0, 3 and 6 on the Mac. Both new native tests passed in isolation.
The dependency audit checked 5,112 declarations and 76 fields. A
repeated allocation inside a pure loop still requires generation
tracking. The pinned compiler rejects that form as an incomplete check.
The model leaves it for further rules.

**Signed indexing and traps.** Added a [mathematical index definition](../../verification/phase3/P3Subscript.lean)
and linked it to checked syntax and execution on local integer slices.
The [example](../../verification/phase3/fixtures/subscripts/main.thor)
and variants exercise computed bounds, omitted endpoints, lengths,
writes through a view and a pure loop over a borrowed argument.
The ordinary Mac tools reproduced the expected output. Vet still
abstained on the two computed endpoints and the pending package check.
[Trap consequences](../../verification/phase3/P3Stops.lean) preserve
the printed prefix and original source location and require nonzero
shell status. Four checked trap variants compiled. They were evaluated
only in the formal model. [The new examples](../../verification/phase3/P3SignedCases.lean)
also test read-only origins and malformed ranges. The inventory now
counts signed indices, traps and inherited slice authority as partial.
Explicit `#ro` and `#mut` still need source rules.

**Validation after signed selection.** All 110 tests in the combined
workbench, native examples, assertion hygiene and Part C batch passed.
A 42-test focused rerun after the indexing additions passed, including
the new native signed-view and compile-only trap cases. The batches
overlap. The incremental Lean rebuild and full dependency audit inspected
5,203 declarations and all 76 worksheet fields. All 143 Lean inputs and
fixture files matched the inspected copies. The register gate matched
94 rules and 1,123 test registrations. The proof-only handoff still
refuses readiness. Updated logs, worksheet and inventory are in
`dist/validation/phase3-proof-sheet/`. No compiler or installed command
changed. This work ran only on the Mac.

**Slice permissions and inferred writes.** The linked source reader
now attaches `#ro` and `#mut` to each affected parameter name and
checks both plain and specialized calls before staging. [The access
proof](../../verification/phase3/P3AccessProofs.lean) establishes
termination, soundness and completeness for finite paths in any finite
demand graph. [The diagnostic proof](../../verification/phase3/P3AccessSound.lean)
retains every represented conflict when the access pass succeeds and
preserves the function bodies. The claim is conditional on graph
extraction. It does not cover arbitrary Thor syntax.

The [calibration](../../verification/phase3/P3PermissionTests.lean)
uses a grouped signature and a forwarding helper. Swapping the two
actual arguments must fail at the read-only destination, with notes on
its declaration, the forwarded argument and the write. A writable alias
can itself require write access. Prefer the actual write in the trace
when present. This corrected a diagnostic difference exposed by the
native comparison.

**New compiler counterexample.** The [direct comparison](../../verification/phase3/permissions.py)
confirmed that ordinary check, build and vet all reject the swapped
arguments. All three accept both `#runtime(a)` and `#runtime(a[:])`
instead. The source rule preserves permission. No disputed program
was executed. Repair the compiler separately from the pinned workbench.

**Validation after slice permissions.** The affected Lean modules and
their downstream imports rebuilt on the Mac. The dependency audit
checked 5,274 theorem declarations. All 149 Lean and fixture inputs
matched the inspected copies. The [incompatibility result](../../verification/phase3/P3PermissionTests.lean)
derives a contradiction from a successful exit on either delayed
argument under the command theorem. Interpreting the native observation
as that exact exit still needs the production correspondence work.

The combined suite passed 116 tests. The focused run after extending
the probe to compare plain and JSON exits passed 38 overlapping tests.
The probe itself still fails on all six incorrect acceptances in both
formats. Valid controls ran checked, with assertions disabled and in
unchecked optimized mode. The translation inventory matched 94 rules
and 1,123 test registrations. The readiness check refused as intended.
The updated draft, audit and logs, including `permissions.log`, are in
`dist/validation/phase3-proof-sheet/`. Neither the pinned compiler nor
the installed command changed.

**Flat slice contracts and container effects.** The linked package
judgment checks explicit contract bodies, including unused definitions,
and applies each summary to the caller. The [command proof](../../verification/phase3/P3ContractTests.lean)
covers a chain that creates, writes, recursively borrows, forwards and
consumes an owner. It distinguishes failure at a read-only promise from
failure at a stale use in the caller. A known selector can narrow direct
two-source returns. Unknown selectors retain all alternatives. Conditional
transfer is checked per exit, including overwritten guards. The
[proofs](../../verification/phase3/P3ContractProofs.lean) cover arbitrary
represented argument lists, owner identities and guarded paths.

[The container model](../../verification/phase3/P3Containers.lean)
separates a ticket transfer at a stable address from relocation. A drain
releases all rows once and leaves the table releasable. Consumption
also releases the table. The signature reader now treats a single
explicit destination write as equivalent to the implied permission.
Kernel checks and local compiler tests agree on both spellings. The
container rules still need body and caller derivation. Keep those in
the source backlog. [Scope and tests](../../verification/phase3/README.md#ownership-contracts-on-direct-calls).

**Validation after contracts.** Rebuilt affected Lean modules and
dependents on the Mac. All 163 Lean and fixture inputs matched the
inspected copies. The kernel dependency walk checked 5,472 theorem
declarations, including the command consequences for caller and
callee errors. The combined suite passed 120 tests. One additional
destination and drain test passed separately. An overlapping 37-test
run checked the revised inventory and assertion hygiene. The positive
examples ran checked, with assertions disabled and in unchecked
optimized mode. The inventory matched 94 rules and 1,123 test
registrations. The 76-field worksheet still has 72 proof placeholders
and refuses release readiness. See `dist/validation/phase3-proof-sheet/`.
The compiler, installed command and pinned release evidence are unchanged.

**Unannotated wrappers.** The linked reader can now bind a chain of
direct wrappers that pass their parameters once each in any order.
The [derivation](../../verification/phase3/P3RelayProofs.lean) is finite.
It preserves the original bodies and requires a previous summary. No
successful round can bootstrap a contract from an unannotated cycle.
The [source tests](../../verification/phase3/P3RelayTests.lean) exercise
owned and borrowed results, a reordered Boolean guard, the caller's
cleanup obligation, diagnostics and rejection of unsupported inference.

A direct Boolean selector can refine a borrowed result to one known
source. The inferred interface of a wrapper keeps all possible sources.
An intervening exclusive call on an unselected input can therefore
still fail checking. See [the example and the scope of the rule](../../verification/phase3/README.md#ownership-contracts-on-direct-calls).
Keep this as a precision limit, not evidence of a memory error.

**Validation after wrappers.** Rebuilt the affected modules and checked
all 168 Lean and fixture inputs against the working copies. The kernel
audit reached 5,502 theorem declarations and dependencies. Eight contract
tests passed, including three new forwarding cases. The overlapping
workbench and assertion checks passed 37 tests. The translation inventory
matched 94 rules and 1,123 registrations. Readiness still refuses.
The current worksheet, handoff and logs are in
`dist/validation/phase3-proof-sheet/`. All work stayed on the Mac.
The compiler and release graph are unchanged.

**Row and destination bodies.** The [source reader](../../verification/phase3/P3RowSyntax.lean)
and [path rules](../../verification/phase3/P3RowPaths.lean) evaluate
Boolean choices, slot assignment, single-element append, early exits,
complete row traversals and deferred releases. The [heap proof](../../verification/phase3/P3RowEffects.lean)
connects one formal's actions to a conditional transfer, drain or
consume. The [command proof](../../verification/phase3/P3RowTests.lean)
requires complete discovery and a single mandatory failure. It leaves
other requests to later readers. The local compiler agreed on all
four original diagnostics across check, build, run and vet. The
unchanged successful example passed all three native profiles.

**Row execution.** The [trace rule](../../verification/phase3/P3RowTrace.lean)
expands a drain into individual releases at the deletion site. The
[typed caller](../../verification/phase3/P3RowTraceTests.lean) frees
the outer owner cleanly or attempts a read through the released row.
Lean checks safety in the first case and a four-site failure in the second.
The harness supplies the caller. Arbitrary source callers remain open.

**Migrated bounds.** The package reader had discarded the marker as a
comment. The model allowed a dynamic negative write in a migrated file
where checked execution should stop. The [definition](../../verification/phase3/P3Migration.lean)
reads the original package suffix and preserves the policy of the defining
file through generic binding. A negative constant in a marked file instead
requires a source error. The [two-file test](../../verification/phase3/P3MigrationTests.lean)
and [variants](../../verification/phase3/P3MigrationCases.lean) cover
both directions, spelling, slices, reads, writes and ordinary commands.
The Mac compiler already used the intended per-file behavior.

**Report and cache switches.** The earlier shared source rule could
delegate plain vet and detailed vet to different readers. The
[entry proof](../../verification/phase3/P3Profile.lean) now derives
selection of the same project after changing cache or display options,
including JSON and `--unverified`. The [command theorem](../../verification/phase3/P3Presentation.lean)
excludes contradictory safe and unsafe findings under these changes.
The native regression uses a live slice and a second project with a
retired slice. Only the live one runs. A build or run using
`--unverified` without vet checks is a usage error.

**Validation after file and command policies.** All 185 Lean and
fixture inputs matched their rebuilt copies. The Lean dependency audit
reached 5,883 theorem declarations and all 76 worksheet fields. The
125-test run after the row changes passed. The subsequent overlapping
suites passed 43 tests for bounds and 40 for reporting and cache options.
All 30 workbench tests passed again after updating the inventory.
The rule gate matched 94 rules and 1,123 test registrations. It does
not run those tests. The completeness gate still refuses approval.
The local worksheet, handoff and logs are in
`dist/validation/phase3-proof-sheet/`. The compiler and the release
graph are unchanged. Validation used this Mac only.

**Closed row callers and public calls.** The [caller reader](../../verification/phase3/P3RowMain.lean)
binds local names and helpers to their declarations. The [path check](../../verification/phase3/P3RowPlan.lean)
requires valid actual arguments even on an early return. It preserves
the order of effects on different formals, saved Boolean outcomes and
the separate cleanups of caller and helper scopes. The [machine](../../verification/phase3/P3RowMachine.lean)
loads, stores and transfers real headers in the modeled heap. The
[public entry rule](../../verification/phase3/P3RowInterface.lean)
checks for independent owners and writes back the list or slot.

[Every path](../../verification/phase3/P3RowSound.lean) must be safe.
[Agreement on output](../../verification/phase3/P3AllResults.lean)
also excludes an alternative silent or infinite run. The [command proofs](../../verification/phase3/P3RowApplications.lean)
apply these results to ordinary build, run and vet under the outstanding
correctness premises. The [tests](../../verification/phase3/P3RowExecutionTests.lean)
exercise two histories for one append, three for two appends, deferred
cleanup, overlap and a full list growing from eight slots to sixteen.
The old list retires, the row objects survive and the allocator suffix
is unchanged. Failure preserves the caller's heap. The mapped errors
for deleting a transferred owner or a drained row match the pinned build.

**Conservative row alias.** The pinned checker refuses a direct binding
of `alias := rows[1]` even if the last use precedes the drain. The
independent execution derives output 17 then 23 and an empty final
heap. The paired use after the drain is excluded from this positive
rule. The native test never executes the latter. Record this distinction
when reviewing the supported caller subset. No compiler change here.

**Joint ordinary commands.** [The theorem](../../verification/phase3/P3Ordinary.lean)
starts with supported ordinary requests for the same project, fair
attempts and finite required source work. Its correctness premise
implies the same ordered causes and no delivery for invalid programs.
For valid ones it ties the vet verdict, published binary and launched
child to a single source meaning. If that meaning is single-valued
the two executions agree after mapping locations. Otherwise each
preserves the mandatory choices. Both [source examples](../../verification/phase3/P3OrdinaryTests.lean)
depend on the build, run, vet, rejection and invalid-source fields.
The Mac comparison edited and restored one file, comparing the
published binary with a cache-disabled run.

**Validation update.** All 197 Lean and fixture inputs matched their
rebuilt copies. The incremental dependency audit reached 6,279 theorem
declarations and all 76 worksheet fields. The separate 38-test run
for joint delivery, workbench checks and assertion hygiene passed.
The Mac suite passed 130 tests. The 38-test run overlaps those
suites and includes one new test for editing and restoring the file,
bringing the combined total to 131 distinct test methods.
The rule inventory still matches 94 rules and 1,123 registrations. No release approval or changes to the
pinned compiler.

**Mixed destinations and parallel assignment.** The
[reader and plan proof](../../verification/phase3/P3PlacePlan.lean)
derives operand arity and the ordered schedule from the actual independent
reader. Destination capture precedes all right sides. Commits read the
current record and use saved slice windows. The [stack proof](../../verification/phase3/P3Arrangement.lean)
pairs any number of positions with their captured addresses without
consuming enclosing operands. The runtime, permissions, owner ledger,
contract pass and stage evaluator share this permutation. A qualified
type in a declaration cannot be confused with a field destination.

The Mac example and seven successful variants check repeated and
overlapping destinations, discard effects, header replacement, a
computed base and nested fields. The checked trap after two destination
calls occurs before the next address and all values. The native tests
compile the trapping case without executing it. Three immutable writes
now carry all three sites and the original binding. The model had
accepted a swap of two scoped headers. It now rejects that borrowed
rebind, including through a direct alias or in a nested branch. Ordinary
headers with explicit deferred cleanup can swap. Two scoped buffers can
exchange elements. The host trace for the staging case contains only
the explicit `#run`, with the second call forced to runtime.

The [joint result](../../verification/phase3/P3PlaceDelivery.lean)
derives delivery and vet obligations from any successful calibration.
It also covers the scoped failure and the three immutable sites.
The pinned compiler refuses a parallel element write in a helper with
`.write(xs)` during build, run and vet. Two sequential writes work.
The independent model accepts the parallel write, expects 42, and
distinguishes the forbidden `.read(xs)` variant. Keep the two checkers
separate. See the [boundary and limitations](../../verification/phase3/README.md#parallel-assignment).

**Validation update.** The incremental Lean rebuild and dependency audit
checked 209 inputs, 6,410 theorem declarations and all 76 worksheet
fields. The Mac run passed 134 tests. Two more interaction tests passed
in the follow-up, for 136 distinct methods. This includes the Phase 3
workbench, native pilots, assertion hygiene and Part C checks. The
registered translation gate remains at 94 rules and 1,123 registrations.
The release readiness check still refuses the incomplete definitions.
No compiler update, release change or Windows activity.

**Runtime selection and conditional assignments.** The
[decision work](../../verification/phase3/README.md#runtime-selection-and-conditional-writes)
connects five more rules to an independent source interpretation.
Selectors run once, later labels short circuit, a default may appear
first and a skipped assignment preserves target effects. The generic
proofs cover signed interval boundaries, priority for an arbitrary
list of decided answers, stack cleanup for any destination count and
preservation of the heap across silent steps in both execution and vet.
The command proofs require the exact 23-line trace and the two
original write locations on the immutable variant. The Mac compiler
rejects that variant but also reports broad, overlapping sites.
The formal requirement stays precise. The diagnostic repair is separate.

**Validation update.** The incremental Mac rebuild and kernel audit
checked 218 Lean and fixture inputs, 6,489 theorem declarations and
dependencies and all 76 worksheet fields. The main run passed 139 tests.
Two additional native methods passed in the follow-up, for 141 distinct
methods. The final inventory and assertion checks passed again. The
translation gate still lists 94 rules and 1,123 registrations. There
are 72 draft proof slots, with the remaining source, trusted tool and
production definitions still open. The readiness check refuses approval.
No compiler changes, Windows activity or release changes.

**Bound driver and missing imports.** The
[worksheet](../../verification/phase3/worksheet.py) now derives the
loader from the original grouped arguments and the shared diagnostic
rules. It cannot supply a different driver to the proof. The general
construction remains available for the equivalence theorem. The concrete
assembly has six inputs. The driver needs the original argv because
`--odin-compatible` is stripped from the native selection flags. An
operand or an argument after `--` cannot set that policy. Each active
file in the actual snapshot supplies its own setting. The
[availability proof](../../verification/phase3/P3DriverRoute.lean)
starts with a prepared translation and successful project derivation.
It constructs the successful selection, matching syntax, original flags,
per-file policies, SDK and read evidence. It assumes no compiler success.
The toolchain exit field follows from the bound driver. Three general
exit fields remain open after the four progress proofs and this fifth proof.

The loader used to lose the position of a failed transitive import.
Keeping only the head of the work queue is also insufficient. A missing
sibling takes priority over a broken child because the compiler checks
the imports of a package before descending. [The source definition](../../verification/phase3/P3Missing.lean)
and [packet reader](../../verification/phase3/P3DriverImports.lean)
compute the origins separately. A negative binding is distinct from a
missing response. The [source theorem](../../verification/phase3/P3MissingApplication.lean)
requires the same first cause for build, run and vet for the competing
failure example regardless of the remaining language rules. The
[operational theorem](../../verification/phase3/P3DriverFailure.lean)
connects observed failed advances at any depth to the matching reader
and rejection. The span includes the import keyword and alias but omits
trailing selectors. The Mac test checks the first failure, repair exposing
the second failure and successful rechecks after both repairs. Handling
an error inside the current batch, exact speculative reads and proving
the two readers equivalent for all imports remain open.

**Validation update.** The incremental Mac rebuild and audit checked
228 Lean and fixture inputs, 6,677 theorem declarations and dependencies,
and all 76 fields. The 144-test run passed. The final 40 checks included
the additional native regression, giving 145 distinct passing tests.
The inventory has 94 rules and 1,123 registrations. Of the rules, 44 are
partially defined, 39 require source work, two require command work and
nine require implementation work. Those categories describe gaps, not
percentages. The separate draft has 71 proof placeholders. The readiness
check still refuses approval. No compiler edits or Windows activity.

**SDK projection and backing reads.** The [resource reader](../../verification/phase3/P3Resources.lean)
records physical directory and file observations separately from proposed
output links. [The exact read proof](../../verification/phase3/P3ResourceProofs.lean)
and [publication proof](../../verification/phase3/P3ResourceDelivery.lean) cover
changed observations, conflicting producers and retrieval by the target reader.
The [mirror](../../verification/phase3/P3Mirror.lean) selects shared roots,
changed ancestors, raw overlays and filtered runtime siblings. A [translation
step](../../verification/phase3/P3Projection.lean) now computes the dependency
trace before publication. The worksheet cannot select a second asset reader.
[Kernel cases](../../verification/phase3/P3MirrorTests.lean) checked the
projection. The ordinary Mac test observed resource changes in an imported
package under three compiler profiles. The 11 existing SDK cases passed.
A complete planner, source classification and directory observation
correspondence with Rust are still open.

[Sender preservation](../../verification/phase3/P3ResourceSend.lean)
covers every actual retry in a successful delivery. [Route accounting](../../verification/phase3/P3MirrorRoute.lean)
establishes both directions of membership against the plan computed
from the same upstream draft. The theorem about ordinary execution
still requires the common pass and cache obligations. It compares the
ordinary and isolated results semantically.

**Resource validation.** The incremental Mac check compared 236 Lean
and fixture inputs, walked 6,852 theorems and their dependencies and
rechecked all 76 fields. The focused 75-test suite passed, including
the new cold and warm package case, existing SDK tests, worksheet
mutations, assertion hygiene and the Phase 2 checks. The inventory gate
matched 94 rules and 1,123 test registrations. Schema 6 records the
five assembly inputs and fixes the projection and reader. The draft
still contains 71 proof placeholders. The completion check still refuses
approval. No compiler edits or Windows activity.

**Integer operators and predicates.** The [new reader](../../verification/phase3/P3Decisions.lean)
preserves evaluation of the needle and every list element, checks
element context and identifies all mismatches. [Power](../../verification/phase3/P3ArithmeticProofs.lean)
has a width-independent proof and a runtime trap rule. [Specialization](../../verification/phase3/P3PredicateProofs.lean)
requires every predicate after substitution. The joint example prints
18 lines in both the model and native execution. It includes two concrete
specializations and a host request. The inventory assigns 94 rules to
26 families. Six moved from needing a source definition to partial
source coverage. This does not establish general array semantics.

**Additional compiler discrepancies.** Check, build and vet accepted
both `n ** -1` and `n ** (1-2)` for runtime integer `n`. Follow the written
`expr-power` rule in the definition. A negative constant exponent must
be rejected. With a variable exponent, all three native profiles trapped
on a negative argument. The failing right half of a compound `where`
predicate highlights only the true left half. Comma-separated constraints
already report the right clause. Keep both discrepancies as explicit
failed comparisons against the pinned compiler.

**Inspection and binding.** Schema 7 fixes the scanner input and
ordered syntax trees from the original snapshot and limits the
binder's successful result to active sites, bindings, graph and layouts.
The [route proof](../../verification/phase3/P3InspectionRoute.lean)
uses the original image requirement to derive effective membership and
node order, including overlays. The same 76 fields remain in use. The
selection hole now asks for the residual read and binding facts.
Rejection, faults and divergence stay distinct. An incomplete packet
list cannot be replaced with a successful output by the binder.

**Arithmetic and inspection validation.** The incremental Mac kernel run checked 247 Lean and fixture inputs, 7,143 theorem declarations and their dependencies and all 76 worksheet fields. The 150-test run passed. The additional membership diagnostic test and the 65-test follow-up passed (the suites overlap). The inventory check matched 94 rules and 1,123 test registrations. The new operator comparison deliberately reports the two differences above. The draft still has 71 proof placeholders. Production approval is still refused. No changes to the pinned compiler or Windows activity.

**Lexical writes.** The [front pass](../../verification/phase3/P3Inspection.lean)
now checks the records of unconditional local assignments against the
exact name slots computed from the selected packets. The worksheet
derives `Locals.Recorded` from pass success. It no longer asks for this
fact in the remaining selection proof. Fourteen cases cover swapped
slots, shadowing, missing uses, conflicting duplicates, the wrong file
and multibyte spans. The kernel audit also checked cross-run agreement
for different binders on one snapshot. The updated count is 7,154
declarations and their dependencies. All 76 fields remain connected.
The general resolution algorithm and its agreement with the compiler
still need work.

**First-order callbacks.** The source reader now carries
function type aliases, parameter and result types, purity and concrete
callback addresses through specialization and reassignment. The checked
fixtures exercise a generic target including `#run`, a borrowed input
and independent slice result, a guarded void action and a nil trap.
The kernel checked the source evaluations and four rejection spans.
The matching native tests passed. Vet abstained on the mixed dispatch
fixture. The dependency audit checked 7,446 declarations, 255 source
and fixture inputs, and all 76 worksheet fields. The four conversion
errors agree with the native compiler at their original byte ranges.
The inventory now lists 51 partial rules, 32 needing source meanings,
nine implementation rules and two command rules. These counts describe
open work. They do not establish a percentage of the theorem.

**Trailing inline callback default.** The independent reader checks
runtime captures at the declaration. A generic call only needs the helper
when the argument is absent. The private address and argument order have
checked proofs. The three Mac tests distinguish selection, override and
a forbidden capture, including the original reference to `b`. This moves
`call-default` to partial coverage in the 28-family register.

**Source edit law.** The command boundary now records
original and updated files. Schema 8 adds a fifth command law for
source edits. The local test applied five revisions and confirmed a
second pass did nothing. Plain vet emitted a verdict. Both apply runs
correctly omitted it. One script must account for the whole batch before
selecting any future target, command or cache history. A run after an edit
preserves the original behavior, and an unsafe report must describe a
matching original trace. The proof handles coalescing positions without
assuming a reversible offset map. Lean checked the refusal of a stale
trace, a missing alternate configuration and an edit dropping an access.

**Ordinary commands after a batch.** The dependency check followed all
three post-edit theorems to both the edit law and the corresponding
command law. These are conditional results. It checked 7,551 theorem
declarations and all 77 worksheet fields. The 72 remaining draft proof
slots have no effect on this check. Compared all 267 proof and fixture
inputs. The Mac passed 97 pilot tests in three batches (92, 2 and 3),
26 declaration tests and 65 workbench, hygiene and Phase 2 tests.
The floor matched 94 rules and 1,123 registered tests. Release still
refuses. The evidence is in `dist/validation/phase3-proof-sheet/`.

**Direct result queries.** A type witness can now depend on a later alias
and a generic procedure. The kernel checked the output order, the inferred
type and all four diagnostic ranges. The Mac tests observed the same
outputs without a witness call. Errors in plain build, run and vet
highlighted the offending argument or the enclosing query as appropriate.
The kernel followed the selected query to build, run and vet and both
rejected queries to the diagnostic and refusal laws. The inventory now distinguishes 53 partial rules, 30 unresolved
source rules and 11 command or implementation rules in 29 families.
Use `python3 verification/phase3/handoff.py --status` for a short breakdown.

**Latest definition audit.** On this Mac the dependency walk checked
7,602 theorem declarations and all 77 worksheet fields. Compared 272
Lean and fixture inputs. The 99 native pilot tests passed in four
batches (92, 2, 3 and 2) with 26 declaration tests, four query and
translation tests and 66 workbench, Phase 2 and hygiene tests. The
translation floor still matches 94 rules and 1,123 registrations.
These are 195 test cases, separate from the translation floor. The
draft still needs the source continuation, reviewed tools and the five
assembly inputs before proof-only work can begin. No compiler change.

**December 20 · Dependent type defaults.** The package judgment now
binds one trailing scalar result parameter from the callback signature
and the earlier value parameters in the witness. It preserves the name
in reflection, excludes the type from runtime calls and checks explicit
scalar choices. The first mismatch test caught an extra stack entry in
the model. A neutral diagnostic marker now survives the permission pass.
The Lean cases recovered the same nine effects and rejected the mismatch
at bytes 503–531. Eight focused native tests passed on this Mac.
The expanded register has 30 families. General dependency expressions,
multiple named results, unresolved-witness diagnostics and interacting
defaults still need rules. The native dispatch check follows below.

**December 20 · Command selection.** The worksheet now reconstructs the
Odin executable, verb, file or package entry and regular flag sequence
from the delivered settings and specific platform inputs. A malformed
image fails in the model. Successful retries retain the entry and action
and use the final files. A separate publish configuration cannot replace
the ordinary build, run or vet flags. The proofs begin at the delivered
settings. Agreement with the actual CLI and the host's platform inputs
and feedback remains open. The kernel checked 7,782 declarations across
281 verified inputs. All 67 workbench, earlier-stage and hygiene checks
and three driver regressions passed. The floor matched 94 rules and
1,123 test registrations. The completion gate still refused release.

**December 20 · From command line to native invocation.** The original
snapshot omitted the working directory. It now carries the directory
and arguments separately. A lowering result supplies code and an entry
without choosing the command settings. The [route proof](../../verification/phase3/P3EnvelopeRoute.lean)
connects all five modeled passes and discharges the settings assumption
above. This supplies the command field of the worksheet.
[Nine switches](../../verification/phase3/P3Mode.lean) survive into
the last native call in their original order, with duplicates, even on
retry. This is handoff schema 10. The 108 pilot and call tests passed
on the Mac. A further test used a single absolute entry from two working
directories. Each selected its own relative collection and output in
checked, assertions-disabled and unchecked release configurations. This
test produced 17, 29 and then 17 when returning to the first directory.
The refreshed kernel audit checked 7,883 theorem declarations and their
dependencies. All 286 inputs matched. The 68 workbench, Phase 2 and
assertion hygiene tests passed, bringing the distinct test count for
this checkpoint to 180 including the three driver regressions. The
release check still refuses to claim completeness. The production
correspondence, cache and platform obligations remain open.

**December 20 · Caller metadata.** The source reader now distinguishes
positional captures from whole-call captures and original line numbers.
The [proofs](../../verification/phase3/P3CaptureProofs.lean) and
[command cases](../../verification/phase3/P3CaptureDelivery.lean) cover
one effectful argument, a local procedure alias, a callback with renamed
parameters, omitted and overridden defaults and a required host call.
Three rejected sources matched the Mac locations in build, run and vet.
The pinned compiler also removed an unused import during `vet --apply`
and changed both a runtime and a compile-time result. Keep the original
semantic requirement. A repair is separate from this definition pass.

**December 20 · Observable positions and edits.** On a reduced
[program](../../verification/phase3/fixtures/metadata_edit/before.thor)
the [probe](../../verification/phase3/metadata_edit.py) reproduced the
change from 6 and 7 to 5 and 6 in all three profiles. The edit was stable
on a second apply. Lean accepts the token replay, computes both outputs
on the exact sources and proves that **no** diagnostic position map can
satisfy the semantic edit requirement. Keeping the line terminator
preserves the two observed numbers in this example. The missing rule
is in the pinned implementation. No compiler files changed.

The dependency audit checked 8,047 theorem declarations, all 77 worksheet
fields and all 295 verification inputs. The development run covered
106 pilot cases and 68 workbench, Phase 2 and hygiene tests. The first
104-case run had one standalone Odin crash (exit by signal 11 in
`test_parallel_places`). The case passed on rerun, as did 12 additional
runs against the same generated files. The original crash remains
unexplained. The two new tests and the final metadata group also passed.
The release inventory matched 94 rules and 1,123 registrations. The
strict edit probe and completeness check remain red. Logs are under
`dist/validation/phase3-proof-sheet/md-*`. The worksheet still needs
independent source and tool meanings and five assembly inputs.

**December 20 · Declaration policies.** [Shared attribute parsing](../../verification/phase3/P3Attributes.lean)
now feeds [binding checks](../../verification/phase3/P3AttrUses.lean),
[allocation checks](../../verification/phase3/P3Allocation.lean) and
[ordinary edit replay](../../verification/phase3/P3EditRules.lean).
The Mac comparisons distinguished lexical uses in runtime branches
from inactive compile-time arms. They also caught two range mismatches
in the model and a missing distinction between calls to the same helper
with different arguments. The model now retains original positions and
carries scalar and callback facts into the selected body. The
[graph theorem](../../verification/phase3/P3AttrProofs.lean) handles
arbitrarily long paths through the admitted summaries. [The body
proof](../../verification/phase3/P3AttrIntegrity.lean) starts from a
successful policy check and rules out a top-level creation or release
step in any selected procedure reached by those paths. The
[command cases](../../verification/phase3/P3AttrDelivery.lean) require
the real command laws. The [edit theorem](../../verification/phase3/P3AttrEdits.lean)
uses the same plan for protected sites and cross-configuration behavior.
File-wide policies, general effect inference, complete use lists and
the projection of advisory reports remain open. The compiler is unchanged.

Local validation checked 306 inputs and the dependencies of 8,279 theorem
declarations. All 77 worksheet fields reached the public theorem. The Mac
passed all 112 pilot cases (111 together plus one added argument-context
case) and 68 workbench, Phase 2 and hygiene tests. The floor still matches
94 rules and 1,123 registrations. The completeness check still refuses the
handoff. Evidence is under `dist/validation/phase3-proof-sheet/at-*`.
The three declaration rules now have partial coverage. No release claim
changed and no Windows machine was contacted.

**Multiple results and optional control flow.** [Typed result lists](../../verification/phase3/P3Results.lean)
cover direct calls with plain values and Boolean status. Preserve the order
of the result types through specialization, read named slots by original
site, and keep the status separate from earlier payloads. The new
[frame proofs](../../verification/phase3/P3ResultProofs.lean) give the
order change in both directions, success and failure paths, and transfer
through pending operands and deferred cleanup. The finite host rejection
witness now recognizes an actual helper trap and keeps the original
operation as a related site of the required evaluation. Running out
of steps does not certify rejection. The combined example passed on this
Mac in all three native modes and via standalone Odin. Vet abstained.
The mask tests exercised all eight discard patterns on both outcomes.
The [return trace](../../verification/phase3/P3ResultTrace.lean) follows
the saved caller through unpacking to the next expression, for both
ordinary execution and vet. The incremental audit verified 313 inputs,
8,359 theorem declarations and all 77 worksheet fields. All 118 Mac pilot
tests passed (116 together plus two new cases in a focused rerun) as did
68 workbench, Phase 2 and hygiene tests. The translation floor matched
94 rules and 1,123 registrations. The completeness check refused approval.
See `dist/validation/phase3-proof-sheet/op-*`. No compiler change or
Windows activity.

**Typed iteration.** The [reader](../../verification/phase3/P3Iteration.lean)
resolves integer ranges and by-value slice headers before the iteration
name becomes visible. In the Mac probe, an effectful lower expression
ran once, the upper expression ran on each test and the inclusive last
visit needed no extra test. The endpoint-saving proof applies only to
stable expressions here. See `dist/validation/phase3-proof-sheet/lo-probe.log`.
The first jump implementation would have left the enclosing loop on a
break in a nested switch. The new rule distinguishes those targets
while preserving every pending cleanup. [Iteration.observations](../../verification/phase3/P3IterationTrace.lean)
connects the conversion to both runtime behavior and vet on any heap.
All seven new native tests and 19 existing typed-loop tests passed on
this Mac. Vet returned safe for the combined example and the three
narrowing paths. The last path panics on its first unrepresentable index.
Disabling assertions retained the panic but omitted the location.
The incremental Lean audit checked 320 inputs, 8,463 theorem declarations
and all 77 worksheet fields. The 68 workbench, Phase 2 and hygiene tests
passed. The translation floor matched 94 rules and 1,123 registrations.
Production approval remains blocked on the missing definitions and
proofs. Evidence is under `dist/validation/phase3-proof-sheet/lo-*`.
No compiler edits or Windows activity.

**Field promotion.** [Source rules](../../verification/phase3/P3Promotion.lean)
now retain the original cell, mutability and offset across receiver
shadowing and nested promotions. The [path and use proofs](../../verification/phase3/P3PromotionProofs.lean)
check arbitrary depth, reads of the current cell, field writes and
the earliest use of a tagged declaration. The earlier diagnostic lookup
tried to find the receiver spelling at subsequent field reads. It now
discards ranges that cannot contain the earliest use before looking
up the original token. The [delivery checks](../../verification/phase3/P3PromotionDelivery.lean)
cover the fixture before and after the observed edits and seven error
locations. On this Mac the three new pilot tests, 50 existing using
tests and 68 support tests passed. The pinned compiler incorrectly
warns on the generic parameter at line 6. Two applications of vet
preserved it, its reads and the output. Vet returned undetermined.
Leave that warning for a separate compiler change.

The incremental audit covered 326 inputs and 8,548 theorems, with all
77 worksheet fields still used. See `dist/validation/phase3-proof-sheet/use-*`.

**Five commands, one installation.** Previously the assumptions could
enable generation and checking while leaving ordinary build, run or
vet unavailable. [Installation](../../verification/phase3/P3Installation.lean)
groups these commands by actual tool and ordered collection settings.
The [joint theorem](../../verification/phase3/P3Joint.lean) requires
only the initial physical entry and the CLI facts for each variant.
[Activation](../../verification/phase3/P3Availability.lean) derives
nonempty ordinary domains from the controls. [Literal depth](../../verification/phase3/P3Floor.lean)
constructs a finite store for each nested program after the platform
is fixed. The draft now requires an installation, with no free tool
binding after that choice. This is handoff schema 11. The 69 support
tests and nine selected native tests passed on the Mac, including
alternating success, immutable failure and success at the same path,
and all six standalone collection examples. The compiler is unchanged.

The installation audit covered 331 inputs and 8,683 theorems. All
77 worksheet fields were used. Evidence is in
`dist/validation/phase3-proof-sheet/joint-*`.

**Startup and verdict.** [A further projection](../../verification/phase3/P3FloorDelivery.lean)
now requires a published image, a launched child and a clean vet exit
for every member of the literal family. An empty-input observation
alone used to admit a model that consumed input or predicted a memory
fault elsewhere. The new [controls](../../verification/phase3/P3FloorTests.lean)
exclude both and a model that ignores additional arguments. The three
selected native tests passed, including all four binding forms at two
depths with arguments and binary stdin. The native probes observe output
and status. Preservation of unread bytes is a formal requirement.

The incremental audit covered 333 inputs and 8,693 theorems. All
77 worksheet fields were used. The 69 support tests and translation
floor passed. The readiness gate refused production completion as
expected. Evidence is in `dist/validation/phase3-proof-sheet/lit-*`.

**Native companions.** [A shared procedure grammar](../../verification/phase3/P3Companion.lean)
covers scalar reads, comparisons, slice indexing, subviews, length and
slice writes. The native suffix now selects Odin bounds before
specialization. [Multi-file replay](../../verification/phase3/P3ProjectReplay.lean)
requires the complete ordered input on all three ordinary commands and
a successful discovery, staging and execution trace. It also supports
exact nonempty lists of static errors. The [delivery proofs](../../verification/phase3/P3CompanionDelivery.lean)
cover success and a two-byte rejection in a native helper. The five
selected Mac tests, 69 support tests and translation floor passed,
including extension changes at a warm path, sharing, checked traps
and a host call. The inventory has 64 partial rules, 19 awaiting source
definitions, nine implementation connections and two command policies.

The mixed-file audit covered 340 inputs and 8,769 theorems. Evidence
is in `dist/validation/phase3-proof-sheet/mix-*`.

**Compile-time correspondence.** The operational evaluator used to lose
the related trap site retained by the reference. Both now use
[one diagnostic rule](../../verification/phase3/P3Host.lean).
[Two-file replay](../../verification/phase3/P3HostProject.lean) and the
Mac tests require the request in `main.thor` and the failing operand in
`helper.thor`. Build, run and vet rejected the error, accepted a corrected
helper and rejected the restored error with both locations.
[Plan correspondence](../../verification/phase3/P3HostBridge.lean) and
[host steps](../../verification/phase3/P3HostAlignment.lean) now yield
a route from original files to the source classifier, including missing
replies, internal delays, divergence and original effects.
[The write proof](../../verification/phase3/P3SourceRouteTests.lean)
derives the settings, domain and exact rejection from both grammars
on three ordinary commands. The route still requires a path for every
physical entry and runtime correspondence for ready plans.

The incremental audit checked 347 inputs, 8,868 theorems and the use
of all 77 worksheet fields. All five selected native tests and 69
support tests passed. The translation floor matched. The readiness
gate still rejected completion. Evidence is in
`dist/validation/phase3-proof-sheet/align-*`.

**Vet replay.** Previously a checker could always report undetermined
with one unspecified gap. [The strengthened claim](../../verification/phase3/P3VetDelivery.lean)
requires the decision implied by the observed path queue, startup checks
and independent entry proof. The original source safety or violation
requirement remains. [Queue induction](../../verification/phase3/P3VetQueue.lean)
accounts for all branches and the existing 32-path bound. Reason display
and cleanup counts are checked separately. Four Mac tests passed, including
36 combinations of compiler configuration, presentation and source.
The real execution still needs to supply the internal analysis observations.

**Definition audit.** [An exact dependence test](../../verification/phase3/P3DefinitionCoverage.lean)
shows when all completions of the remaining language definition agree
on the source answer. A stopped walk gives no answer. On build, run
and vet, numeric multiplication in a print call is fixed and constant
string repetition still needs a definition. [Regression sentinels](../../verification/phase3/P3DefinitionCases.lean)
also expose concatenation and interpolation. The test measures dependence,
not the correctness of rules that already have a definition.

All four example programs passed ordinary build, run and vet on this
Mac with checked, assertions-disabled and unchecked release settings
(optimization for build and run only). The incremental audit checked
353 inputs, 9,095 theorem declarations and all 77 worksheet fields.
It now inspects the named proof even when the consumer is outside the
two namespaces followed for its helpers. Both vet consumers reached
the real command field. The 69 support tests passed, the 94-rule
translation floor matched and the readiness gate still refused
completion. Evidence is in `dist/validation/phase3-proof-sheet/vet-*`.

**String repetition and sequence concatenation.** [Lean](../../verification/phase3/P3ConstantProofs.lean)
checks the byte limit and the contents of every successful chain. The
[physical tests](../../verification/phase3/P3DefinitionCases.lean) now
fix both operator examples for all three ordinary commands. The compiler
experiments exposed two gaps in the first draft. The element type has to
be selected across the whole concatenation, including grouped empty
arrays. A compile-time switch must reject duplicate text labels even
when their spellings differ. Corrected both source rules. The inventory
now counts 66 partial source rules, 17 awaiting a source rule, two
command policies and nine implementation connections.

Six local test methods passed, including the 21-line output comparison
and twelve operator error spans. Independent Odin ran on the exact
emitted package using only collection mappings. The additional switch
checks compare the reported duplicate label. The 69 support tests passed
and the release floor matched. [Imported constant cases](../../verification/phase3/P3ConstantImports.lean)
also passed with qualified and selected names. A change in the dependency
alone moved the result from 21 to 23. All 19 wider calibration tests passed,
including the six operator and control tests above.

**Completeness of the dependency test.** [The new theorem](../../verification/phase3/P3DefinitionTotal.lean)
derives an eventual stable classification for every entry in a finite
physical store. This includes cyclic import graphs and failed reads.
Changing a plain command while retaining the canonical request and store
cannot change whether a definition is missing. The reference is independent
of remaining source rules exactly when no entry can select the remainder.
Interpolation is still an explicit counterexample for each ordinary profile
on the example platform. The incremental audit checked 362 inputs,
9,339 theorem declarations and their dependencies, and the use of all
77 worksheet fields. This includes the new build, run and vet consequences
for constant expressions. The separate draft still has 71 proof slots.
See `dist/validation/phase3-proof-sheet/seq-*` for the logs.

**Phase 3 · interpolation.** [The field reader](../../verification/phase3/P3RichSyntax.lean)
preserves the original byte locations of nested terms and format errors.
The [command example](../../verification/phase3/fixtures/rich/main.thor)
uses an observable value, width and later field. The kernel derives
the order 7, 4, 2, formatted output, and restoration of the initial heap.
[Additional proofs](../../verification/phase3/P3RichProofs.lean) cover
width after grouping, automatic and manual ownership, invalid widths,
reads through aliases and exit cleanup. The first invalid read has an
explicit six-site trace. The current compiler warns and abstains there.
The ordinary source controls now fix the meaning of the simple f-string.
Printing 3.5 provides a new independent example that needs further rules.
The inventory separates the two partial formatting rules from the library
entry points. Coverage still excludes many value types, host evaluation
and the general lifetime of results used as call arguments.

**Interpolation checks on the Mac.** The first audit checked 369 inputs,
9,715 theorem declarations and their dependencies, and all 77 worksheet
projections. The 69 support tests and 20 native groups passed. See
`dist/validation/phase3-proof-sheet/fmt-*`. The next pass checked
borrowed and owned text across functions, including nested consumers.

**Phase 3 · string results.** The earlier model allowed a checked `fn`
to return borrowed text and lost responsibility for a string allocated
by a helper. The [ownership rules](../../verification/phase3/P3Owners.lean)
now treat input strings and literals as loans and a checked factory's
return as a fresh obligation. Ordinary returns transfer the same
storage. The [chain proof](../../verification/phase3/P3RichChains.lean)
uses the symbol selected by name resolution for each successful direct,
monomorphic application, even if its local spelling differs. For arbitrary
chains of these unary string-returning calls it puts the release after the
enclosing consumer. The Mac compiler and the independent source model
agree on the nested calls, Unicode quoting, helper ownership, failure
locations and related origins. These are definition changes only.
Branch-sensitive lifetimes, arbitrary call shapes and escape through
retaining procedures remain open.

**Mac validation of the string-call changes.** The incremental kernel
audit checked 371 inputs, 9,804 theorem declarations and dependencies,
and all 77 worksheet projections. The 45 native test groups include
checked, assertion-disabled and unchecked optimized execution of the
two interpolation fixtures and running Odin on the emitted files. The
69 support tests passed. The release inventory still matches 94 rules
and 1,123 linked tests. This was an inventory comparison, not a run of
the full release suite. See `dist/validation/phase3-proof-sheet/fmtfn-*`.

**Phase 3 · installed library calls.** The source reader now checks
whether a Thor collection points to the installed runtime before attaching
the [public names](../../verification/phase3/P3Library.lean) to a file.
Opening names in one file leaves its siblings unchanged. Scalar printing
and [allocating format calls](../../verification/phase3/P3ServiceCalls.lean)
reuse the existing evaluation, lifetime and effect rules. A width written
first runs first. The [kernel cases](../../verification/phase3/P3ServiceCases.lean)
and Mac runs agree on both orders, grouped decimals, Unicode padding,
aliased and selected calls, and the primary source range for forbidden
grouping. A stale alias in `print(y)` has a source violation trace and
the Mac vet result is undetermined with a definite lifetime warning.
For an unfreed result it reports safe with a separate cleanup warning.
The release baseline is unchanged. These rules still exclude general
variadic printing, destination buffers, custom allocators, formatting
registration and the other library families.

**Mac validation of library calls.** The incremental kernel audit
checked 378 inputs, 9,895 theorem declarations and dependencies, and all
77 worksheet projections. The argument binding proof preserves every
supplied expression and source position in order. Both source fixtures
have a result independent of the remaining source input for ordinary
build, run and vet. The 42 targeted native test groups and 70 support
tests passed. The inventory still matches 94 rules and 1,123 linked
tests. Production readiness was refused as expected. Evidence is under
`dist/validation/phase3-proof-sheet/services-*`.

**Integer slice services and Boolean reductions.**
The source model now retains all Boolean arguments until the call and
uses per-element heap events for sum, sorted copies, mapping and filtering.
The two Mac fixtures passed checked, assertion-disabled and unchecked
release execution as well as standalone Odin. Vet marked the stale
slice example undetermined with a definite lifetime warning at the
expected call. The [kernel proofs](../../verification/phase3/P3SeriesProofs.lean)
use structural insertion after the earlier reference sort failed to
reduce. They prove signed order and permutation, preservation of the
operand stack, and callback and storage order. Both ordinary examples
have a fixed answer independent of the unbound source. A modeled lifetime
violation at `sum(y)` rules out a safe verdict for the released alias.
The three library rules now have partial source coverage.

**One source definition across the worksheet.** Worksheet schema 12
indexes the assembly by the independent source input. Its classifier is
[derived](../../verification/phase3/P3RealizePlan.lean). Supplying another
set of rules is no longer an option. The scalar case agrees for all
contexts, successful import walks agree with discovery and host execution
preserves both termination and divergence even for a clock-dependent
operation. The runtime preserves finite traces in the forward direction.
The reverse and infinite cases, availability of reached files and general
agreement with earlier mandatory errors still require proofs. The
[regressions](../../verification/phase3/P3RealizeCases.lean) exercise
timing, query failure, diagnostic order, multi-file execution, choice of
effects and final state.

**Mac validation.** The incremental Lean audit checked 392 source and
fixture inputs, 10,451 theorem declarations and their dependencies,
and all 77 worksheet fields. All 45 targeted native test groups and 71
support tests passed. The register matches 94 rules and 1,123 linked
tests. The production gate correctly refused an incomplete handoff.
Evidence is in `dist/validation/phase3-proof-sheet/series-*`. No change
to the compiler, user installation or pinned baseline.

**Named zip views.** The [reader](../../verification/phase3/P3Zip.lean)
now captures each integer slice argument once. Both row selection and
column selection use the common length. The [proofs](../../verification/phase3/P3ZipProofs.lean)
cover the signed minimum of any nonempty vector of representable lengths,
permissions and byte offsets. The [access checks](../../verification/phase3/P3ZipAccess.lean)
distinguish argument effects from zip itself. The Mac matched the kernel
on overlapping writes, single and empty views and both spellings of a
read-only write. Ordinary vet reported a definite lifetime issue at
`z.col[0]` after release and an undetermined verdict. The model precludes
a safe verdict there.

**Import graph accounting.** The [queue proof](../../verification/phase3/P3PlanVolume.lean)
shows why the initial request plus the import occurrences in the parsed
pages suffice for a closed walk, including cycles and duplicate requests.
The reader distinguishes an explicit negative reply from an unanswered
query. The promotion proof now includes both ordinary and zip addresses.

**Mac validation.** The incremental Lean audit checked 399 inputs,
10,820 theorem declarations and their dependencies, and all 77 worksheet
fields. All 49 targeted native test groups and 71 support tests passed.
The inventory matches 94 rules and 1,123 linked tests. Of those rules
74 have restricted definitions, 9 need source definitions, 9 concern
compiler operations and 2 concern command policies. The production gate
correctly refused an incomplete handoff. Evidence is in
`dist/validation/phase3-proof-sheet/columns-*`. The 71 draft proof holes
are separate from the outstanding definition work.

**Collection comprehensions and sets.** The [source rules](../../verification/phase3/README.md#collection-comprehensions-and-sets)
now include integer slice, dynamic array, map and set construction.
The kernel checks evaluation order, live element reads, shadowing, filters,
spreads, duplicate map keys, empty results, cleanup and the first stale
access. It caught a missing map insertion in the draft model. The
ordinary vet checks distinguished an unsafe set alias from undetermined
map and slice cases with lifetime warnings. None may receive a safe
verdict. The updated inventory has 76 partial rules, 7 needing source
definitions, 9 implementation connections and 2 command policies.

**Ordinary vet and source paths.** The [path definitions](../../verification/phase3/P3VetPath.lean)
reconstruct an execution prefix from startup inputs and local choices
alone. Lean proves both directions for arbitrary prefixes, including
silent transitions. The [report theorem](../../verification/phase3/P3PathDelivery.lean)
requires universal safety or one feasible witness for a definite
verdict. It preserves the option to report uncertainty. The source
proof remains independent of the 32-path search. The Mac produced
the six modeled sites for the expired set under all four profile and
cache combinations. The [controls](../../verification/phase3/P3PathCases.lean)
also reject a shifted or reordered trace and any attempt to continue
through an opaque operation. Connecting all production observations
and all source operations to this theorem remains open.

**Mac validation.** The incremental Lean audit checked 412 source and
fixture inputs, 11,181 theorem declarations and their dependencies, and
all 77 worksheet fields. All 54 targeted native test groups, the new
trace test and 71 support tests passed. The floor matched 94 rules
and 1,123 linked tests. The production gate refused an incomplete
handoff as required. Evidence is in
`dist/validation/phase3-proof-sheet/gather-*`. The 71 draft holes remain
separate from missing definitions.

**Physical inputs and configuration.** The old source entry accepted
natural numbers above 255 as stdin bytes. [Flow](../../verification/phase3/P3Flow.lean)
and [replay](../../verification/phase3/P3VetPath.lean) now use the
same physical condition. The [boundary proof](../../verification/phase3/P3PathCases.lean)
shows a real failure at 255 and excludes every larger value as a
witness. The [local invariant](../../verification/phase3/P3FlowChecks.lean)
for a completed deterministic execution now needs no global verdict.

[Configuration replay](../../verification/phase3/P3VetReplay.lean) now
accounts for startup flags, test mode, reason order and visibility.
[The source check](../../verification/phase3/P3VetConfigSource.lean)
matches the literal eligibility table and insertion rules against the
reviewed Rust revision. Execution correspondence is still open.
[Ordinary vet](../../verification/phase3/P3VetConfigDelivery.lean)
requires uncertainty on an otherwise valid request outside that scope.
The Mac tests exercise 19 combinations. They include a collection
override that prevents a project verdict while preserving a separate
diagnostic at the expired read. Standalone Odin still allows the
required collection paths.

**Independent command target.** [Primary.Settled](../../verification/phase3/P3Primary.lean)
quantifies over all decided inputs unaffected by the unbound rules.
[Primary.rejoin](../../verification/phase3/P3PrimaryFields.lean) proves
that these six duties together with the remaining inputs and general
obligations are equivalent to the original claim. They are a second
decomposition, not six further obligations on the main worksheet.
The joint result now needs just the three relevant [invocations](../../verification/phase3/P3Ordinary.lean).
The [controls](../../verification/phase3/P3PrimaryCases.lean) check a
valid scope, exact immutable-write refusal, no safe verdict after a stale
read and a negative test for attempting to discharge a missing definition
by quantifying over arbitrary replacements. Print the six draft goals
with `python3 verification/phase3/check.py --ordinary-worksheet`.
The independently fixed installation is still required.

**Mac validation of the ordinary target.** Checked 419 Lean and fixture
inputs, 11,284 theorem declarations and their dependencies, the 77 main
fields and the six projections of the separate command target. The draft
originally missed an installation import. It now elaborates when supplied
that parameter. A deliberately introduced dependency on
`Standard.Correct` failed the independent audit as intended. All 169
command tests and 72 support tests passed. The inventory matched 94 rules
and 1,123 linked tests. This counts the linked tests, without claiming
a fresh run of all 1,123. The production check still refused release.
Evidence is in `dist/validation/phase3-proof-sheet/primary-*` and
`Ordinary.lean.in`. No compiler or Windows changes.

**Provisioned command target.** Schema 13 uses `Provision.System` for
both worksheets. The old generic installation allowed every ordinary
request to be out of scope. A supported site now has to resolve the
default Odin to exactly one nonempty physical image. A broken Rust
build violates the duties there. The catalog for collection paths
is independent of the project. Ordered bindings are preserved. The
[controls](../../verification/phase3/P3ProvisionCases.lean) include
ambiguous, absent, malformed and empty images, option precedence,
arguments after `--`, and wrong launches before selection. The
[coverage proof](../../verification/phase3/P3InstallDelivery.lean)
requires both a real exit on the valid program and the ordered error
on the immutable write for build, run and vet. It covers arbitrary
previous cache histories, interference and finite scheduling prefixes.
[Tool selection](../../verification/phase3/P3Invoke.lean) follows all
invocations through continuations. The erasure theorem covers all
settled requests. The proof of vet delivery relates the exact bytes
used for checking to the report from the original process. No source
coverage is inferred from the two example files.

**Mac validation of schema 13.** The incremental rebuild and dependency
audit matched 425 Lean and fixture inputs and 11,390 theorem declarations.
Both checked worksheets passed. The six-hole draft elaborated with the
provisioned system. Replacing it with the old empty-capable installation
failed. Removing the step from observed to direct host semantics also
failed. All 72 support tests and 10 targeted pilot tests passed, including
valid → invalid → valid replacements at one path across all three commands.
The 94-rule inventory matched 1,123 links. The completeness check still
refused release. Logs are under `dist/validation/phase3-proof-sheet/site-*`.
No compiler or Windows changes.

**Scoped arenas.** [Stack conservation](../../verification/phase3/P3ArenaProofs.lean)
covers arbitrary depth, multiple installations, returning through
a block, and retention of management storage by an enclosing arena.
The [operational proof](../../verification/phase3/P3ArenaHeap.lean)
establishes either a reachable cleanup fault or exact survival of
unrelated references, assuming a linked chain. The block reader
accepts a restricted spelling of context installation, makes, shallow
views and view reassignment. The closed nested example prints `10`
and restores the starting heap for all startup inputs. Lean proves a
fault at the expired view in the second example. The [command proof](../../verification/phase3/P3ArenaDelivery.lean)
connects both to the six duties on a provisioned system. On the Mac,
vet reports a definite lifetime warning at the exact bad read with
an undetermined overall verdict. Only the valid program was executed.
All 19 targeted tests passed. Omitting the management allocation from
the parent ledger in a temporary copy broke the conservation proof.
The registered family gained partial coverage. Explicit allocators,
failure, mixed deletes, general element types and escape across calls
still need definitions.

**Arena validation on the Mac.** Checked the incremental rebuild against
433 Lean and fixture inputs and audited dependencies of 11,487 theorem
declarations. All 72 support tests passed alongside the 17 scoped arena
regressions and two new pilot tests. The inventory matched 94 rules and
1,123 test links. That count records coverage links, not test executions.
The separate completion check refused to certify the unfinished definitions
as expected. Logs are under `dist/validation/phase3-proof-sheet/arena-*`.
No production compiler changes or Windows work.

**Graph discovery and copying.** The [block grammar](../../verification/phase3/P3Blocks.lean)
now admits typed recursive records, links, aliases, field paths, shallow
value assignment, checked clone calls and explicit release. The
[walk](../../verification/phase3/P3GraphWalk.lean) counts remaining
objects and edges. A complete scan saves each reachable base once.
[Relocation](../../verification/phase3/P3GraphTopology.lean) preserves
all finite paths through the saved cells and both directions of alias
identity. [Execution](../../verification/phase3/P3GraphMemory.lean)
issues actual heap operations or reaches a fault. The result covers
the contents sent to the stores. General readback, richer layouts,
interiors in source, allocator failures and rollback still need work.
[Ordinary commands](../../verification/phase3/P3GraphDelivery.lean)
must preserve the four-line output and cannot report the expired alias
as safe. The nine native and pilot tests passed. A temporary mutation
that kept the original pointers instead of relocating them still
parsed and failed the output and heap check as required.

**Graph validation on the Mac.** Rechecked 444 inputs, with 11,709
theorem declarations in the dependency audit. The 72 support tests and
the 94-rule inventory check passed. The completion gate correctly
refused release. Both native graph fixtures received an undetermined
verdict. Only valid graphs were executed. Results and the deliberate
failure are in `dist/validation/phase3-proof-sheet/graph-*`.

**Cache obligations.** [Exact replay](../../verification/phase3/P3PacketReplay.lean)
reconstructs a world from the recorded reads, including repeated and
negative queries. Under the existing positive example, requiring provenance
for arbitrary histories is equivalent to requiring exact replay of
every decoded entry. This includes an unused slot. The [query proof](../../verification/phase3/P3CacheReplies.lean)
requires termination and independent answers for every reached native
memo step, even if the continuation ignores the bytes. The
[worksheet](../../verification/phase3/worksheet.py) uses these statements
and isolated comparison to recover the three original obligations.
The equivalence establishes neither the real codec nor extraction
of all native events. Do not assume that the real decoder performs
the entire validation or that only successful writes reach the disk.

**Cache validation on the Mac.** Rechecked 448 inputs and walked 11,735
Lean declarations and their dependencies. All 72 support checks and
11 selected native command tests passed. The draft elaborated against
explicit input parameters. Replacing a query proof with output agreement
failed as intended. The 94-rule inventory still links 1,123 tests and now
uses 39 families. Release readiness still refuses incomplete bindings.
Logs are in `dist/validation/phase3-proof-sheet/cache-*`.

**Ordinary memo traces.** [Extraction](../../verification/phase3/P3CacheTrace.lean)
determines the entire ordered sequence from the terminating processor
execution. [Erasure](../../verification/phase3/P3CacheErasure.lean)
proves it survives removal of the observer on both success and rejection.
On two verified sequences, preserving the key and the first successful
query's adaptive reads forces the same response even with unrelated file
changes. [Controls](../../verification/phase3/P3CacheOrders.lean)
exclude dropping an unused lookup and inconsistent replies under every
admissible codec. A permissive test codec exposes the exact order of
competing edits, local writes and interruptions even on a hit.

**Order validation on the Mac.** Rechecked 451 inputs and walked 11,776
Lean declarations and their dependencies. Reordering the recorded replies
and freezing the concurrent edit index each broke the expected proof.
The 72 support tests passed and readiness remains closed. Logs are in
`dist/validation/phase3-proof-sheet/order-*`. The production event mapping
still has to preserve every lookup. A trace derived from the modeled
processor cannot establish that binding by itself.

**Shared tickets.** The [projection](../../verification/phase3/P3TicketProofs.lean)
and [history theorem](../../verification/phase3/P3TicketHistory.lean)
account for a payload exactly once and exclude reviving a released ticket
or upgrading after the last owner. [Six raw programs](../../verification/phase3/P3TicketCases.lean)
exercise ordinary behavior, including deferred cleanup on early return
and an expired guard that traps before any read. [Delivery](../../verification/phase3/P3TicketDelivery.lean)
connects the commands to every permitted execution under the six ordinary
duties. The native pool, general payloads, allocator failure and calls
between procedures remain open. The block grammar for ordinary integer
and slice locals still takes one lowercase letter and optional digits.

**Shared validation on this Mac.** Rechecked 463 inputs and walked
12,030 declarations and their dependencies. Substituting a shallow copy
for a retain, reversing the deferred release outcome and moving the trap
site each broke the source proof on both file spellings. All 72 support
checks and ten selected native tests passed. Repeated the command test
on the final loop fixture in all three profiles. The 94-rule register
still links 1,123 tests. The current reading covers part of 79 source
rules in the 40-family inventory. Four source rules, nine implementation
rules and two command policies are separate from that count. Readiness
still refuses the incomplete production bindings. Evidence is under
`dist/validation/phase3-proof-sheet/shared-*`.

**Parallel mapping, December 20.** The [reader](../../verification/phase3/P3ServiceCalls.lean)
now binds integer `basic.pmap` calls. The [worker machine](../../verification/phase3/P3MapMachine.lean)
preserves the call stack and interleaves workers on one heap. The
[primary theorem examples](../../verification/phase3/P3MapDelivery.lean)
allow both callback print orders on the same source and exclude a safe
report for the stale input. The actual compiler reports undetermined
for that input. The default serial replay route now declines these
schedules. The [kernel controls](../../verification/phase3/P3MapInterleave.lean)
check a partial launch, nested allocations live at the same site and
six explicit inequalities. A separate [invariant](../../verification/phase3/P3MapLocal.lean)
proves safety for every offered choice on certified local paths. It
rejects an exhausted witness, stale read and genuine fork. The four
positive [cases](../../verification/phase3/P3MapSafety.lean) include a
nonzero subview offset. Wider [signature checks](../../verification/phase3/P3MapShapes.lean)
cover fixed arity, generic binding, whole versus spread inputs,
defaults, actions, named outputs and overrides. Only the integer case
is connected to raw mapping calls so far. All 30 focused native tests
passed on the Mac. With assertions disabled the original location may
be absent from a panic. The negative worker diagnostic itself survives.
The inventory now has 80 restricted readings across 94 rules in 41
families. No proof completion credit follows from those figures.
Rebuilt the affected Lean modules, checked 479 inputs against the
working files and audited 12,289 declarations with their dependencies.
All 72 support checks passed. The floor still links 1,123 tests to
94 rules. The release check correctly refused incomplete definitions.
Evidence is under `dist/validation/phase3-proof-sheet/map-*`.

**Operating system and compiler boundary.** Both worksheets now use a
[process model](../../verification/phase3/P3ProcessHost.lean) whose
inputs do not include a predicate on whole child executions or a
relation asserting shell forwarding. The build law uses the loaded
image and step semantics. The run law follows the actual waiting state
for that child, including a live process with no shell exit. The
[vet law](../../verification/phase3/P3ProcessDelivery.lean) cuts the
same compiler prefix at the report and checks the observed analysis
against its displayed fields and independent source semantics.
[Controls](../../verification/phase3/P3ProcessCases.lean) cover a
swallowed exit 7, nontermination, changed stdin, interrupted analysis,
mixed leak categories and stale reports. The worksheet schema is 14.
The Lean audit checked 12,536 declarations and 485 inputs matched the
working files. This constrains the independent installation. It does
not yet prove that all events are observed in the Rust implementation.

**Compiler process results and retries.** Review of
[compile_odin](../../rust/src/evaluationexec.rs) found a missing path in
the model. A silent compiler fault can trigger one serial retry inside
the [backend](../../rust/src/backend.rs) retry loop. The
[command proof](../../verification/phase3/P3RetryPath.lean) now includes
both orders of the two adjustments. The [response](../../verification/phase3/P3NativeReplay.lean)
is computed from a captured status and diagnostics. Only the supported
unused-local edits can change generated files. A successful isolated
send now supplies an [attempt history](../../verification/phase3/P3ChildAccount.lean)
and a [final observation](../../verification/phase3/P3ChildRoute.lean)
for the selected compiler, caller directory and delivered files.
Neither native retries nor source edits are allowed as evidence for
standalone Odin. No compiler files changed in this step.

Schema 15 passed the Lean dependency audit of 12,750 declarations.
493 inputs matched the checked files. All 74 support tests and seven
targeted Rust tests passed. The inventory matches 94 rules with 1,123
test links. This was an inventory check, not a rerun of all linked tests.
The production gate still refuses approval. See `serial-*` in
`dist/validation/phase3-proof-sheet`.

**Worker contracts.** The source book now consults the worker reader
only on a completed remainder. The model covers a single integer slice,
direct pointwise callbacks, shared reads, exclusive and disjoint writes,
split and partition jobs, owner transfer and ordered deferred cleanup.
For any accepted command list, every prefix has compatible jobs and
normal completion requires the final owner release. Each valid split
into nonempty partitions covers each index exactly once. The scheduler
can interleave remote work, fall back to inline execution or fail while
allocating a task. The model has not proved native scheduler equivalence.
Aliases, indirect callbacks, arbitrary effects and general diagnostics
still need definitions. The coverage inventory now has 81 restricted
source rules and two with no reading.

The reader initially accepted a deferred release of a name consumed by
transfer. The ordinary compiler correctly rejected it. Store the binding
at registration and require that name to remain valid at exit. The
corrected model and Mac compiler agree on the original and the repaired
controls. Four worker programs passed direct execution and `thor run`
under three profiles, plus a plain vet pass each. Seven invalid variants
were rejected by check, build and vet. The worker checkpoint passed
74 support tests, replayed 505 inputs and checked 13,108 declarations.

**Native compiler and image origin.** Schema 16 ties the remaining
assembly to the same installation as the ordinary proof. The
[process service](../../verification/phase3/P3Station.lean) receives the
resolved Odin bytes, platform, invocation number, directory, command
and selected tree. The [compiler step](../../verification/phase3/P3StationProofs.lean)
is the sole source of launch and link events. A process left behind a
file in several negative controls. No failed, timed out or oversized
response yielded a link. The [origin theorem](../../verification/phase3/P3StationOrigin.lean)
traces the product in a terminal record to the response in that same
execution, including the prefix and suffix. Applied to the ordinary
duties, it covers both the published image and child handoff. Agreement
of distinct requests and the actual Rust machine still need proof.

The local audit matched all 509 Lean and fixture inputs to the checked
copies and examined 13,175 theorem declarations and dependencies.
All 75 workbench, hygiene and Part C tests passed. The translation
inventory matched 94 rules and 1,123 linked tests. This was an inventory
check, not a run of all 1,123 tests. The production gate correctly
refused approval. Evidence is under `dist/validation/phase3-proof-sheet`
with the `station-` prefix. No changes to the shipped compiler.

**Compiler launch history.** The [log invariant](../../verification/phase3/P3StationHistory.lean)
reconstructs the invocation count, platform, directory and current
snapshot after every prefix. [Every entry](../../verification/phase3/P3StationReplay.lean)
in a terminal record has adjacent request and response transitions,
including a failed lookup. [The comparison](../../verification/phase3/P3StationRoutes.lean)
accounts separately for every isolated request and every ordinary
request. The same ordinal, command, platform, directory and tree give
the same process response. Different requests retain the existing
semantic comparison obligation. Tests include byte replacement with
unchanged arguments, abandonment, wrong environment, extra files and
a serial retry. The check passed on 515 inputs and 13,295 declarations.
All 75 support tests passed. Evidence uses the `history-` prefix.
This accounts for represented transitions. It does not implement the
external runtime or justify the diagnostic classification.

**Exact arithmetic and value hashing.** Schema 17. The new numeric
reader derives exact integer and rational values from source bytes. A
[retirement proof](../../verification/phase3/P3NumberLifetime.lean)
excludes later reads after release of a logical generation. Controls
cover stale reads, reversed operation order, aliased copies, duplicate
release, missing cleanup and a stale deferred binding. The final binding
is released in reverse registration order. The reader delegates invalid
arithmetic. Scoped statement sequences, simultaneous assignments and
closed constructor requests are covered. General host execution,
literal settings, mixed native conversion, memory representation and
arithmetic inside arbitrary calls remain open.

[The supplemental layer](../../verification/phase3/P3Extension.lean)
protects earlier decisions. Both worksheets include the same active
readers. The first covers explicit FNV64a on literal strings and byte
slices, with the basic and direct APIs. Other algorithms, composite
inputs and the failure paths remain open. [The extension theorem](../../verification/phase3/P3ExtensionTotal.lean)
gives an exact condition for eliminating the missing source input.
The six command duties are still necessary. The audit independently
tests the six projections and their reassembly into the full statement.

The Mac kernel check covered 541 Lean and fixture inputs and 13,734
theorem declarations and dependencies. The local worktree compiler
ran eight fixtures as direct executables and via `thor run` under the
checked, assertion-disabled and unchecked speed profiles. All 48
executions matched. Plain vet reported five safe and three undetermined.
The latter were the scoped numeric conversion, seeded string example
and direct library imports. All six invalid variants failed check,
build and vet at the expected source location. Two immutable or
read-only writes still give an opaque backend address diagnostic.
No compiler changes were made. The 76 supporting tests passed.
The separate register still has 94 rules and 1,123 linked tests.
The readiness check still refuses incomplete production definitions.
Evidence is under `dist/validation/phase3-proof-sheet/numbers-*`.

**Native diagnostic packets.** Schema 18 removes the supplied row
decoder from both service records. The same packet feeds warning
interpretation, module retry and unused-local repair. Lean now reads
UTF-8, JSON escapes, number shape, nested and adjacent packets and
interleaved progress from the capture. A located error rules out a
module retry even without a usable offset. Every repair must account
for all error rows, with their actual first messages and offsets.
The retry history tests now use linker bytes instead of synthetic rows.
On this Mac 412 projections agreed with Rust over 103 byte streams,
including real Odin diagnostics, under both reporting and success
settings. The kernel and dependency audit checked 13,845 declarations
on 547 inputs. All 76 workbench, baseline and assertion checks passed.
The release check still refuses incomplete definitions. The comparison
is finite and does not prove the Rust implementation for all inputs.

**Retry source positions.** Schema 19 removes the replacement map
parameter. The rebuilt table uses copied and inserted intervals from
the successful edit script. The proof equates their concatenated bytes
with the patched output, shows why clipping distinguishes exact from
generated spans, and traces the origin of each new lookup to the same
file or a nonempty insertion. Regression cases include wrap order, EOF,
UTF-8, equal-width segments and a second repair after an offset shift.
A real two-local Thor program checked ordinary use, promotion and an
unrelated error under build, run and vet across three profiles. All 27
commands passed. The audit checked 13,923 declarations with 550 inputs,
76 support tests passed and the 94-rule inventory matched. Remaining
map work includes debugger regions and serialization. Evidence is in
`dist/validation/phase3-proof-sheet/remap-*`.

**Native declaration selection.** Schema 20. An error now selects
the exact emitted file first, then uses an observed file identity on
a spelling miss. The index is derived from a generated declaration and
its enclosing block, the source map, the original name at its byte
offset, procedure ancestry, file policy and the nearest applicable
`do` token. The supplied index is gone. The separate parser input
can only fill an unsupported raw file or language. It cannot override a
successful parse. A kernel example takes mixed stderr through selection
and duplicate-safe editing. Negative cases cover path aliases, similar
directory prefixes, mismatched identifiers, lost positions, top-level
bindings, groups, tagged files and unrelated errors. The dependency
audit walks from `Child.respond` itself to prevent tests alone keeping a
detached definition reachable. The checked modules match 554 inputs
and the audit checked 13,965 declarations. All 76 support checks passed.
The complete Mac pilot run passed its original 185 tests. The newly
added 186th test ran separately and passed all 27 command combinations.
The Rust comparison again matched all 412 cases with the actual Odin
samples. Evidence is under `dist/validation/phase3-proof-sheet` in
`decl-*`, `output-pilot.log` and `remap-commands.log`. This was an
incremental Lean rebuild with a fresh dependency audit, not a clean
rebuild of the entire import tree.
The position proof is relative to the loaded project, parser and
filesystem observations. It does not establish their origin.

**Reporting and general source reuse.** Schema 21. Native service
records now supply preliminary source-pass rows instead of choosing
the final diagnostic classification after seeing the capture. Lean
derives the split, deduplication and severity handling. Ordinary native
errors block acceptance even on exit zero. Every successful modeled
native launch sequence has a unique reconstructed transcript. The
two-launch test checks recovered warning positions, terminal information
and ordering. It rejects altered, truncated and extended launch histories.
Command policy distinguishes a reported error from a memory verdict.
A live check with `core:fmt` was safe normally but undetermined with
`-disable-assert` because that startup profile is unreviewed. The
test requires this reason. No production behavior changed.

[General.language](../../verification/phase3/P3GeneralSource.lean)
now takes one independent interpretation of the project. The
[reuse proof](../../verification/phase3/P3GeneralReuse.lean) transfers
the six command obligations under agreement on all previously settled
inputs. It preserves missing decisions, command options, ordered causes,
observable behavior and attempted accesses, without requiring the same
Lean state type. An arbitrary internal clock change transfers. Omitting
a reachable operation or changing its location fails the comparison.
The unsettled cases and the other clauses of `Correct` are still required.
Neither the full interpreter nor its agreement proof is supplied here.

Local validation checked 14,150 Lean theorem declarations with 564
source and fixture inputs. The audit checks command proofs independently
of the global theorem and checks reassembly separately. All 76 supporting
tests and four targeted pilot tests passed, including 24 new command
configurations and the 27 earlier repair cases. The 94-rule inventory
matched its 1,123 test references. These are inventory counts, not
a full suite rerun. The completion check still rejects the open inputs.
Evidence is under `dist/validation/phase3-proof-sheet/pol-*`.
No Windows access.

**Distance to the Phase 3 goal.** Representative proofs exist in all
ten categories. The 77-field worksheet includes six proved fields and
71 editable proof holes. Separately, the definition work still has
two independent inputs (remaining source meaning and the installation
including Odin) and four assembly inputs (binder, planner, native
settings and source observations, and cache codec). A proof-only handoff requires closing these
inputs and reconciling the documented counterexamples. The number
of partial readings does not estimate the remaining effort.

**Definition gate.** The coverage criterion is necessary for eliminating the remaining source
input. A successful probe alone is insufficient for production approval.

**Restart here.** Prioritize ordinary build, run and vet. To reuse the
six-field split, bind the external machine and tool semantics independently of any
observed verdict. The service is now shared. The histories are accounted for.
Continue from the [current checkpoint](#current-checkpoint).
The stack now uses `Flow.Instruction`. Keep the connection from resolved
terms to source selection explicit. Reuse the existing expression
evaluator, representation of places and memory model. Test one value rule in bindings, calls, branches and indexing
with positive, negative and composition cases. Check agreement on the
overlap and keep uncovered combinations visible. The existing readers
remain useful controls and may be extended through `Extension.next`. The
observer erasure proof does not establish the
origin or completeness of the host events. Connect `Decl.Project` to
the original typed project, emitted output order and physical identities,
fill the remaining file grammar and derive source-pass and vet rows.
Connect final source mapping, dependent error suppression and rendered
notices to the actual command, including refusal and interrupted runs. Preserve
the separation between an Odin warning, a promoted error and a vet verdict.
Avoid assuming the full theorem in primary proofs.
All 83 source entries still have restricted domains. None of those counts
establishes coverage for unrestricted combinations. Extend collection
construction to nested generators, other types and allocation failure.
The installed
import rules support scalar printing, simple formatters, integer slice
operations, Boolean reductions and simple named zip views. Generalize
these to other element types, iteration and interprocedural uses. Keep changes to ordinary project lookup separate
from the interpretation of the installed library. Extend promotion to embedded and indirect fields, imports, grouped
parameters and file policies. Extend iteration
to other range types, references, fixed arrays, arbitrary uses of the
narrowed index and labels. Continue with general rules and their
interactions. Include non-Boolean
statuses, indirect producers, owned results and arbitrary defers. Extend the row
rules to arbitrary ownership loops, aliases, partial initialization,
alternate allocators, aggregate fields and indirect calls. Include
variadics, callback arguments, computed bases and host-owned results.
Bind the reviewed native and Odin semantics and the remaining source
rules, binder, lowering planner, native settings and diagnostics, and cache codec. Extend the exact direct-write check to
indirect places and active conditional declarations. Complete the diagnostic fallback and relate packet origins to
source spelling for every import. Review each register claim against the real route. Keep the
compiler repairs separate from the pinned definition work.

### 8.13C–D · Phase 2 proof bodies · December 19, 2026

All **63 new C proofs and four new D proofs** passed the batch checks on
the Mac. The three original examples remain in [solutions](../../verification/part_c/solutions/).
No assigned proof is unsolved or requires a statement change. The Phase 1
counts below describe the original handoff.

Each batch passed `verification/part_c/sol check` before the next batch.
Counts include the three examples.

| Batch | Checked in this batch | C / 65 | D / 5 |
| --- | --- | ---: | ---: |
| C1.5a | Interleaved tags, nested comments, original offsets and selection | 7 | 1 |
| C1.5b–C1.6 | Scanner consumption, cursor, speculation, packets, listings, graph and mandatory decisions | 20 | 1 |
| C2 | Evaluation order, reverse writes, cleanup, callbacks, owner liveness and compile-time jobs | 32 | 1 |
| C3 | Byte provenance, helper uniqueness, jobs, consecutive frames, generation changes and worker joins | 41 | 1 |
| C4 | Adaptive replay by per-read equality, interleaved prefixes, changed replies, warm outcomes and refusals | 49 | 1 |
| C5 | Overlay uniqueness, captured tool and environment, complete replayed file selection | 52 | 1 |
| C6 | Termination by rank, pass composition, diagnostic provenance, valid and rejected outcomes | 61 | 1 |
| C7 | Ordered file images, effective command flags, retries and exact ticket audit | 65 | 1 |
| D1, D3, D4 | `cannotSkip`, `everyPremise`, `explicitCorrect` and `explicitRejects` | 65 | 5 |

`sol require-c` passed after C7. `sol require-proofs --fresh --json`
rebuilt all 366 imports and passed **65/65 C and 5/5 D**. The audit
matched all 70 submitted body hashes and confirmed all 1,113 reviewed
inputs and the production routes were unchanged. The draft now has
100 proved declarations, 51 reservations and four conditional declarations.
The release root currently uses 15 of the 70 bodies. The other 55 are
proved supporting facts available for the native correspondence proofs.
`sol require-complete` correctly refused release approval.

A separate Lean run compiled templates 01–12 with all 70 bodies inserted
directly, without the submission elaborator or the reserved instantiation.
Warnings were fatal. All 100 declarations used only permitted axioms or none.
All 23 submission tests passed. The translation inventory check matched
94 rules and 1,123 registered tests. The semantics check still reports
437 scoped results and 189 open obligations out of 626. Local logs are in
`dist/validation/part-c-phase2/`.

**Production remains open.** The [instantiation](../../verification/part_c/plan/13-Instantiation.lean.in)
reserves four definitions (`published`, `implementation`, `inductionPlan`,
`justifiesTicket`) and 47 proofs. These require independent interpretations
of the language and shipped compiler, their correspondence, and an audit of
the register. The four dependent declarations `nativeCases`, `nativeGround`,
`production` and `releaseRoot` remain conditional. The next review must
supply those interpretations and validate the D5 release process before
changing the release claim.

### 8.13C–D · Phase 1 proof architecture · December 19, 2026

**Phase 1 handoff ready. C and D remain open.** Work on the Mac in
this checkout. The [Sol instructions](../../verification/part_c/README.md)
and [44 C steps and five D steps](../../verification/part_c/work.json)
cover the entire outline. Start with `verification/part_c/sol next`
and `verification/part_c/sol show blockSuffix`. Write tactics only in
`verification/part_c/solutions/<name>.proof`. Keep this log current.
Use the review fingerprint below independently of the proof submissions.

```text
b6271aa282681b8a36e96ac33ef2555de62ccadaca357c7283faf65522874854
```

* The pinned draft contains 155 declarations. Three fixed theorems,
  three submitted proofs and one composition are closed. The remaining
  67 writable proofs are 63 C and four D bodies. Another 30 compositions
  are conditional. The closed submissions are `composeSemantics`,
  `traceDeterministic` and `noEmptyBehavior`. They exercise real proof
  ingestion and close `composeBehavior` automatically.
* The delivery proof covers five pass interfaces, 31 local transitions,
  adaptive cache replay, availability, mandatory refusal and diagnosis.
  It depends on four reserved definitions and 47 reserved proofs,
  including the independent register audit. These are precisely typed
  obligations. Never count any placeholder or generic argument as a
  verified implementation. 15 of the 70 editable proofs are currently
  in the transitive dependency set of the release root. The remaining
  support facts need actual uses in the native proofs.
* `published`, `implementation`, `inductionPlan` and `justifiesTicket`
  need separate interpretation work and review. Native transitions,
  language and environment semantics, and the validity of the mapping
  to Rust and Odin cannot be chosen by a tactic. Revisit these after
  the proof-writing batch, or sooner if a statement is wrong.
* The draft registers 1,190 rule, companion, production and combination
  items. The delivery inventory still has 94 rules, 437 scoped results
  and 189 open obligations. All 54 production facts, 30 B requirements
  and seven missing combinations retain their review scope. This work
  fixed missing host demand and execution routes through cache review
  and an omitted target progress requirement in the replay argument.
* Local validation built the 513 existing Lean modules and rebuilt
  366 imports for the new runner. The 23 development tests and seven
  assertion-hygiene tests passed. These include weakened statements,
  lost branches, direct and indirect admissions, unapproved axioms,
  out-of-order dependencies, and malformed proof submissions. A failed
  nested tactic now names the correct theorem. The existing inventory
  and 1,123-test release floor matched. The full release suite was not
  run. No compiler, vet, installed command or Windows machine changed.
  Logs and machine-readable results are in
  `dist/validation/part-c-outline/`.

**Sol exit checks.** `sol check` checks the draft at any point.
`sol require-c` and `sol require-proofs --fresh` require the respective
batches. `sol require-complete` must continue to fail until independent
review and D5 implementation. Leave an empty slot and a precise
counterexample here if a statement cannot be proved. Continue the
other independent tasks. Never regenerate the review in a proof pass.

### 8.13C1.5 · Shared physical input · December 19, 2026

**C1 remains open. The next step requires a different header model.**
The previous scanner checkpoint identified two files the project reader
could not represent. Both now reach discovery, parsing and binding.
While checking the new interface, I found a separate loss of information
in how the model selects files. The production frontend selects correctly
in the tested cases. No production compiler or vet code changed in this pass.

**Minimal counterexample.** Use this file on Darwin arm64, outside test
mode. Change only `#+lazy` to `#+test` for the second run.

```thor
#+build darwin
// second
#+lazy
package main
main :: proc() {}
```

The native frontend includes the first file and excludes the second.
The frontend includes both in test mode. The two files have equal length.
[The consecutive-line reader](../../proofs/ThorPackage.lean) stops at
the comment. Its entire result is identical in both cases. Lean proves
in [`Prologue.requiresEvents`](../../proofs/ThorC1ScanBoundary.lean) that
no function of this result alone can reproduce both decisions of the new
reader. The native comparisons establish the observed decisions on these
examples. The theorem does not assume that the new reader and native code
agree on every input.

**What now composes.** The [prefix proof](../../proofs/ThorFrontLex.lean)
and [file grammar](../../proofs/ThorFrontGrammar.lean) retain absolute
positions through an initial BOM, blank lines, repeated line comments,
hash-bang lines and consecutive tags. Hash-bang comments can also appear
between tokens. Their text inside string literals remains ordinary text.
The line reader handles a trailing CR separately from interior CR bytes.
`Physical.agreement` derives both existing model entry points from a
single file view, including inactive files and failures. For active files
it also relates token spelling, documentation, details and resumption of
the scanner at the body offset. The original file-only `packet` helper
still has a no-tag scope. Use `View.tree` for tagged files.

[The scanner interface](../../proofs/ThorC1ScanBoundary.lean) carries
the dialect, insertion option, source position and previous semicolon
state. For `++` followed by LF the proof connects the emitted tokens
to the decoded native branch at every offset and incoming state with
insertion enabled. The other comparisons cover selected aligned byte
windows. The general token loop, arbitrary splits and complete diagnostic
order remain open.

**Resume here.** The [revised C1.5 plan](translation-813.md#c15--change-the-scanner-interface-before-extending-the-proof)
uses the original bytes with separate selection and parser cursors.
`Prologue.read` is a working pilot for interleaved tags and comments.
`Prologue.original` proves tag text order and span bounds on successful
reads. The pilot still uses `ThorPackage.tagRule` and is separate from
the project graph. Replace the header derivation across discovery,
grammar and parser together. Retain the old reader as a regression
witness. Then require the pair above through binding and continue
with scanner execution, parser normalization, resolver and graph proofs.
Keep the B13 acceptance criteria unchanged.

**Verification.** Built 513 Lean modules with warnings treated as errors.
The kernel audit checked 4,283 named theorems and 604 structure constructors.
Every earlier dependency on the ten tracked frontend paths remains.
The request path grew from 750 to 777 theorems, including all 27 additions.
The generated Rust tables and Odin guards agree. All 405 native comparison
cases passed. The B13 inventory is unchanged, with 189 open obligations.

**Local validation.** 269 distinct targeted tests passed on this Mac.
The release inventory grew from 1,118 to 1,123 tests. Only the targeted
suites ran. In each of three native configurations (checked, assertions
disabled, unchecked release), the [scanner tests](../../tests/test_translation_c1_scanner.py)
added 84 token comparisons, 13 physical headers and 17 selection cases
in both test and ordinary mode. These include duplicate tags and a
platform exclusion that remains in force in test mode. The
[project tests](../../tests/test_translation_c1.py) check binding
positions and embedded hash-bangs. A string-literal case initially
required a typed graph that the existing graph reader cannot represent.
It now compares the full frontend report directly and checks the graph
whenever available. The complete C1 suite passed on rerun.

The before and after binding replays, test logs, list of reviewed
signature changes and compressed kernel evidence are in
`dist/validation/native-frontend-physical/`. See `summary.json` for
the test identities and the earlier run superseded by `c1all.log`.

### 8.13C1.5 · Scanner interface review · December 19, 2026

**Historical checkpoint before the shared-input change.** The planned proof that the
byte-only model scanner always produces the native token stream is false.
The [new request theorem](../../proofs/ThorC1ScanBoundary.lean) retains
the earlier results and proves that a file dialect is necessary. With
semicolon insertion enabled, `++` followed by LF produces a second token
in Odin and only one in Thor. The proof covers every prior semicolon
state and base offset at this branch. Native probes confirm both results.
A split array concatenation builds and prints `42` in Thor.

**Project counterexamples.** Use a single `demo/file.thor` containing
`package main` and `main :: proc() {}` on separate LF-terminated lines.
Run with no definitions, no overlays and target `darwin/arm64`. Prepend
each of the byte sequences below. The last two columns refer to model
functions, including the new prefix reader, before any backend work.

| Leading bytes | Ordinary build and run | Old discovery, file parse and binding read | New file packet |
| --- | --- | --- | --- |
| Empty | Pass | All succeed | Present |
| `EF BB BF` | Pass | All absent | Present |
| `#! /usr/bin/env thor` and LF | Pass | All absent | Present |
| `/* /*/ */ */` | Pass | All succeed | Present |

The local proof replay uses `ThorC1Driver.delivered` to show that the
two missing binding reads preclude delivery for every history, graph
budget and limit for these requests. The native builds succeeded twice
each. These are coverage gaps in the formal model. At this point the file reader
had not yet replaced both independent entry points in the project model.
The [revised roadmap](translation-813.md#c15--change-the-scanner-interface-before-extending-the-proof)
now records which of these gaps have been addressed.

**What is now proved.** [Initialization](../../proofs/ThorC1Leading.lean)
derives the first read and the possible second read from raw bytes,
skips exactly one initial BOM and accounts for one leading line, shebang
or block comment. [Block scanning](../../proofs/ThorC1Comments.lean)
resumes the grammar at the same byte with the same pending tokens for
arbitrary nesting depths and suffixes. The projection stops on NUL.
[Positions](../../proofs/ThorC1Position.lean) agree with the physical
line count and one-based byte column at any offset through a decoded
prefix. This includes earlier-line errors, EOF and the empty file.
These results use the modeled SDK and restricted source readers. The
continuation still uses the old grammar. Full scanner control, diagnostic
delivery, parser recovery, packet decoding, registration, resolver
fallbacks and reachable graph construction remain open.

**Production fixes.** A nested opener could share its star with a closer.
The scanner now consumes both bytes of each delimiter. Earlier-line
diagnostics now point to their opening delimiter. Multiline string end
positions account for physical line breaks. Header selection, speculative
lookahead and interpolation replay leave lexical reporting to the committed
scan. Separate syntax errors and distinct invalid byte locations survive.

**Proof audit.** Compiled 513 Lean modules with warnings treated as errors
and reused the fresh artifacts. The kernel audit checked 4,256 named
theorems and 599 structure constructors. All 25 new theorems are among
the 750 on the request path. The entry uses only `propext`,
`Classical.choice` and `Quot.sound`. All 509 earlier module signatures,
existing proof paths, B13 review and 189 open obligations were preserved.
The 405 native comparisons passed. No C1 obligation was marked complete.

**Local validation.** 188 distinct targeted Python tests and 28 Rust
frontend and indexing tests passed. The six Odin tokenizer tests and the
[new regressions](../../tests/test_translation_c1_scanner.py) exercised
checked, assertions-disabled and unchecked release builds. For each native
configuration the probe checked 3,288 comment spellings. The
[mutation tests](../../tests/translation_c1_scanner.lean) exercise the
old overlapping delimiter and stale position calculation along with
changed scanner instructions. The release inventory grew from 1,109 to
1,118 tests. Only the targeted suites ran.

Updated the five matching frontend files used by `~/Thor/thor` after
comparing them to their pre-change copies. Kept PATH and unrelated edits
intact. From a temporary project the ordinary shell command printed `42`
in all three build configurations, accepted the valid headers, and
reported each tested lexical fault once on repeated checks.
Local results, the separate `BoundaryWitness.lean` counterexample replay,
coverage and compressed audit dependencies are under
`dist/validation/native-frontend-scanner/`. That historical replay uses the old
reader. The new regression tests check successful binding for both files.

### 8.13C1.5 · Native frontend correspondence · December 19, 2026

**C1.5 remains open.** The [combined proof](../../proofs/ThorC15Driver.lean)
adds two results to the earlier C1 request. The scanner and operator
laws apply to all inputs of the selected routines. For any successful
modeled frontend, the lexical search using the decoded scope and visibility
decisions agrees with the model at every valid node for every name. This
includes lookup misses and files where typed graph construction later
fails. No comparison report is an input to the new request theorem.

**From source.** The new Lean modules read Odin and Rust source directly
with restricted readers. The kernel checks the decoded decisions.
[Semicolons](../../proofs/ThorC15Scan.lean) retain the previous state
through comments. [Precedence](../../proofs/ThorC15Parse.lean) includes
the dialect, expression level, membership, ranges, comprehension filters
and line changes. [Escapes](../../proofs/ThorC15Digits.lean) cover
truncation, the first invalid digit, the accepted width, the 32-bit
accumulator bound and the scalar count in an already delimited literal.
The illegal-digit value in the byte model is the offending lead byte.
The diagnostic comparison checks position and format text, leaving
rendering of the Unicode argument outside the proof.

**Cursor and diagnostics.** [The byte proof](../../proofs/ThorC15Cursor.lean)
derives positive widths, exact consumption, scalar bounds and equivalence
of on-demand reads to decoding once, for arbitrary bytes and finite
sequences of advances and peeks. The SDK UTF-8 contract is modeled.
Peeks produce no errors, and decoding errors have strictly increasing
byte offsets. A separate rule accounts for the generic invalid-token
diagnostic once an initial BOM has been skipped.

Two issues in the [production tokenizer](../../frontend/tokenizer/tokenizer.odin)
were fixed. Peeking through a string prefix could report decoding failures
at the prefix and again at the offending byte. The invalid-token fallback
could also duplicate an error or point to the following character.
Advancement now reports decoding failures. The fallback uses the start
offset and distinguishes malformed encoding from an encoded U+FFFD.
Parser recovery can still issue a separate syntax diagnostic.

**Binding checks.** Rust uses an optional parent and the model uses
node zero as a default. [The vector proof](../../proofs/ThorC15Index.lean)
derives the file root and smaller parent indices from packet validation.
[The lookup proof](../../proofs/ThorC15Lookup.lean) checks the Rust call
site as well as the [visibility expression](../../proofs/ThorC15Bind.lean).
It derives when the scope owner and binder declaration coincide, including
range headers, type-switch arms and promoted fields. Searching for the
first active match and removing inactive candidates before searching
produce the same result for a supplied activity predicate. The proof
checks both the original C1 dependencies and the extended entry.

**Boundary.** The readers interpret particular code patterns. They do
not implement general Odin or Rust semantics. The scanner laws still lack
a proof that the production driver invokes each operation with the correct
state. The lookup proof starts with normalized nodes, model registrations
and activity. It does not establish those facts about the native loader.
The valid callback with a panic and the formatted string from C1 still
reach the end of name checking without a modeled typed graph. The runtime
index case reaches a graph and stops later.

**Proof audit.** Compiled 509 Lean modules with warnings treated as
errors. The proof audit reused the resulting artifacts and checked 4,231
named theorems and 598 structure constructors. All 71 new named theorems
are on the new request proof path, which reaches 725 in total. Its only
axioms are `propext`, `Classical.choice` and `Quot.sound`. The 498 prior
module signatures, earlier C1 and B13 proof paths and B13 register are
unchanged. Of the 189 open obligations, 118 list C1 among their next
steps. Only `names-scope/extent` lists C1 alone.

**Local validation.** Across this checkpoint 178 distinct targeted Python
tests and 27 Rust tests passed. The separate proof audit agreed with
all 405 native comparisons. The six tokenizer tests and
[native comparisons](../../tests/test_translation_c15.py) ran in checked,
assertions-disabled and unchecked release configurations. Each compared
7,680 operator and semicolon cases, 201 escape inputs, all 256 UTF-8
lead bytes, truncation, malformed sequences and diagnostic locations.
[Source mutations](../../tests/translation_c15.lean) check that changed
branches, positions, argument order and lookup priority are detected.
The release inventory grew from 1,100 to 1,109 tests. This run verified
the inventory and ran targeted suites only. Local results, audit logs,
coverage and compressed proof dependencies are under
`dist/validation/native-frontend-decisions/`.

Updated the matching tokenizer source used by the ordinary
`~/Thor/thor` command while preserving the user's edits
and PATH. In a scratch project, `check` and `build` pointed to the
offending character on 11 malformed inputs, including on repeated checks.
A valid Unicode f-string built and printed `π 42` in all three modes.

**Resume at C1.5.** Follow the [implementation acceptance checks](translation-813.md#c15--implementation-boundary).
Start with scanner initialization and derive the cursor operations and
line positions through the actual scan loop. Then connect recursive
parsing and packet conversion, selection and binding, and typed graph
construction and required diagnostics, in that order.
Keep the 189 original obligations open until proved at their
original scope.

### 8.13C1 · Production frontend · December 19, 2026

**Status.** C1 remains open at the implementation boundary. The
[revised roadmap](translation-813.md#composition-requirements-throughout-c)
assigns all seven missing combinations to C, requires another B13 review
after C1, C3, C5 and C7, and preserves the D4 universal statement.
[C1.1–4](translation-813.md#c1--what-the-proof-checks) now have a connected
model and native evidence for the cases exercised here. C1.5 still needs
an implementation proof covering arbitrary requests and required errors.

**What changed.** [Selection](../../proofs/ThorC1Input.lean) proves both
directions of selected listing membership, overlay precedence, target and
test selection. Repeated Boolean definitions retain their original order
and multiplicity, with the last value taking priority.
[Syntax](../../proofs/ThorC1Files.lean) connects token text and offsets
to parser nodes, lexical scope, name slots, active and inactive occurrences
and the normalized packet. [Bindings](../../proofs/ThorC1Bindings.lean)
recovers source and lookup evidence including misses before attempting
typed graph construction. A graph failure no longer prevents checking
an earlier diagnostic. Successful graph reads agree across budgets.

[The combined theorem](../../proofs/ThorC1Driver.lean) follows the same
request through discovery, the reached call graph, lifted entries and
delivered file keys. A required rejection comes from the first problem
in the modeled checks on enabled nodes and survives changes of graph
budget and history. For a modeled delivery, two reports match exactly
when both correspond to that delivery. Arbitrary input to this theorem
can also yield missing inputs or an unsupported result. Supplying a
directory world, source roots and model settings does not prove how the
real launcher obtained them.

**Native checks.** The [regressions](../../tests/test_translation_c1.py)
observe the Odin scanner and parser and Rust project and resolver. For
`main::proc(){x:>2}`, Lean checks the captured report against the same
source and verifies that the captured output contains exactly the
predicted `in/a.odin` bytes with `x:=2`. The harness now checks f-string
metadata before restoring the original parser call. Altered format
positions, missing or duplicate overlays, changed tokens, roles, paths
and binding answers are rejected. Four native immutable writes agree
with the model on both the write and declaration positions. Malformed
files exercise cold and warm diagnostics without counting missing
results as agreement.

**Open examples.** Native `check` accepts the callback caller with
`panic("wrong")`, the formatted string `f"{42:04d}"` and a runtime
array index on both runs. For the first two, the model checks source
and names but cannot build the typed graph. For the third it builds the
graph but stops before delivery. These are separate proof gaps. No
production compiler or vet code changed in this checkpoint.

**Validation.** Compiled 498 Lean modules with warnings treated as errors
and reused the fresh artifacts for the audit and tests. The audit checked
4,160 named theorems and 597 structure constructors. All 31 new named
theorems are on the request proof path, which reaches 645 named theorems
in total. The entry theorem depends only on `propext`, `Classical.choice`
and `Quot.sound`. The previous 494 module signatures, B13 proof paths
and register are unchanged. All 189 obligations remain open at original
scope. Of those, 118 list C1 among the next steps and only
`names-scope/extent` lists C1 alone.

All 154 distinct targeted tests and 405 native comparisons passed locally,
including assertion hygiene and scanner comparisons in checked, assertion-
disabled and unchecked release modes. The release inventory adds 20 tests
for 1,100 total. This run checked the inventory and ran the targeted suites.
Logs, compressed premises, coverage and a summary are under
`dist/validation/production-frontend` on this Mac.

**Resume at C1.5.** Establish a connection between the code actually
executed by the native scanner and parser and the modeled packet,
including failure paths. Then extend it through the Rust reader, project
selection, resolver and typed graph. Comparing transcripts alone cannot
supply this connection. Keep C2 lowering and C5 physical reads separate.

### 8.13B13 · Post-composition audit · December 19, 2026

The [post-composition review](translation-post.md) covers all 94 rules and
30 B0 requirements. Read the [handoff](translation-813.md#b13--post-composition-audit)
before starting production correspondence. B12 gives a preservation theorem
for delivered projects in its domain, plus two separate decisions. It does
not prove that all valid Thor inputs reach delivery.

**Corrections.** The original [composition](../../proofs/ThorParsedTotal.lean)
left some results as independent lemmas. A delivered project now supplies
the recovered base graph and selection facts, active permission and
contract checks, and ordered host demand and matching receipts for the
same prepared session. For a decoded map packet the helper proof also
guarantees collection order for every legal completed schedule. This
does not establish that workers start, finish or release shared state.

**Accounting.** Of the 30 primary B inputs, 19 have related project
results, six have helper results, one has scalar results, three have
separate lemmas and one lacks a shared-worker result. Among the 189
open obligations, 48 have a related project result, ten a helper result,
four a separate lemma, 111 no matching B13 claim and 16 no B input.
These are manually reviewed connections to narrower results. All 189
remain open at their original scope. The review lists seven missing
combinations, including helper calls in a delivered project and the same
live store across relocation, calls and cleanup.

**Proof paths.** The [audit](../../tools/translation_post.py) follows
theorem references in each elaborated proof separately. It retains the
broader definition and type audit. Lean's kernel names correctly link
two private lemmas to their public inventory spellings. The three
decisions reference 421, 67 and 41 named theorems respectively, with
overlap. Of 278 public parsed and occurrence lemmas, 147 are outside
the root proof path. Of 437 existing scoped claims, three have every
cited theorem referenced by a single decision, 43 have partial overlap
and 391 have none. This measures reuse of those exact citations. It
neither invalidates independent proofs nor establishes the full scope of
a rule. Together the scoped and open inventories cover 626 distinct
obligations.

**Validation.** All 494 Lean modules built with warnings treated as
errors. Reused those fresh local artifacts in the proof audit and
parsed-path suites. The audit checked 4,129 named theorems and 597
structure constructors. The three additions preserve every B12 theorem
and constructor signature. The composition theorem and its five new
[consumer proofs](../../tests/translation_post.lean) use only `propext`,
`Classical.choice` and `Quot.sound`. All 405 native comparisons and
116 distinct targeted tests passed, including 11 new [audit tests](../../tests/test_translation_post.py),
15 Lean example checks within the composition test, and assertion hygiene.
The release inventory retains all prior checks and now lists 1,080 tests.
Evidence is under `dist/validation/parsed-post` on this Mac. Compiler and
vet behavior are unchanged.

**Handoff at B13.** Start [C1](translation-813.md#c--production-correspondence-and-availability)
with a production parser and resolver correspondence proof for a small
delivered project. Carry the same selected graph through lowering. In
parallel with extending that domain, connect a recovered helper to a
real project call, including the lifetime of its returned storage. Keep
the seven missing combinations open until each has a shared execution
proof. No change to the language rules is needed for this handoff.

### 8.13B · December 19, 2026

The [B0–D5 roadmap](translation-813.md) is now the working plan.
B0 assigns all 30 B requirements once. Of the 189 open rule obligations,
173 need at least one B input and 16 route entirely outside B. Run
`python3 tools/translation_steps.py B1 --json` for the actual dependency
list. These counts confer no proof credit.

**B1 · Parsed occurrences.** [Roles](../../proofs/ThorOccurrenceRoles.lean)
preserves file and preorder identity before and after overlays. The first
matching current kind determines the overlay target, including repeated
spans. [Scope](../../proofs/ThorOccurrenceScope.lean) derives direct
children and declaration ownership, including grouped declarations,
unnamed fields and enum members. [Choice](../../proofs/ThorOccurrenceChoice.lean)
retains each outer-to-inner decision with its site. An unknown condition
or host-dependent selection remains pending. A malformed edge and an
inactive branch are distinct. [Project](../../proofs/ThorOccurrenceProject.lean)
derives the ordered tables, dialect and receipts from the reader, preserving
disabled and unreadable file slots. [Receipt](../../proofs/ThorOccurrenceReceipt.lean)
connects them to the resolver's input, active projections and the prior
procedure annotations. The statement reader now accepts the actual
selector-call wrapper even when its result is discarded. A grouped comment
is classified as trivia only after checking the byte range. An opaque
`Other` is still unresolved.

This starts at the ordered catalog and parsed packet. It does not prove
that every valid source is read, that every role has an implementation,
or that a specialization or body supplied to the older composite API is
correct. Preserve these interfaces for B2 through B12 and the production
reader boundary for C1. The type-switch assignment-shaped binder is classified as a switch
and checked against its parent. Eight production packet comparisons and
their mutations passed, as did 41 ledger, floor and dependency tests,
seven assertion-hygiene tests and the 437-module kernel and compiler
audit (3,895 named theorems, 587 structures, 405 compiler comparisons).
All 64 broader parser tests passed. Evidence is in the local
`dist/validation/parsed-occurrences` directory.

**B2 · Parsed procedures and operands.** [Tree](../../proofs/ThorParsedTree.lean)
constructs the unique tree with every direct child in packet order using
only packet length as its recursion bound. [Bodies](../../proofs/ThorParsedBodies.lean)
keeps every procedure site including comprehension workers, disabled bodies
and failed splits. It checks signature, body and constraint roles separately.
[Plan](../../proofs/ThorParsedPlan.lean) partitions the complete reader
alphabet. [Program](../../proofs/ThorParsedProgram.lean) recovers all operands
from the scheduled form, including types, skipped branches and selector
metadata. [Eval](../../proofs/ThorParsedEval.lean) proves the expression
projection implements ordered source evaluation over arbitrary effects.
[Order](../../proofs/ThorParsedOrder.lean) checks individual schedules.
[Local](../../proofs/ThorParsedLocal.lean) splits names, blanks, attributes,
annotations and RHS by position. A transfer or divergence during initialization
now retains the old scope. A successful initialization installs all names at once.

The expression result quantifies over primitive operations. A postponed
operation retains its identity and entire tree for later consumers.
It still needs its implementation, in particular the type-directed,
staged, control, call and library cases in B3–B9. Neither a rejected
split nor a pending branch is a successful execution. The focused source
traces and mutation cases passed. The 444-module audit
checked 3,932 named theorems and 589 structure constructors. All 405
compiler comparisons and 41 release and dependency tests passed. Local
evidence is in `dist/validation/parsed-bodies`.

**B3 · Names and typed graph.** [The project index](../../proofs/ThorParsedIndex.lean)
is reconstructed from B1 file slots. Lexical order, promoted candidates,
qualified imports, declaration and slot identities are checked against
the selected packet. [Dispatch](../../proofs/ThorParsedFit.lean) identifies
the group, winning implementation, argument permutation and specialization
separately. Defaults and named results are checked in the defining environment.
[The graph](../../proofs/ThorParsedGraph.lean) pairs each reached specialization
with an enabled B2 body. Every reported direct and indirect callee is checked
against its own parsed site. The configuration call and both branch calls
have distinct rows. Only the selected branch has a live target.

The result covers successful typed graph construction. It does not prove
that all valid inputs reach this graph. A failed lookup, tie, unsupported
signature or exhausted traversal cannot authorize emission. The production
reader still needs the C availability argument. All 26 unified comparisons,
the parsed tests and assertion hygiene passed. The cumulative 453-module
audit checked 3,973 named theorems, 589 structure constructors and 405
native comparisons. All 41 release and dependency checks passed.
Evidence is in `dist/validation/parsed-bindings`.

**B4 · Mandatory review.** [Project views](../../proofs/ThorParsedChecks.lean)
derive local, external and builtin slots from the project resolver.
[The lookup surface](../../proofs/ThorParsedSurface.lean) also recovers
contract-bearing declarations and runtime globals when the typed reader
cannot construct executable roots. This fixed a model gap found by the
two-file tests. The ordinary graph keeps its original catalog whenever
available. Cross-file [calls](../../proofs/ThorParsedTransfer.lean) now
check the actual arguments and continuation in the caller, with the
implementation and status-dependent obligations from the defining file.
[Path expansion](../../proofs/ThorParsedExits.lean) has an independent
inductive specification. It proves both directions for the effect language
and uniqueness of the list including ordering and multiplicity.
[Mandatory approval](../../proofs/ThorParsedMandatory.lean) requires a
successful active-row review and graph. A later definite error still wins
if another row is unsupported. A signature alone cannot certify an indirect
target. Read-only flat slice routes keep the original writable alias distinct.

The exit theorem starts at a successfully projected body. The current
projection covers the scalar chain, named flat slice operations, branching,
scopes, defer and return, and the supported conditional release contracts.
Loops outside the effect projection, other contract shapes and callbacks
whose targets remain formal at entry have no approval from that result.
These limitations must remain visible at integration. No search limit
changed. All 34 focused tests and 41 release and dependency checks passed.
The 460-module audit checked 4,004 named theorems, 589 structure constructors
and 405 native comparisons. Evidence is in `dist/validation/parsed-checks`.

**B5 · Staging and materialization.** [Demand](../../proofs/ThorParsedDemand.lean)
uses source order, including equal expressions at different sites, nested
requests, lazy and unknown branches, quotation and runtime barriers. The
[helper](../../proofs/ThorParsedConstant.lean) has a direct evaluator and
an independently executed stack translation. [Keys](../../proofs/ThorParsedJobs.lean)
include the file, row and instance, sources, imports, active choices, external
input manifest including absence, environment and representation settings.
[Replay](../../proofs/ThorParsedHost.lean) starts with an empty committed
store. It handles misses, malformed deliveries, hits, eviction and resource
events. [Materialization](../../proofs/ThorParsedMaterial.lean) now derives
graph approval, demanded occurrence, computed value and disjoint repeated
constructor ranges together. Fixed missing typed staging wrappers, a gap
in pure by-value arithmetic return review, and a comparison that applied the
parser overlay twice. Mutations check both the annotation and operand.

The runnable helper subset covers closed scalar expressions, supported
single-result functions, literals and flat integer slice constructors.
Unsupported evaluation remains pending or fails preparation. The manifest
takes the external file observations as inputs. Production resource reads,
physical cache encoding and proving every valid helper terminates under
the stated conditions still require C. The 28 native comparison tests and
the host fixture passed. All 41 dependency and release checks passed.
The 467-module audit checked 4,032 named theorems, 591 structures and
405 native comparisons. Evidence is in `dist/validation/parsed-host`.

**B6 · Storage.** [Frames](../../proofs/ThorParsedFrame.lean) use the
specialized argument list, named return variables and full result packet.
The proof preserves field order and byte and cell bounds. Fixed storage for
a generic parameter inferred from an untyped integer. [Allocation](../../proofs/ThorParsedAllocation.lean)
assigns consecutive fresh slots, including empty and repeated activations.
[Views and writes](../../proofs/ThorParsedHeap.lean) preserve the same
owner on ordinary writes and invalidate the old epoch on move, resizing
or destruction. [Storage](../../proofs/ThorParsedStorage.lean) connects
constructor blocks to those slots, and successful promotion to the original
tree and its named cleanup obligations.

Erasing ownership checks is proved for authorized steps. The raw target
alone does not enforce those checks. Structured runtime control, calls and
library operations must still select the applicable actions. The current
layout model supports the recognized 64-bit ABIs and structural types.
The tests exercised both machines against all 225 ordered pairs of intervals
on a four-cell block plus frames, stale generations, failures, ownership
and constructors. The 41 release checks and 471-module audit passed with
4,054 named theorems, 591 structures and 405 native comparisons. See
`dist/validation/parsed-storage`.

**B7 · Executable bodies.** [Operands](../../proofs/ThorParsedOperand.lean)
use the resolved declaration offset. [Writes](../../proofs/ThorParsedWrite.lean)
construct the complete destination list before committing overlapping writes.
[Regions](../../proofs/ThorParsedRegion.lean) assemble frames and scopes, and
prove equality under pending unwind stacks and at every loop depth. This
includes the admitted branches, jumps, returns and deferred snapshots.
Fixed two exclusions in the model, indexed assignment targets and array
layouts in programs without record declarations. Unsupported expression
shapes and unresolved labels still give no executable region. The call
environment is closed in B8. The parsed control regression has 32 checks
and a 16-case return/defer matrix. All 29 unified frontend tests, 41
release checks and 405 native comparisons passed across 475 proof modules.
Evidence is under `dist/validation/parsed-regions`.

**B8 · Linked invocations.** [Link](../../proofs/ThorParsedLink.lean)
reconstructs ordered reachable entries, lifted default bodies and literal
host results by file, occurrence and enclosing specialization. Direct
calls use the actual selected specialization. A reassigned callback is
read before the arguments and a nil handle traps on either machine.
[Closed](../../proofs/ThorParsedClosed.lean) follows possible formal
origins through every discovered caller. Formal parameter position is
essential when named arguments are permuted. The older open-entry check
still rejects an unproven formal. Fixed missing frame layout for parsed
callback shapes. [Invocation](../../proofs/ThorParsedInvocation.lean)
proves equal histories for arbitrary loop and call depths, including
divergence, without receiving any program, callback or result witness.
The interface accepts a parameterless root. It excludes spread calls,
cycles of unresolved formal origins, unparsed caller metadata and nonliteral
host material at use sites. Isolated default callbacks use a separate frame.
The 36 invocation checks, eight forwarding permutations, prior region
and storage suites, 41 release checks, 481-module proof audit and all 405
native comparisons passed. Evidence is in `dist/validation/parsed-calls`.

**B9 · Generated operations.** [Compute](../../proofs/ThorParsedCompute.lean)
and [Helpers](../../proofs/ThorParsedHelpers.lean) derive helper jobs from
a parsed file and row. Numeric and text jobs, a filtered integer range
and independent scalar map rows instantiate
[Library](../../proofs/ThorParsedLibrary.lean). The first-order inputs
describe allocation replies and thread resources. The local schedule is
executable. The result order theorem also covers every legal completed
schedule. Outputs require exact allocation lengths, bounded storage and
fresh backing. Format saves and drops remain observable on failures.
The library scope covers the specified exact operations, decimal holes,
closed scalar operands, one integer range binder and a direct thor:basic
map with a local single-expression integer callback. Unsupported formats,
captures, opaque libraries and side-effecting rows have no projection.
This is expression-level coverage. It does not add external packages to
the closed function graph. All 35 helper checks, 41 release checks, 484
proof modules and 405 native comparisons passed. See
`dist/validation/parsed-helpers`.

**B10 · Required target regions.** [Spans](../../proofs/ThorParsedSpans.lean)
proves consecutive positions and bounded origins from the ordered parser
edits. Copied bytes retain singleton source intervals. Every replacement
byte points to the full nonempty replaced interval.
[Publication](../../proofs/ThorParsedPublication.lean) constructs an exact
manifest from the linked keys and the entire catalog, including dormant
files. Duplicate output paths fail. The physical image clears overlays.
This is a candidate emitted image. A successful splice by itself says
nothing about target syntax or execution. B11 must independently decode it.
The manifest regressions include an unchanged byte at a wrong site,
overlapping edits, missing keys and extra declarations. The 41 release
checks and 486-module audit passed with 4,092 named theorems, 595 structures
and 405 native comparisons. See `dist/validation/parsed-publication`.

**B11 · Independent readback.** [Blueprint](../../proofs/ThorParsedBlueprint.lean)
and [Recipe](../../proofs/ThorParsedRecipe.lean) construct first-order
inputs for each activation after mandatory review and binding selection.
Erasure retains the wire, links, scopes, literal bytes, layouts,
specializations, arguments and result cells. Assembly from this finite
description equals linking. [Readback](../../proofs/ThorParsedReadback.lean)
takes the disk alone with options and entry name. It rediscovers the full
ordered file set, requires the shared Odin fragment, reconstructs its own
bindings and executes target code. The model checks structural alignment
before delivery. It never compares runs to authorize translation. Only
direct integer indices enter this path. Relative indexing, power and
remaining Thor syntax require further lowering. The shared parser and
binding model are explicit dependencies.
[Payload](../../proofs/ThorParsedPayload.lean) separately decodes the five
B9 operation families from canonical Odin string-array operands. This is
a model encoding. Proving the real helper ABI and package implementations
remains C3. The operation endpoint does not make a package containing
arbitrary helper calls eligible.

Six exact emitted files ran in Odin in all three modes. The altered
grouping, defer order, types, shadowing, same-valued references, callback
order, file closure, operation and malformed-payload tests passed.
The 22 parsed-path and hygiene tests, 41 release checks, 490-module audit
(4,108 named theorems and 596 structures) and 405 native comparisons passed.
See `dist/validation/parsed-readback`.

**B12 · Composition and audit.** [The root theorem](../../proofs/ThorParsedTotal.lean)
has one data argument and no hypotheses. For a project, the
[driver](../../proofs/ThorParsedDelivery.lean) computes rejection,
unsupported stage or delivery. Cache history cannot change that outcome.
[Behavior](../../proofs/ThorParsedBehavior.lean) establishes a nonempty
observation for every initial world on a delivered project, equality of
the interface and complete histories, divergence and stabilization of
settled prefixes. The separate closed helper route recovers operands,
results and valid backing. [The scalar route](../../proofs/ThorParsedFast.lean)
derives effective object mode from the flags, even if the auxiliary bit
disagrees. It proves exact fallback on misses as well as refinement on hits.

An end-to-end case exposed a permission gap in the model. It handled
a fixed-array update in the body but applied slice permissions to every
indexed store in mandatory review. Fixed scalar array copies now use the
destination binder's permissions. Regressions include an immutable source,
mutable and immutable copies, a slice alias, simultaneous writes and
compound assignment. This changed the formal checker only.

The 494-module audit checked 4,126 named theorems and 597 structures,
including the composition root's transitive dependencies. The root uses
`propext`, `Classical.choice` and `Quot.sound`. No previous B11 theorem or
constructor signature changed. All 405 native comparisons, 41 release and
dependency tests, and 53 parsed-path, unified and assertion checks passed.
The 18 executions of six emitted files are subcases of the latter suite.
The release floor still covers 94 rules and 1,069 tests. See
`dist/validation/parsed-total`.


The [kernel example](../../tests/translation_parsed_witness.lean)
also proves delivery for the actual bytes of a small file. From
`in/a.thor` containing `package main` and `main::proc(){x:>2}` it derives
exactly `in/a.odin` containing `package main` and `main::proc(){x:=2}`.
The proof includes the behavior conclusion and uses kernel reduction
without a native execution axiom. The composition regression passed again
with this witness and the same three standard axioms.

**Checkpoint before B13.** B0–B12 are complete for the
[three modeled paths](translation-813.md#reading-the-b12-result).
An unsupported result does not establish behavior preservation. The
package theorem does not include arbitrary combinations of the scalar
and helper paths. All 189 open production obligations remain tracked.
See the B13 checkpoint above for the review and production handoff.

### 8.13b · Composition · December 18, 2026

The twelve [ThorComposite modules](translation-resolved.md) connect file
selection, staged work, storage, nested execution and checked Odin
fragments. The main results
are [correct](../../proofs/ThorCompositeBehavior.lean),
[whole](../../proofs/ThorCompositeEvidence.lean) and
[delivered](../../proofs/ThorCompositePublication.lean). They start from
a **resolved program**. The full source and delivery criterion remains open.

* [Strict delivery](../../proofs/ThorCompositeDelivery.lean) checks an
  ordered sequence of required return fragments against file positions,
  source origins, parsed expressions and cleanup order. Its target engine
  reads only the actual marked bytes. It cannot fill a missing position
  with an equivalent expression from another file.
* Corrected premature cleanup of a suspended operation in the helper
  model. Checked required arguments, fallback conversion, captures and
  result headers at the public entry. Rejected stale staging inputs.
* Reviewed the generated multiplication helper's qualified
  `__builtin.rawptr` probe. Updated its exact identity in the translation
  verifier. All four `pure_callbacks` modes and six altered helper checks
  passed. The ordinary Mac command now verifies this project.
* The release inventory includes 79 new theorems and 15 new structure
  reviews. The 15 new roots use only standard Lean axioms. All earlier
  theorem and structure signatures match. The clean build of 432 Lean
  modules produced the same premise report as the development build.
  This covers 3,850 named theorems and 585 structure constructors.
* All 405 compiler comparisons agreed with Lean. The generated Rust
  tables and Odin guards match. The release floor covers 94 rules and
  1,045 required tests. This run exercised 255 distinct tests, including
  both reruns after the helper fix. The new suite checks 88 fixed and
  138 generated Lean examples, removes 73 required proof dependencies
  one at a time and exercises two versions of a multi-file program in
  three native profiles with cached and uncached output.
* On this Mac, `~/Thor/thor` verified all 47 groups in
  `examples/pure_callbacks`. All three build profiles printed 49, 64
  and 24. The release compiler binary already matched. Updated the
  two installed verification scripts and left PATH unchanged. Logs,
  previous script copies and the premise report are in
  `dist/validation/resolved-composition/`. No remote tests ran.

The [remaining composition work](translation-resolved.md#what-would-close-the-full-criterion)
starts with deriving each declaration's uses, body, permission graph
and stage requests together from parsed source. Then derive storage
and binding evidence from those bodies and connect their required
regions to the strict byte checker. The 189 open rule obligations are
unchanged. Keep this boundary visible before claiming the complete
8.13b criterion or starting the universal 8.13d audit.

### 8.13a · Language coverage · December 18, 2026

The [classification stage](translation-language.md) is complete for
the reviewed specification and pinned Odin source revision 8169255b9.
[Five Lean modules](../../proofs/ThorGrammarClosure.lean) now connect
the compiler and tooling alphabets, packet tags, overlays and contextual
uses to all 332 contracts and 94 judgments. Every rule has a case and
every case has a rule. The file theorem preserves repeated occurrences,
nested choices and disabled alternatives for arbitrary modeled settings.
The byte theorem characterizes the local reader on cache hits and misses.
The packet theorem starts with the resolver's validation of the normalized
wire. Unknown names and unresolved packet roles remain visible.

* Compared the compiler's 89 AST alternatives and 109 non-marker token
  entries separately with the tooling library's 90 nodes and 108 entries.
  Added checks for the SDK custom keyword range, changed visitor guards,
  unknown Rust tags and altered role and rule assignments.
* Fixed a reproducible off-by-one and truncation in the frontend's custom
  keyword lookup. The first entry previously returned the second. Verified
  the first, middle, last, missing and large ordinals in all three profiles.
* Added missing backslash continuations to the Lean scanner, including
  their effects on implicit semicolons, position ordering and gaps. The
  first packet regression still failed on the gap following the backslash.
  After correcting gap recovery, all four Odin and Thor checks agreed with
  the native packet, positions and normalized rows for LF and CRLF.

The kernel audit covered 420 modules, 3,771 named theorems and 570 structure
constructors. Of the 3,728 earlier statements only `ThorFrontGrammar.code`
changed, adding the continuation case. All 43 new statements support
classification. The seven new audited roots use only standard Lean axioms.
The two final premise records agreed byte for byte. All 405 compiler
comparisons passed, including the generated code checks. The release
inventory includes 1,042 tests, up from 1,035. It was checked for
preservation. This was a targeted run on the Mac. Windows stayed offline.

All 242 distinct targeted Python tests and six native tokenizer tests
passed. The runs covered parsing, normalized packets, scope, emission,
the driver, deliberately altered inputs and assertion hygiene. They reused
freshly built Lean objects. Logs, test names, the compiler hash and the
compressed premise report are in `dist/validation/grammar-coverage/`.

The ordinary `~/Thor/thor` uses the tested frontend sources and unchanged
Rust compiler. Checked, assertion-disabled and unchecked optimized builds
of a project with both line endings ran successfully. The installed
tokenizer also passed the custom keyword regression. PATH was unchanged.

The next task at this checkpoint was [8.13b](translation-core.md#813--whole-language-composition).
Use the ordered plans and retain the original use sites. All 189 open
obligations still have the same inputs. Proving behavior for compositions
and establishing that every valid program reaches the correct production
representation remain separate work. Preserve the formal boundary between
the reviewed source alphabet and all possible input bytes.

### Native scalar directory correspondence · December 18, 2026

Issue 5 covers the [ordinary directory launch](translation-shared.md#native-directory-handoff)
for the admitted executable and exported scalar library on this Mac.
The regular parser, resolver, checks, lowering and publication still
produce the code. The Rust compiler now verifies the project input,
complete Odin file and command at each launch. It never substitutes the
reference output. No flag is needed.

[The directory theorem](../../proofs/ThorHandoffFiles.lean) starts with a
normalized source listing, any tracked starting disk, digest and modeled
cache history. It derives one output that preserves behavior for every
64-bit argument. It characterizes exactly which initial launches and
retries can pass, including project and SDK inputs, output inventory,
working directory and explicit environment changes. There is no premise
of successful checking or a correct translation. [The source checks](../../proofs/ThorHandoffInstalled.lean)
match the installed comparison code and the audit reads the invocation
from the real driver.

* Corrected the model's rejection of legal identifiers containing the
  path-derived prefix. The native selector extends that prefix with
  `x_` until it is fresh. The proof covers repeated extensions.
* Resolved an initial comparison failure caused by the resolver adding
  shared SDK declarations. Those are distinct from the project input.
* Fixed a discrepancy during review. The first adapter omitted explicit
  environment changes. The final comparison permits only the configured
  SDK mirror and rejects other additions, replacements and removals.

The proof assumes the reviewed Rust operations and platform contracts,
including stable reads and SDK identity. It does not establish that all
upstream Rust executions reach the comparison or that intermediate
syntax and resolution data are identical. Retain those obligations
for 8.13b–c. The universal theorem remains open.

The Lean audit covered 415 modules and 3,728 named theorems. It
preserved all 3,695 prior theorem signatures and 569 prior constructor
signatures. It added 33 theorems and one constructor. All 15 new proof
roots use only standard Lean axioms. The independent audit report
matched the reviewed premises byte for byte. All 405 compiler comparisons
and the generated code checks passed. The coverage inventory recognizes
1,035 release tests. The full-language count remains 437 modeled
obligations out of 626, with 189 open.

All 292 distinct targeted tests passed, including the prior 268 tests,
43 ordinary handoffs compared with Lean, rejection of altered outputs
and commands, environment and SDK changes, retries, assertion hygiene
and both sides of the 65,536-byte limit. The 43 handoffs are cases
within the driver suite. Each replay used a separate input directory
after an initial parallel test runner shared scratch files. Evidence
is in `dist/validation/shared-native/`, including the test list, audited
premises and compiler hash.

The user's ordinary `~/Thor/thor` resolves to the tested compiler. All
12 shell cases passed across ordinary, assertion-disabled and optimized
unchecked builds. The six normalized builds ran the comparison. The
three immutable writes failed at line 4, column 5. The three executable
programs outside the grammar computed 44 without claiming coverage.
All 36 additional builds with a constant timestamp in a directory with
spaces passed. A separate Odin-only control reproduced its rejection of
an `=` in the output path. Keep the backend path contract explicit.
No Windows access.

### General scalar mandatory review · December 18, 2026

Issue 4 is proved for the two admitted scalar file shapes. The
[general frontend theorem](../../proofs/ThorFamilyFull.lean) derives
translation success and preservation of behavior from the normalized
scalar domain, tracked outputs and a valid private prefix. The caller
supplies no review result, graph, inferred signature, edit plan or
successful observation. The full reader and the specialized reader
produce the same modeled command and disk. Their replay checks agree
even outside the domain, where both may reject.

* [Request selection](../../proofs/ThorFamilyRequests.lean) derives the
  exact list of checks. Role resolution and row inspection exclude
  assignments and contract fields. The executable entry and library
  export add no extra requests. Identifier spellings such as `contract`
  are allowed.
* [Statement coverage](../../proofs/ThorFamilyReviewChain.lean) proves
  that any successful arithmetic plan covers the whole block in order.
  A declaration initialized by a call at any position excludes that
  plan. [The pure-body proof](../../proofs/ThorFamilyReviewBody.lean)
  establishes immutability, the single normal exit and ownership closure.
* [Scanning the original bytes](../../proofs/ThorFamilyReview.lean)
  succeeds for every admitted chain. This discharges the final review
  premise of the graph proof. The limits 80, 32 and 12 are unchanged.
  For both file shapes, review succeeds at 65,535, 65,536 and 65,537
  bytes. The last size is outside delivery and fails replay.

One regression deliberately inserts a slice allocation into an arithmetic
chain. That mixed body is outside this grammar. The Lean scan returns
unsupported, and the native compiler flags the unfreed owner. The tests
separately check supported ownership diagnostics, writes to immutable
locals, scoped cleanup and the restored source after a failed build.
No production compiler change was needed.

Lean checked 408 modules and 3,695 named theorems. All 3,655 prior
theorem signatures and 569 structure signatures were preserved.
All 13 new roots use only `propext`, `Classical.choice` and `Quot.sound`.
There are 56 audited roots and 1,030 tests in the release inventory.
The clean and incremental premise records match byte for byte. The
whole-language counts remain 437 proved and 189 open.

All 268 distinct targeted tests passed without skips on this Mac.
The generated Rust tables and Odin guards matched. The 405 compiler
comparisons, structured buffer checks, Lean release statements, release
inventory and assertion hygiene passed. The regular shell resolved
`~/Thor/thor`. Both file shapes built in checked,
assertion-disabled and optimized unchecked modes. Invalid edits failed
at the offending line in each profile. A separate executable with a
calling `main` checked the value at runtime outside the proof's grammar.
Evidence is in `dist/validation/shared-mandatory/`. No Windows access.

**Follow-up** — [the directory launch check](translation-shared.md#native-directory-handoff)
now compares the production result with this derivation.

### General scalar graph and project agreement · December 18, 2026

Issue 3 is proved for every admitted scalar executable and library.
[Graph and project agreement](translation-shared.md#graph-and-project-agreement)
needs only grammar membership. The proof does not take a successful
lookup, graph check, report or mandatory review as a premise.

* [Ancestry](../../proofs/ThorFamilyAncestry.lean),
  [body filtering](../../proofs/ThorFamilyBodyFilter.lean) and
  [procedure selection](../../proofs/ThorFamilyProcedures.lean) identify
  unique procedure keys, blocks and type children in the parsed wire.
  A later top-level procedure cannot contribute a nested default body.
* [References](../../proofs/ThorFamilyReferences.lean) connect the actual
  project answers to byte positions through the selected name slots.
  [The complete scan](../../proofs/ThorFamilyLinks.lean) yields the
  traversal’s ordered `2n + 1` links for `n` locals, including the last
  read. The executable’s `main` is found and has zero links.
* [Coherence](../../proofs/ThorFamilyCoherence.lean) proves
  `ThorFamilyGraph.consistent`, produces the unique valid pair of unified
  observations and computes the typed result without an agreement premise.
  `equivalent` reduces the original frontend predicate to successful
  mandatory review, preserving both kinds of failure. The limits of
  80, 32 and 12 and the 65,536-byte delivery limit are unchanged.

The [observer](../../rust/examples/frontend_observer.rs) now normalizes
the listing root using the loader’s path convention. The old observer
failed on an aliased project directory such as macOS `/var`. The
[regression](../../tests/test_translation_driver.py) checks identical
reports through a parent path and a symbolic link. This is a test
harness change. The compiler and resolver are unchanged.

The [new regression cases](../../tests/translation_family_coherence.lean)
distinguish reordered references, stale lookups, missing and ambiguous
procedure keys, empty versus missing bodies and different targets with
the same byte address. Repeated answers and all four reports are checked.
Native project results matched the full modeled run after ten fixed-size,
fixed-timestamp rewrites. Independent graph and lookup checks passed
at 65,535, 65,536 and 65,537 bytes in both shapes. Only the first two
sizes are within the delivery theorem.

Lean checked 401 modules with 3,655 named theorems and 569 structure
constructors. All prior theorem and constructor signatures are unchanged.
The 41 new theorems include a comparison lemma factored out of the
previous body report proof. The clean and incremental premise records
are byte-identical. The audit checks 43 roots. The release inventory
now includes 1,024 tests. The scoped count remains 437 proved and
189 open. Lean reported only `propext`, `Classical.choice` and
`Quot.sound` for the eight new audited roots.

All 241 distinct targeted tests passed without skips on this Mac.
The 138 unified and composed comparisons passed again with the fixed
observer. The generated tables, Odin guards, 405 compiler comparisons,
structured buffer proofs, release checks and assertion hygiene passed.
The shell resolved `~/Thor/thor`. A scalar example
and a variant calling the function from `main` built and ran in checked,
assertion-disabled and optimized unchecked modes. The calling variant
is a runtime check outside this proof’s grammar. Evidence is in
`dist/validation/shared-coherence/`. No Windows access.

**Next at that checkpoint (now complete)** — prove `ThorFamilyFrontend.checked` returns `some (.ok ())`
for every admitted file. Start with `ThorSemanticProgram.complete`,
the exact request list, direct write checks and the scalar pure-body
review. Discharge `ThorFamilyCoherence.obligations` without assuming
successful translation. Native correspondence and the whole-language
theorem remain open.

### General scalar signatures and reachability · December 18, 2026

Issue 2 is complete for both admitted scalar shapes. No change to the
compiler, interpreter, grammar, search limits or delivery limit.

* [Signature parsing](../../proofs/ThorFamilyFormals.lean) and
  [assembly](../../proofs/ThorFamilyWorld.lean) compute every body,
  parameter, result and dispatch definition from the catalog. Keys use
  keyword positions. A variable’s site uses its own name position.
* [Operand classification](../../proofs/ThorFamilyOperands.lean),
  [arithmetic](../../proofs/ThorFamilyArithmetic.lean) and
  [statement checking](../../proofs/ThorFamilyLocalTrace.lean) resolve
  the RHS in the incoming scope and freeze the new local.
  [Traversal](../../proofs/ThorFamilyTraversal.lean) proves the exact
  `n` facts and `2n + 1` reference links including the last read.
* [Reachability](../../proofs/ThorFamilyReach.lean) proves closure,
  uniqueness, no outgoing calls and the minimum budget including the
  final stop. A library needs two steps. An executable also checks
  empty `main` and needs three. Neither depends on the local count.
* [Discovery and typing](../../proofs/ThorFamilyGraph.lean) derive
  the graph from the source image, prove the empty flow summaries
  and compute the complete result table on the modeled 64-bit target.
  The scalar returns one eight-byte, eight-aligned cell. The entry
  procedure returns nothing. The original frontend predicate equals
  `ThorFamilyGraph.obligations` on success and failure.
* [Report construction](../../proofs/ThorFamilyReport.lean) proves
  that the predicted body report passes the independent body checker.
  Accepted reports compute the same world and nodes. This leaves
  the independent project-link comparison for the next step.

**Follow-up completed above** — prove `ThorFamilyGraph.consistent`. Connect the procedure
and body sites in the project packet to `ThorFrontProject.bodyLinks`
using the existing repeated lookup schedule. Show agreement with
`ThorFamilyTraversal.refs` and empty links for `main`. Then discharge
`ThorFamilyFrontend.checked` for all admitted files. The empty flow
and layout checks need no further scalar premise. Native correspondence
and whole-language composition remain open. See [scope](translation-shared.md#general-scalar-signatures-and-reachability).

Lean checked 395 modules, 3,614 named theorems and 569 structure
constructors. All 386 previous module signatures stayed unchanged.
Clean and incremental builds produced byte-identical premise reports,
including the 35 audited roots. The generated tables and guards,
405 compiler comparisons and structured buffer checks passed. The
release inventory includes 1,022 tests. The rule counts remain 437
scoped obligations proved and 189 open.

All 239 distinct targeted tests passed without skips on this Mac.
[Graph regressions](../../tests/translation_family_graph.lean) cover
signature damage, incompatible parameter and result types, wrong
procedure keys, reordered and missing rows, links, calls, types,
layout and fuel. The [native observer](../../tests/test_translation_driver.py)
matched the predicted report on 14 cases through 129 locals and ten
same-size, same-timestamp writes. Separate graph checks matched at
65,535, 65,536 and 65,537 bytes for both shapes. The last size is
outside the 65,536-byte delivery theorem. The ordinary shell resolved
`~/Thor/thor` and the test application built and ran
checked, assertion-disabled and unchecked optimized. Evidence is in
`dist/validation/shared-graph/summary.json` and
`dist/validation/shared-graph/premises.json.gz`.

### General scalar binding selection · December 18, 2026

* [Role selection](../../proofs/ThorFamilyRoles.lean) uses preorder
  and ancestry to separate overlapping spans. [Signature roles](../../proofs/ThorFamilySignature.lean)
  include the three equal-span nodes around the unnamed result.
* [Registration](../../proofs/ThorFamilyBindings.lean) computes the complete
  declaration table for both shapes from the real frame and link builders.
  [Uniqueness](../../proofs/ThorFamilyUnique.lean) derives distinct names
  from source admissibility and excludes lexical bindings for both `int`
  annotations.
* [Selection](../../proofs/ThorFamilySelection.lean) proves visibility,
  spelling and the exact declaration and slot for every operand and
  the implicit return. [File and project resolution](../../proofs/ThorFamilyAnswers.lean)
  gives exactly `2n + 6` predicted answers for `n` locals. This includes
  the `int` misses, both shapes and any collision with the `export` marker.
  [Repeated lookups](../../proofs/ThorFamilySchedule.lean) are proved in
  forward, reverse and alternating order, with a separate corollary for
  both accepted project reports.
* [Alignment](../../proofs/ThorFamilyResolution.lean) proves the shadow
  check for `type_of`, the edit positions, operator choices and return
  site. `equivalent` reduces the original frontend check to `typed`,
  `checked` and the single-result layout test, preserving failure.
  The [scope and assumptions](translation-shared.md#general-name-resolution-and-binding-selection)
  distinguish the proof for arbitrary admitted chains from native tests.

The next task at this checkpoint was signature construction and graph
traversal, completed above. The existing
limits of 80, 32 and 12 and the 65,536-byte delivery limit are unchanged.
General native correspondence and arbitrary Thor programs remain open.

Lean checked 386 modules, 3,555 named theorems and 569 structure
constructors. The clean and incremental builds produced identical
premise reports. All 364 previous module signatures are unchanged.
The audit now inspects 27 roots. The generated tables and guards,
405 compiler comparisons and structured buffer checks passed. Three
new tests bring the release inventory to 1,020. The scoped rule count
stays at 437 proved and 189 open. These new proofs support the scalar
frontend and do not retire a whole-language obligation.

The [binding regressions](../../tests/translation_family_resolution.lean)
check explicit row identities, missing or changed slots, scope chains,
ordering, type lookups, malformed references and repeated requests.
[Native checks](../../tests/test_translation_driver.py) cover 14 sources
through 129 locals in three parser profiles, plus ten single-name edits
at constant size and timestamp. Project reloads agreed with the file
tables. Additional checks matched the lookup results at 65,535, 65,536
and 65,537 bytes in both modes.

The regular shell resolved to `~/Thor/thor`. All
14 examples built. The exported object and a caller with shadowed
names also passed in checked, assertions-disabled and unchecked
release modes. No compiler changes were needed. Validation stayed
on this Mac.

All 149 distinct targeted tests passed without skips, including the
broader project and scope suites. Local evidence is in
`dist/validation/shared-bindings/summary.json` and
`dist/validation/shared-bindings/premises.json.gz`. The release inventory
check verifies test membership. This run focused on the affected suites.

### General parser and syntax tree · December 18, 2026

* [Words](../../proofs/ThorFamilyWords.lean), [tokens](../../proofs/ThorFamilyTokens.lean),
  [statements](../../proofs/ThorFamilyBody.lean) and [files](../../proofs/ThorFamilyParse.lean)
  now derive the general parser's result for every admissible scalar source.
  The input is the original byte stream, with no witness from a parser run.
* [Comment attachment](../../proofs/ThorFamilySyntax.lean) preserves the
  tree at every depth. The proof covers all gaps, including the space
  after the last declaration and both forms of the package header.
* [Preorder rows](../../proofs/ThorFamilyRows.lean), [metadata](../../proofs/ThorFamilyMarks.lean),
  [gap scan](../../proofs/ThorFamilyGaps.lean), [feature overlays](../../proofs/ThorFamilyWire.lean)
  and [immutable locations](../../proofs/ThorFamilyDetails.lean) are
  checked. [Row validation](../../proofs/ThorFamilyValid.lean) discharges
  the real resolver guard, including UTF-8 spelling and parent order.
* [File opening](../../proofs/ThorFamilyReader.lean) now works under
  the domain and source mode alone. Both project readers agree and
  valid cache histories preserve the syntax result.
* The [package catalog](../../proofs/ThorFamilyCatalog.lean) and
  [declaration reader](../../proofs/ThorFamilyDeclarations.lean) derive
  the active source, package and exact declaration payloads, including
  the export attribute and the executable's separate entry point.
* [`ThorFamilyFrontend.equivalent`](../../proofs/ThorFamilyFrontend.lean)
  reduces the original frontend check to the same Boolean computed from
  these syntax results. This preserves failure as well as success. The
  syntax proof covers every [admitted scalar chain](translation-scalar.md#exact-domain)
  in either mode, without the delivery size limit or a supplied tree.
  `ThorFamilyReader.values` proves that every integer spelling comes
  from the current bytes. Replacing `0` with `7` can leave the entire
  tree unchanged because the tree stores the literal's span.

At this checkpoint, a unique observation for fixed bytes still needed
a proof that it denotes the intended binding. The subsequent binding proof
above closes that gap. `ThorFamilyFrontend.correct` itself still
requires the residual semantic checks on every admitted file up to 65,536
bytes, alongside managed storage and a fresh private name. The
[parser proof](translation-shared.md#general-parser-and-syntax-tree)
concerns the Lean frontend. Correspondence to all native frontend
operations remains open.

The clean 364-module build reproduced the incremental premise report
byte for byte. All 349 previous module signatures were preserved. The
audit now covers 21 roots, 3,442 named theorems and 567 structure
constructors. The four generated Rust tables, Odin guards and 405
compiler comparisons passed. The release inventory gained three tests
for a total of 1,017. The scoped inventory remains at 437 proved and
189 open.

All 112 distinct targeted tests passed without skips. The
[parser regressions](../../tests/translation_family_parser.lean)
include malformed input, altered trees and metadata, chains through
129 bindings and files of 65,535, 65,536 and 65,537 bytes. The
[native checks](../../tests/test_translation_driver.py) matched all
eight scalar packets. The broader [syntax suite](../../tests/test_translation_syntax.py)
matched all 132 projected cases. The regular shell command resolved to
`~/Thor/thor`. In a scratch project, changing a literal
from `0` to `7` and back with the same file size and timestamp produced
the right Odin each time, in checked, assertion-disabled and unchecked
release builds. No native compiler change was needed. Mac only.
Local evidence is in `dist/validation/shared-parser/summary.json` and
the adjacent logs.

### General scalar directory proof · December 18, 2026

[Scope and next obligations](translation-shared.md#general-proof) ·
[Kernel statement](../../proofs/ThorFamily.lean) ·
[Packet theorem](../../proofs/ThorFamilyPacket.lean) ·
[Scalar tests](../../tests/translation_shared.lean) ·
[Packet tests](../../tests/translation_family.lean)

* Lean checked the full scalar grammar for both normalized directory
  requests. The shared scanner, lexical lookup, ordered dispatcher,
  edit splicer and delivery are connected through an integer-specific
  projection. `ThorFamily.correct` has no replay or edit premise.
* The original packet path now derives `ThorFamily.agrees` and
  `matchesFile` from facts about the unedited typed tree.
  `ThorFamilyPacket.correct` assumes the full frontend establishes
  `tree` for every admitted file. The two original packet proofs remain
  independent of that premise. Tests reject changes to declaration
  order, operator, locations, qualification, rendered output and arguments.
* For any captured inputs `ThorFamilyPacket.replay_factor` isolates
  exactly what the original replay checks beyond the scalar replay.
  `ThorFamilyPacket.replay_iff` proves that the original replay accepts
  exactly the modeled command and delivered bytes given `tree` for
  that individual file. The regression derives both directions with
  arbitrary observations for both modes by checking the tree in Lean.
* Reproduced failed native builds with functions named `bool` and
  `string`. The validator and padding helper now refer to primitives
  through the private builtin import. Corrected the model's rejection of
  `bool` and `unreachable` as user names. Helper review requires exact
  qualification, including in the SDK variants.

The clean 349-module rebuild and incremental audit produced identical
reports covering 17 roots, 3,299 named theorems and 567 structure
constructors. All four generated Rust tables, the Odin guards and 405
compiler comparisons passed. The native audit preceded the last packet
proof, which changed no generated code. All 203 distinct targeted tests
passed without skips. The release inventory now selects 1,014 tests.
The scoped counts remain 437 proved and 189 open.

The 36 native handoffs passed. An additional 30 directory builds
matched **both** Lean models, including 1,024 bindings and files at
65,535 and 65,536 bytes in both modes. Replaying the 257- and
1,024-binding captures together through the general Lean frontend took
about 37 minutes. This is an optional stress run outside ordinary builds
and the release selection. The permanent packet tests go through 129
bindings and separately exercise the byte limit.

The login shell resolved
`thor` to `~/Thor/thor`. Its updated compiler binary
matches the tested binary. PATH and source files in that installation
are unchanged. A separate consumer
called six exported functions with shadowing names and got the expected
results in checked, assertion-disabled and unchecked release builds.
Validation ran on this Mac only. Local evidence is under
`dist/validation/shared-family/`. See `summary.json` for the exact
test list, `observations.json.gz` for captured source, output and
normalized commands, and `premises.json.gz` for the kernel report.

Next prove `ThorFamilyPacket.tree` through the general parser, packet
serialization, resolution, signature and mandatory checks. Keep the
direct route. Native correspondence and the universal theorem remain
open. See the [reassessment](translation-shared.md#reassessment-for-813).

### Before 8.13 · Assumption audit and shared pilot, December 18, 2026

[Audit, shared build and next proof obligations](translation-shared.md) ·
[Kernel proof](../../proofs/ThorSharedPilot.lean) ·
[Regressions](../../tests/test_translation_shared.py)

1. The premise report now traces ten Lean roots through declaration types
   and bodies, including private dependencies. It classifies every outer
   argument, the 54 production requirements and all 189 open rule
   obligations. The universal theorem remains open.
2. The shared directory model now proves `ThorBoundary.Correct` for
   the exact application and exported object from 8.12b. The proof
   derives the edits from the shared frontend, reads the entire published
   Odin file and checks the command. The model now handles `@(export)`
   and immutable integer chains. The native compiler was unchanged.
   For the rest of the scalar family `ThorSharedRoute.transfer` still
   requires a proof that the frontend and dispatcher select the right
   edits. Keep the direct route.

The final clean audit passed across 343 modules, 3,245 named theorems
and 563 structure constructors. Clean and incremental premise exports
agreed, including the explicit correctness theorem and both directions
of the replay check. All four Rust tables and the Odin guards matched.
All 405 compiler comparisons agreed with Lean. All 17 driver and audit
tests, 93 adjacent tests and seven assertion hygiene tests passed.
An additional 22 native captures matched the shared calculation for
both modes at 11 chain lengths through 128.
The release selection grew from 1,003 to 1,009 tests. The scoped counts
stay at 437 proved and 189 open. This work adds no new compiler option.

The login shell resolved `thor` to `~/Thor/thor`. Its
release binary matched the test binary. Lean checked all 9,592 application
bytes and 9,616 object source bytes from ordinary directory builds. PATH
and the installation were unchanged. Checks ran on this Mac only.
Evidence is under `dist/validation/shared-pilot/`, including
`assumptions.json`, `premises.json.gz`, `final-audit.log` and `matrix.log`.

This checkpoint left `matchesFile` open for arbitrary legal scalar chains.
The newer packet proof above reduces that obligation to the frontend.
The plan for [8.13a–d](translation-core.md#813--whole-language-composition)
continues with independent source coverage, composition, availability and rejection,
and an audit of the universal theorem. See the
[reassessment](translation-shared.md#reassessment-for-813).

### Core 8.12h · Ordinary driver composition, December 18, 2026

[Proof, route inventory and limits](translation-driver.md) ·
[Regression tests](../../tests/test_translation_driver.py)

The modeled composition and closed pilot are complete. The application
theorem accepts a positional source and no flags. It follows the build
through recognition, translation, publication and readback at the Odin
argument position. The shared theorem connects selected operations to
the same snapshot, signatures, mandatory checks, nested dispatch,
independently parsed output and disjoint backend retries. Separate
results require exact replay identity and a current snapshot after
source edits.

Fixed source selection with separate `--fn-safety` and other option
values, including values that looked like version requests or other
compiler options. Tool selection and diagnostics respect the same
argument boundaries. File builds check their entry while directory
builds and imported packages continue to reject extra Odin sources.
The compiler resolves the selected target before publication.

Eight Lean modules add 42 named results. The clean combined audit
passed for 338 modules, 3,226 named theorems and 560 structure
constructors. All 405 compiler comparisons agreed with Lean. Semantics,
scope, release inventory and whitespace checks passed. The release
selection grew from 992 to 1,003 tests. The final clean 11-test
driver group and combined proof audit supersede preliminary runs
started before the companion module and test fixes were present.

On this Mac 189 Rust library tests and 272 distinct selected Python
tests passed, including all seven assertion hygiene tests. All 30
bundled examples checked successfully. All 91 emitted Odin files
matched the prior compiler byte for byte. Two checks remain unverified
here, one requiring a Windows SDK for a cross-target vet configuration
and one requiring Windows process exit codes. No Windows PC access.

The ordinary login shell resolved `thor` to `~/Thor/thor`.
The updated release passed the flag-free file build, option, directory,
sibling and runtime argument checks. Checked, assertion-disabled and
unchecked builds passed. PATH and existing checkout edits were preserved.
Local evidence is in `dist/validation/core812h-W7DUYtjv/summary.json`,
with `final-audit.log`, `complete-driver.json`, `shell.log` and the
broader comparisons alongside it.

Next is [8.13a](translation-core.md#813--whole-language-composition).
The inventory still distinguishes 437 scoped results and 189 open
obligations. The shared result requires proofs for the selected native
operations, emitted syntax and delivery preconditions. General native
correspondence and arbitrary feature combinations remain open.

### Core 8.12g · Physical inputs, caches and Odin handoff, December 18, 2026

[Delivery proof and limits](translation-delivery.md) ·
[Regression tests](../../tests/test_translation_delivery.py)

Nine Lean modules add 57 named results. The model connects selected
directory entries, overlays, dependency order, support bytes, cache
histories and publication to the 8.12f reader and the Odin invocation.
The Rust routing functions are generated from the Lean plan. The tests
include 54 executable model comparisons, three deliberately incorrect
routing implementations and six observed native invocations with 24
incorrect argument vectors. The observer captured generated files,
maps, runtime bytes, manifest and environment at launch.

Reproduced and fixed a leftover Odin initializer changing 4 to 21 and a
displaced cache record changing a generic `#run` from 12 to 10. The first
case now fails before handoff and preserves the extra file. The second
misses and recomputes the correct result. Repeated collection flags
select the last binding for both entry and imports. Repeated target
flags are rejected. Unix builds reserve their destination through
handoff. Repeated dependency observations retain stronger evidence and
tool identity reuse distinguishes Thor installations.

The combined audit passed for 330 modules, 3,184 named theorem signatures
and 560 structure constructors. All 405 compiler comparisons agreed
with Lean. Scope, semantics and release inventory passed. The selection
grew from 981 to 992 tests. All 11 new tests passed from a clean Lean
build. An earlier run started before the support module was added and
had an obsolete module list. The full rerun supersedes that result.

On the Mac, 187 Rust library tests and 291 distinct selected Python tests
passed, including all seven assertion hygiene checks and the opt-in
Finder launch. One cross-target policy test still requires a Windows
SDK. No Windows PC access. All 30 bundled examples checked successfully.
The 91 emitted Odin files matched the prior compiler byte for byte.
Regular `thor` resolved to `~/Thor/thor`. Checked,
assertion-disabled and unchecked runs passed, and the shell reproduced
the corrected extra-source, cache and target behavior. PATH and existing
checkout edits were preserved. Evidence is in
`dist/validation/core812g-HOqx3mX7/summary.json`, with `combined.log`,
`delivery.json`, `shell.log` and the other local comparisons alongside it.

Next is 8.12h. The 189 open obligations remain visible. In particular,
the producer still has to account for all real reads and bindings, the
SDK view, initialization schedule, effective flags and auxiliary bytes
on each native path. Do not infer complete native correspondence from
the model or the release inventory.

### Core 8.12f · Modeled serialization and native comparisons, December 18, 2026

[Serialization proof and limits](translation-serialization.md) ·
[Regression tests](../../tests/test_translation_serialization.py)

Eight Lean modules add 51 named results. The independent reader recovers
grouping, explicit and inferred declarations, and the order of deferred
cleanup for the modeled forms. A second check resolves generated Odin
across files and compares bindings, visibility and layout. The tests
feed both readers actual compiler output. They cover 1,200 operator
combinations, altered output and a generated name collision on a cached
rebuild.

The Rust emitter and Python reader now agree on UTF-8 offsets where
replacements overlap a region or where several edits touch one boundary.
Both preserve files referenced only by expansions or debug regions.
The projection agreed with an independent byte oracle on 23,814 cases in
Lean, Rust and Python. All four deliberately incorrect Rust variants
disagreed as expected. The source map replay checked 9,046,564 bytes
across 64 mapped files. The 27 other outputs are linked SDK files.

The combined audit passed for 321 modules, 3,127 named theorem signatures
and 558 structure constructors. All 405 compiler comparisons agreed with
Lean. The scope, production review and release inventory checks passed.
The release selection grew from 973 to 981 tests.

All 185 Rust library tests and 294 distinct Python tests selected for
this stage passed. These include all eight new tests, 158 diagnostics
and related regressions, and seven assertion hygiene checks. The stage
suite and combined audit ran from clean Lean builds. The wider replay
and final binary recheck reused temporary Lean objects, since removed.
All 30 bundled examples passed `thor check`. Their 91 emitted Odin
files matched the previous compiler byte for byte.

The ordinary `~/Thor/thor` now runs the tested release binary. From a
project directory it printed `35 8 10 quoted" 🦉` in checked,
assertions-disabled and unchecked release modes. With debug output it
reported the two unused names at 3:16 and 3:23 and mapped the next
declaration to byte 81 of the original UTF-8 source. PATH and local
source edits stayed intact. Mac only. Local results and logs are in
`dist/validation/core812f-ZJaUtRbY/results.json` and its directory.

The inventory still records 437 scoped results and 189 open obligations.
The native emitter must still be shown to produce the required tokens,
bindings and location data for every path. Next is 8.12g, covering
physical input selection, cache histories and delivery.

### Core 8.12e · Generated dispatch and modeled execution, December 18, 2026

[Proof and remaining native work](translation-render.md) ·
[Regression tests](../../tests/test_translation_render.py)

The ordinary Rust compiler uses two generated phases with 57 labelled
blocks. The syntax inventory now reads the Rust inside them as well as
the fallback. The scoped allocator planner previously installed captures
before validating all bindings and could leave a declaration marked in
progress after an error. A regression retries the failed declaration on
the same renderer with an existing outer capture.

Six Lean modules add 34 named results. The clean audit passed for 313
modules, 3,076 named theorem signatures and 557 structure constructors.
All 405 compiler comparisons agreed with Lean. Compiled Rust matched the
ordered plan on 2,720 inputs and 114 terminal outcomes. Four deliberately
altered plans disagreed as expected. All 182 Rust library tests and all
30 example checks passed. The final release binary produced byte-identical
Odin for all 91 files compared with the pre-change compiler.

The release selection grew from 965 to 973 tests. All 230 distinct
Python tests selected for this stage passed, including all eight new cases
and seven assertion hygiene checks. Part of the wider replay reused
temporary Lean objects. Three older tests affected by the temporary
runner's import path and truncated diagnostic output passed in isolation
with the standard runner. The complete scope inventory and release floor
checks passed. Local results and logs are in
`dist/validation/core812e-X2vZQtgs/results.json` and its directory.

The ordinary `~/Thor/thor` now uses the tested release binary. A shell
project produced `12345 49 64`, diagnosed the mixed allocator at 3:9
and ran the repaired declaration. PATH stayed unchanged. Mac only.

The 437 scoped results and 189 open obligations remain unchanged. The
dispatch proof quantifies over the dynamic Rust handlers. Native handler
behavior, runtime implementations and unconditional composition still need
evidence. All sixteen requirements are mapped in the review. Next is
8.12f, connecting the selected instructions to emitted Odin syntax.

### Core 8.12d · Source-derived semantic decisions, December 18, 2026

[Semantic proof and limits](translation-semantic.md) ·
[Regression cases](../../tests/test_translation_semantic.py)

Eight modules and 54 additional named theorems connect active file slots
to lexical bindings, typed references, overloads, default arguments,
specializations, callback origins and ordered result layouts. The local
scan checks direct immutable writes, named slice exits, unused contracts
and resolved uses of contracted procedures. A joint witness exercises
both derivations against one packet. Rejection and unsupported queries
cannot yield an artifact through the modeled gate.

Fixed promotion under unrelated shadowing, guarded contract parsing,
blank field layout and selection in the formal reader. The caller model
now checks retained inputs separately from unrelated local allocations
and reports failures at the call or consumed argument. These corrections
were in the model. The ordinary `~/Thor/thor` command matched the tested
binary, ran the layout, promotion and transfer examples, and rejected
the two caller variants at 9:9 and 9:30. No PATH or native code changes.

The pinned Lean audit passed for 60,490 declarations in 307 modules,
including 3,042 named theorems and 557 structure constructors. All 405
compiler comparisons with Lean, 181 Rust library tests and 30 bundled
example checks passed. The release selection grew from 944 to 965 tests.
The 21 additions include paired matrices of 18 cleanup and 16 guarded
transfer cases with native error positions. All 312 selected translation
tests passed with no skips, including the 21 additions, 35 syntax and
integrated resolver cases, 56 permission and review cases and 200 more
parser, scope, dispatch and composition cases. The last group reused
temporary Lean objects. All seven assertion hygiene tests passed.
Local evidence is in `dist/validation/core812d-AXg4QqFf/results.json`
and the adjacent logs. The Windows PC was left offline.

The 437 scoped results and 189 open obligations are unchanged. All eleven
8.12d requirements have model evidence with remaining production work
listed in the semantic review. A successful project derivation does not
supply every local ownership premise. Keep full native equivalence,
grammar coverage and arbitrary composition open. Next connect the
derived decisions to transformation selection and execution in 8.12e.

### Core 8.12c · Shared frontend, December 18, 2026

[Input proof and limits](translation-syntax.md) ·
[Regression cases](../../tests/test_translation_syntax.py)

Five new modules and 59 additional named theorems connect the modeled
grammar to packet recovery and ordered children through cold and reused
histories. The independent reader matched all 132 inputs on the packet
projection, positions, overlaid kinds and resolved links. The native
observer matched fresh, raw, promoted and normalized reads without a
parser available during replay.

Fixed lost metadata in f-string fields and widths, missing labeled case
children and silent operand loss during decoding. All fifteen known
operand lists are checked while extension metadata is retained. The
ordinary shell command at `~/Thor/thor` uses the tested release binary
and frontend with no PATH change. It rejected the immutable assignment
at 3:38 and identified its declaration at 3:30 on a cold build and again
with three syntax hits and no parser process. Checked, assertion-disabled
and optimized unchecked runs of the valid counterpart passed.

The pinned Lean audit passed for 59,816 declarations in 299 modules,
including review of 2,988 named theorems and 554 structure constructors.
Nine release tests were added, bringing the selection to 944. All 181
Rust library tests, 405 compiler comparisons with Lean and 30 bundled
example checks passed. The targeted development runs covered 314 distinct
Python cases. 313 passed, including the coverage and gate repeats after
the inventory refresh. One cross-target policy test required a Windows
SDK. The Windows PC was left offline. Local evidence and the test names
are in `dist/validation/core812c-GY2KWMBt/results.json` and the adjacent logs.

The 437 scoped results and 189 open obligations are unchanged. Keep the
five syntax requirements visible through 8.12g–h. The grammar and position
derivations, native parser semantics and physical codecs are still
boundaries of the model. Next use the restored rows, positions and links
to justify binding and typing decisions in 8.12d.

### Core 8.12b · Closed scalar files, December 18, 2026

[Domain, proof and architecture decision](translation-scalar.md) ·
[Kernel regressions](../../tests/translation_scalar.lean) ·
[Native regressions](../../tests/test_translation_scalar.py)

Six modules and 45 named theorems culminate in
[`ThorScalarDriver.production`](../../proofs/ThorScalarDriver.lean).
The normalized file-build model derives availability and behavioral
refinement for application and exported object forms, arbitrary admitted
chains of immutable `int` locals, names, inputs, histories and signed
arithmetic at widths of at least 32 bits. No successful replay premise.
The Rust output instructions and flag alternatives are generated from
their interpreted representations. The audit also checks fixed Rust
operations against source text. Their interpretation, CLI normalization,
real filesystem and toolchain behavior remain explicit boundaries.

The pinned audit passed for 59,405 declarations in 294 modules with
2,929 named theorems and 554 structure constructors. The release selection
rose from 925 to 935 tests. All previously protected obligations and
case contracts remain intact. The 437 scoped results and 189 open
obligations are unchanged. The scalar family does not settle a general
language rule. Next take byte recovery and uniqueness to the common
scanner, parser and front-end packets in 8.12c.

Fixed deletion of the just-published file after a case-only rename and
a missing implicit return in the native policy view. A regular shell
check then caught an unmapped diagnostic after the rename. The new
file-identity lookup passed in debug and release. The ordinary shell
command at `~/Thor/thor` uses the tested release binary with no PATH
change. Checked, assertion-disabled and optimized unchecked runs all
reported the illegal assignment in `Tiny.thor` at 4:5 and its declaration
at 3:5. All three runs of `examples/parallel` produced identical output.

All 176 Rust tests, 405 compiler comparisons with Lean and 308 distinct
Python tests passed, including all ten pilot checks and seven assertion
hygiene checks. A runner started before the final Lean import was added
failed once. Both fresh runs of that test passed. Two checks skipped on
this Mac require Windows process exit codes or a Windows SDK. These were
targeted runs. The full 935-test release selection was not run.

Across 40 alternating pairs against the previous installation, median
cold and warm elapsed times changed by −2.87% and −2.75% for the pilot,
and +1.74% and +1.47% for the same calculation with an extra blank line
using the general path. Both were within the 5% target on this host.
Local evidence is in `dist/validation/core812b-kDNtPLjl`.

### Core 8.12a · Production assumption inventory, December 18, 2026

[Revised roadmap](translation-core.md#812--production-correspondence) ·
[Production inventory](translation-correspondence.md) ·
[Regression tests](../../tests/test_translation_correspondence.py)

**Complete for the reviewed scope.** The inventory partitions all 288
model modules into 23 groups and maps the
19 assumption classes to 51 requirements and 154 implementation or review
locations. Each of the 189 open obligations has an explicit route. The
437 scoped results and 189 open obligations remain unchanged. The mappings
show where to look for a proof. They cannot establish that the implementation
meets the requirement or that the specification covers the whole grammar.

The pinned Lean audit checked 58,678 declarations. The new `--premises`
report exposes 2,884 named theorem signatures, including nine private
lemmas, and 550 structure constructors. The review assigns 361 fields
across 88 structures, including all 160 proof conditions and every input
of 33 selected records. Implicit arguments and changed hypotheses enter
the signature check. The release floor now also protects open obligation
wording and routes. Its 925 selected tests include 14 new regressions.
The previous floor still passes.

Fixed a separate cache identity omission. The Rust build now includes
embedded JSON under `rust/data` and `cli/help.json`. A disposable build
checked that each of the six data edits changes the embedded revision and
restoring the bytes restores the revision. Updated the compiler reached by
`~/Thor/thor` without changing PATH. In `examples/parallel`
the ordinary command missed the old vet cache and hit its own on repetition.
Checked, assertion-disabled and unchecked optimized runs had identical output.

The release compiler, 176 Rust library tests and 154 distinct Python tests
passed on this Mac with no skips. These include the cache, assertion hygiene,
native replay and project tests. All 405 compiler comparisons agreed with Lean.
Lean 4.37.0 and 4.37.1 yielded identical premise reports after applying the
field mappings. Both matched the generated Rust tables and Odin guards.
The source inventory covered 107,273 sites in 350 files. The gate verified
the release selection. The full 925-test release run was outside this pass.
Local evidence is in `dist/validation/core812a-odm8nLTJ/results.json`
and the adjacent reports. No remote machines were used.

Next is **8.12b**. Prove a pure integer procedure with an immutable local,
arithmetic and a return from source bytes through ordinary delivery, including
successful compilation for every admitted history. Review the approach
before extending it to the rest of the grammar.

### Core 8.11 · Project resolution, December 18, 2026

[Proof boundary](translation-projects.md) ·
[Lean regressions](../../tests/translation_projects.lean) ·
[Independent and native checks](../../tests/test_translation_projects.py)

**Complete for normalized project snapshots and typed interfaces.** Nine
modules derive file and branch selection, logical import paths, exact
dependency closure, cycle rejection, visibility, reservations, file scopes
and overload catalogs. `ThorProjectLink.decision` characterizes successful
project checks. `ThorProjectProgram.discovery`, `admission`, `composition`,
`field` and `replay` connect file IDs to the earlier program proofs.

The compiler now checks actual privacy attributes on wildcard imports.
Comments and link names containing “private” cannot hide a public name,
and a hidden candidate cannot take another package's public call. Explicit
selections of live globals validate their types without reading them.
Generated checks respect shadowed builtins and request facts for the selected
SDK packages. Inactive public names still reserve wildcard slots by design.

The clean Lean 4.37.0 audit passed for 58,678 declarations including 26,386
theorems. Generated Rust tables and Odin guards matched. The release
inventory grew from 2,809 to 2,884 named theorems and from 894 to 911
tests without removals. All 75 new theorems use at most `propext`,
`Quot.sound` and `Classical.choice`. The clean regression rerun passed
all 47 fixed and 1,038 generated examples, including every three-vertex
directed graph and 60 import and visibility combinations.

All 379 distinct focused tests passed without skips, including 17 new
release tests, plus 176 Rust library tests and seven assertion checks.
The scope, semantics and release inventory checks passed. The complete
911-test release suite was outside this run. Thor and Odin agreed after
a provider changed from a constant to a live variable. Cold and warm
emission matched in checked, assertion-disabled and unchecked optimized builds.

The ordinary `~/Thor/thor` command uses the tested release
binary with unchanged PATH and local sources. All 74 shell checks passed,
including eight expected diagnostics. Separately, `thor vet` reported
all 30 bundled and 22 local projects safe with no leak findings or cleanup
budget stops. These are memory verdicts, separate from translation replay.

**Next is 8.12.** Connect physical discovery, parser output, Rust decisions,
serialization, cache keys and delivered Odin to the model. Whole-grammar
availability and composition remain for 8.13. The 189 open production
obligations are unchanged. Evidence in `dist/validation/core811-xQNhw8js`
includes `results.json`, the final test logs, audit and vet reports. Local
Mac only.

### Core 8.10 · Generated helpers, December 18, 2026

[Proof boundary](translation-helpers.md) ·
[Lean regressions](../../tests/translation_helpers.lean) ·
[Independent and native checks](../../tests/test_translation_helpers.py)

**Complete for resolved helper instructions and supported worker schedules.**
Nine modules relate formatting and comprehension order, capture and
cleanup, exact arithmetic and worker execution to generated instructions.
`ThorHelperCode.emitted` preserves outcomes and effects.
`ThorHelperProgram.composition` covers enclosing procedure histories,
`replay` and `stored` cover staged results, and `resolved`, `field`
and `traversal` bring earlier checked programs back into helper operands.

Fixed a silent allocation refusal that could leave `pmap` jobs undone.
Mapping three jobs returned all zeroes or omitted the final result.
Missing work or task storage now selects local execution. Missing output
storage fails before dispatch. Checked and ordinary actions and values
have regression tests. Formatting and set conversion keep their essential
guards when assertions are disabled. Checked the changed runtime sources
and refreshed four package identities and both no-allocation I/O profiles.

The Lean 4.37.0 audit passed for 57,381 declarations including 25,743
theorems. The four generated Rust tables and Odin guards matched. The
release inventory grew from 2,747 to 2,809 theorem names and 889 to 894
tests without removals. All 62 additions use at most `propext`,
`Quot.sound` and `Classical.choice`. All 46 fixed and 830 generated Lean
examples passed, including deliberately incorrect transformations.

All 747 distinct focused tests passed, counting each method once and
including successful reruns after the package and I/O profile updates.
No tests in this selection were skipped. The 176 Rust library tests,
seven assertion checks, scope and release inventory checks passed.
The full 894-test translation release suite was outside this run.

The ordinary `~/Thor/thor` command used the rebuilt
binary, reviewed profiles and matching runtime without changing PATH.
All 64 command checks passed, covering checked, assertion-disabled and
unchecked optimized builds and the comprehension verdict. A separate
`thor vet` run reported all 30 bundled examples safe on this Mac.

[8.11](translation-projects.md) now covers normalized package selection.
Production correspondence and the full grammar audit remain open. The rule inventory still has 189 open
obligations. This stage adds supporting proofs without promoting the
complete implementation of any rule. Evidence is under
`dist/validation/core810-U2Zuen9W`. Local Mac only.

### Core 8.9 · Compile-time execution and reconstruction, December 18, 2026

[Proof boundary](translation-staging.md) ·
[Lean regressions](../../tests/translation_staging.lean) ·
[Generated and native checks](../../tests/test_translation_staging.py)

**Complete for resolved compile-time requests and typed snapshots.**
Eight modules connect 8.7 specialization, 8.8 permission checks and
8.6 call histories to demand, execution, cache replay and reconstruction.
`ThorStageProgram.composition` compares ordered results through the first
stop. Only the reached prefix needs helper images. `delivered` ties each
successful result to source storage and fresh caller backing.
`retimed` separates a committed value from the latency of a fresh launch.

Fixed explicit `#run` falling back like an optional ordinary call in
aggressive modes, missing requests inside runtime switch expressions,
and execution of dead loop bodies, post clauses and switch arms.
An unknown label can leave alternatives possible, but a later definite
match still excludes its suffix. Boolean guards with fixed truth retain
their runtime effects. The native counter observed all seven calls.

The clean Lean 4.37.0 audit checked 56,074 declarations including 25,102
theorems. The release inventory grew from 2,675 to 2,747 theorem names
and from 870 to 889 tests without removals. All 72 new theorems use at
most `propext`, `Quot.sound` and `Classical.choice`. The four generated
Rust tables and Odin guards matched. All 130 fixed and 714 generated
kernel cases passed.

All 578 distinct focused tests passed without skips. These include
177 earlier clients, 23 earlier phase and computation tests, 310 native
compiler and editor tests, 49 coverage checks and all 19 new tests.
The 176 Rust library tests, seven assertion checks, scope check and
release inventory check passed. The full 889-test release suite was
outside this focused run.

The ordinary `~/Thor/thor` command used the tested
compiler. Temporary projects gave 63 expected successes and 28 expected
rejections across normal, assertion-disabled and unchecked release builds
and all four execution policies. The documentation example printed
`12 13`. Local evidence is under `dist/validation/core89-uj2SkMmd`.
No Windows access.

**Next is 8.10.** Prove formatting, comprehensions, big numbers and
runtime helpers. The current model assumes accurate resolved inputs,
typed layouts, dependency manifests and resource observations. Project
discovery, production correspondence and whole-language composition
remain for 8.11–8.13. The 189 open production obligations are unchanged.

### Core 8.8 · Permissions and ownership, December 18, 2026

[Proof boundary](translation-permissions.md) ·
[Lean regressions](../../tests/translation_permissions.lean) ·
[Independent and native checks](../../tests/test_translation_permissions.py)

**Complete for resolved ownership paths and interfaces.** Eight modules
link binding permissions and live storage to call contracts, pure function
restrictions, deferred cleanup and the caller's ownership after a call.
`ThorPermitProgram.accepted` connects permission checks to 8.7 elaboration.
`composition` follows the selected body into the execution history.
`handoff` proves input retention and distinct backing for promoted results.

Two model corrections came from native comparisons. An owned pure tuple
takes its snapshot after user defers. An ordinary procedure can take an
earlier snapshot. A local owner may occur more than once in a pure result
when repeats receive independent backing. A view cannot substitute for
that owner. Native Thor already implemented both behaviors.

The proof assumes complete, correctly paired ownership paths, access
origins, callback targets, field layouts and caller storage. Deriving this
evidence from production source and proving it matches emitted Odin remain
for 8.12–8.13. The 189 open production obligations remain open.

Lean 4.37.0 audited 54,674 declarations including 24,450 theorems. The release inventory grew from 2,597 to
2,675 theorem names and from 857 to 870 tests. All 78 additions use at
most `propext`, `Quot.sound` and `Classical.choice`. The 112 fixed and
401 generated kernel cases passed. The 888 focused tests include 115
earlier clients, 684 native and TLS tests, 49 coverage checks, 24 static
tests, three safety tests and all 13 new tests. The 176 Rust library tests,
seven assertion hygiene checks, release inventory and scope checks passed.
The full 870-test release suite was outside this focused run.

The ordinary `~/Thor/thor` binary matched the tested
compiler. From temporary project directories, it gave 30 expected
successes and 39 expected rejections across the three build modes.
An additional alternating-owner case passed at runtime and via `#run`
in each mode. No Windows access. Local evidence and totals are under
`dist/validation/core88-1vjxjenv`.

### Core 8.7 · Type and specialization decisions, December 17, 2026

**Complete for the typed declaration and specialization model.**
[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof boundary](translation-elaboration.md) ·
[Lean regressions](../../tests/translation_elaboration.lean) ·
[Generated and native checks](../../tests/test_translation_elaboration.py)

Nine modules connect lexical scope, structural substitution, generic
parameters, layout and overload selection to earlier operations.
`ThorElabProgram.delivered` ties a registered address to the emitted body
and ABI. `ThorElabProgram.composition` preserves observations at every
call and loop depth. `ThorElabClient.allOperations` also proves the reverse
type check from inspecting lowered expressions. Input assumptions include
body templates, type patterns, conditional families and static captures.
The 189 open production obligations remain open.

The call model now rejects positional arguments after named arguments,
mixed spread and element arguments in a single variadic slot, repeated
operand identities and incompatible indirect signatures. Canonical alias
lookup keeps `Box(byte)` and `Box(u8)` together without merging nominal
types. In the real compiler, constant interval predicates now retain an
expansion span and failed `where` diagnostics recover the original source
even when Odin changes whitespace. The first attempt at matching tokens
alone failed the regression before the span was added. The final compiler
passed the new tests and TLS recovered across four unsaved versions.

Lean 4.37.0 audited 52,993 declarations including 23,661 theorems.
The release inventory grew from 2,504 to 2,597 theorem names and from
840 to 857 tests. The 93 new theorems use only `propext`, `Quot.sound`
and `Classical.choice` or subsets thereof. Generated tables and guards
matched. All 112 fixed and 685 generated Lean examples passed. All
500 generated 64-bit layouts also matched native Thor and Odin in the
three build modes.

On this Mac, 778 distinct focused tests passed without skips across
the implementation and final verification runs. These include 130 earlier
clients, 266 native and TLS checks, 49 coverage tests, the 17 new release
checks, 306 diagnostics and range tests and ten combined cases. The final
build reran the new group and affected diagnostics. All 176 Rust library
tests, seven assertion hygiene tests, the release inventory, scope and
semantics checks passed. The full 857-test release suite was outside this
focused run.

Updated the ordinary command's release binary without changing PATH or
the user's source edits. From a temporary project directory,
`~/Thor/thor` gave 36 expected successes and 21 expected
rejections across checked, assertion-disabled and optimized unchecked
builds. No Windows access. Evidence and totals are under
`dist/validation/core87-u17rbte7`.

### Core 8.6 · Procedure calls and cross-call storage, December 17, 2026

**Complete for resolved procedure programs.**
[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof boundary](translation-invocations.md) ·
[Lean regressions](../../tests/translation_invocations.lean) ·
[Generated and native checks](../../tests/test_translation_invocations.py)

`ThorInvokeLink.canonical` derives call behavior from procedure bodies
for the scalar and place model. `ThorInvokeHistory.complete` covers
additional primitive operations with their own correspondence proofs.
Both relate source evaluation to compiled routines at every pair of
loop and call depths. The result includes mutual recursion, dynamic
targets, named and default arguments, multiple results, forwarding,
deferred writes and divergence. `ThorInvokeLink.initializer` connects
the earlier expression client. `ThorInvokePilot.realized` and
`echoReply` verify the narrower 8.2 pack and scalar interfaces.

Two model corrections matter for later work. A suspended call must
never turn into an error, status return or cleanup. Codes 0–3 remain
leaf exits, 4 suspends and 5 upwards route local statuses. A nil callback
must occupy the same logical slot as a bound callback. The all-zero
triple represents nil and a shifted package component preserves the
first valid procedure identity. Native reassignments already agreed.

The kernel audit passed for 51,851 declarations including 23,131
theorems. All 88 new release theorems use only the permitted Lean
foundations. The inventory keeps every earlier entry and now tracks
2,504 theorems and 840 tests. The 189 open
production obligations are unchanged. The model still takes resolved
identities, valid representations, default values and metadata, frame
permissions and result modes as inputs. It does not establish the full
source-to-emitted-Odin theorem.

On this Mac, 394 distinct focused tests passed, comprising 12 new
release checks, 74 earlier clients, 259 compiler and editor checks and
49 coverage checks. The new fixtures include 93 fixed Lean examples,
341 generated argument lists, 112 combined recursion and loop cases
and 22 native callback binding cases. All 176 Rust library tests and
seven assertion hygiene checks passed, along with scope, semantics
and release inventory checks. The complete 840-test release suite
was outside this focused run.

The ordinary `~/Thor/thor` command matched the tested
binary. It produced 30 expected successful runs and six expected
rejections from a project directory across checked, assertion-disabled
and optimized unchecked builds. No compiler binary or PATH change was
necessary. No Windows access. Local evidence and totals are under
`dist/validation/core86-f39fl9qy`.

[8.7](translation-elaboration.md) now supplies those type and specialization
decisions for the modeled fragment. The callback interface keeps its
parameter names and defaults after reassignment.

### Core 8.5 · Nested control flow and cleanup, December 17, 2026

**Complete for the resolved control and cleanup model.**
[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof boundary](translation-regions.md) ·
[Lean regressions](../../tests/translation_regions.lean) ·
[Native and generated checks](../../tests/test_translation_regions.py)

`ThorRegionCode.scheduled` and `canonical` compose the earlier expressions,
places and stores with arbitrary nested regions. `ThorRegionLocal.declaration`
connects scoped bindings. `ThorRegionProof.complete` preserves finite outcomes
and divergence. `contextual` permits checked substitutions under arbitrary
cleanup stacks. This stage distinguishes a settled observation from
completion, including when a primitive diverges. It also lets a deferred
body observe the triggering exit through `#branch_location` before a
matching boundary consumes the transfer.

The 70 new supporting theorems use only standard Lean axioms.
Lean 4.37.0 audited 50,863 declarations including 22,666 theorems. The four generated Rust
tables, Odin guards and structured buffer checks passed. All earlier
release checks remain in the inventory, which now requires 2,416
named theorems and 828 tests. The 189 open obligations remain.
Control proofs assume resolved labels, scope ends, binders, types,
result slots, ownership mode and corresponding primitives.

On this Mac, 391 distinct focused tests passed, including ten new
release checks, 65 earlier translation tests, 233 control and editor
checks, 34 ownership checks and 49 coverage checks. The Lean fixture
includes 79 fixed examples and 400 generated comparisons. For 56
terminating cases the independent trace oracle also agreed with Thor
and direct Odin in all three configurations. The 176 Rust library tests,
seven assertion hygiene tests, scope, semantics and inventory checks
passed. The complete 828-test release suite was outside this focused run.

The ordinary `~/Thor/thor` command matched the tested
binary. It produced 24 expected successful runs and six expected build
rejections in checked, assertion-disabled and optimized unchecked modes.
No compiler executable or PATH change was necessary. No Windows access.
Local evidence directory `dist/validation/core85-j5hi61ls`.

The procedure-body proofs and cleanup handoff are covered in
[8.6](translation-invocations.md).

### Core 8.4 · Assignments, indexing, slices and destructuring, December 17, 2026

**Complete for the resolved place and assignment model.**
[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof boundary](translation-places.md) ·
[Lean regressions](../../tests/translation_places.lean) ·
[Native and generated checks](../../tests/test_translation_places.py)

`ThorPlaceComposition.composed` derives target shape and execution
agreement for arbitrary finite groups of destinations and expressions.
`afterLocal` connects 8.1–8.3 declarations to subsequent assignments.
`previousRead`, `previousWrite` and `previousSlice` establish agreement
with the earlier unit-stride model. The model captures the address once,
checks the right-hand side before committing stores and retains the
visible prefix on a later failure. A compound assignment loads the
captured location after its right operand runs.

The 56 new supporting theorems depend only on standard Lean axioms.
Lean 4.37.0 audited 49,491 declarations including 21,955 theorems. Generated Rust tables, Odin guards and
structured buffer checks passed. The release inventory preserves every
earlier entry and now requires 2,346 named theorems and 818 tests.
The 189 open obligations remain. This stage assumes resolved layouts,
permissions and primitive behavior. It does not prove that every
production source and target pair instantiates the model.

On this Mac, 409 focused tests passed, including eight new release
tests, 42 earlier composition and translation cases, 255 related compiler
and editor checks, 55 indexing cases and 49 coverage checks. The Lean
fixture includes 61 fixed examples and 1,024 generated cases. The 176
Rust library tests, seven assertion hygiene tests, scope, semantics and
release inventory checks passed. The full 818-test release suite was
outside this targeted run.

The ordinary `~/Thor/thor` command matched the tested
binary. It produced 18 expected successful runs and six expected build
rejections across checked, assertion-disabled and optimized unchecked
modes. No production compiler change or PATH adjustment was needed.
No Windows access. Local evidence directory `dist/validation/core84-1ucuh5fd`.

The continuation and exit work requested here is covered by
[8.5](translation-regions.md).

### Core 8.3 · Expressions, operators and conversions, December 17, 2026

**Complete for the resolved expression algebra and its local adapter.**
[8.2–8.13 roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof boundary and handoff](translation-expressions.md) ·
[Kernel regressions](../../tests/translation_expressions.lean) ·
[Native suite](../../tests/test_translation_expressions.py)

`ThorExpressions.preserved` relates evaluation and target execution at
arbitrary nesting depth. `ThorExpressionLocal.composed` connects source
checks to the existing declaration and history proof.
`ThorExpressionSlots.prepared` extends the connection to the checked
destination conversion. Use it when deciding representability. Shape
agreement alone cannot authorize narrowing. The model now handles the
distinction between an overflowing constant and wrapping typed arithmetic,
the floating-point representation passed to power, array extents and the
16 MiB string repetition limit.

The 40 new named supporting theorems have only standard Lean dependencies.
Lean 4.37.0 audited 48,708 declarations including 21,519 theorems. The four
generated Rust tables, Odin guards and structured buffer checks passed.
The inventory preserves every previous entry and adds ten tests, bringing
the required test count to 810. The 189 open obligations are unchanged.
These results do not establish production correspondence for every AST.

On this Mac all 316 targeted tests passed, including 10 new tests, 205
operator tests, 52 earlier translation tests and 49 coverage and gate
tests. The new suite includes 596 kernel cases, with 15 real source
packets plus a changed binding, and 64 native short-circuit combinations.
The 176 Rust library tests, seven assertion hygiene tests, release inventory,
scope and semantics checks passed. The ordinary `~/Thor/thor`
binary matched the tested build. All 15 successful runs and three expected
rejections agreed in checked, assertion-disabled and unchecked release modes.
No production compiler or PATH change was needed. The full 810-test release
run was not part of this targeted pass. No Windows access.
Evidence directory `dist/validation/core83-0dpb1t5s`.

**Next is 8.4.** Carry the expression result packs and checked destination
conversions into computed places. Preserve address and bound capture before
right-hand sides, including overlapping writes and partial failure.

### Core 8.2 · Shared composition contracts, December 17, 2026

**Complete for the shared interface and the call/index pilot.**
[8.2–8.13 roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Proof scope and handoff](translation-composition-local.md) ·
[Interface](../../proofs/ThorComposition.lean) ·
[Instance](../../proofs/ThorCompositionPilot.lean) ·
[Kernel cases](../../tests/translation_composition_local.lean) ·
[Native regressions](../../tests/test_translation_composition_local.py)

`ThorComposition.compose` derives the two initializer obligations in the
unchanged 8.1 declaration proof. `ThorCompositionPilot.pilot` connects
nearest-binder resolution, dual typing, access, emission and the independent
target stack through each permitted build history. Use the canonical
lowering or the position-specific replacement theorem. The scheduler
requires successful source and target result inspection before comparing
groups. It cannot accept two missing shapes as agreement.

The concrete cases include `value :> calculate(items[-1])`, nested and
repeated calls, two scoped owners, an early exit, bounds failures, and
silent and productive divergence. A well-typed extra call changed the
result from 13 to 15. The bridge rejects it. Other controls changed the
specialization, dropped index normalization, reordered operands, changed
result types, dropped cleanup and redirected a resolved use. No production
compiler discrepancy or language decision surfaced.

Local evidence is in `dist/validation/core82-OvqvDJN3/summary.json`.
All 147 distinct selected tests passed with no skips, including five editor
or TLS tests. The 58 fixed kernel examples are supplemented by five real
packet and resolver comparisons and one deliberately wrong binding.
Each native case checked full emitted bytes under the default policy
and ran in checked, assertions-disabled and unchecked release modes.
All 176 Rust library
tests and seven assertion hygiene tests passed. All 15 ordinary
`~/Thor/thor` invocations behaved as expected, with
12 successful runs and three expected rejections. The worktree and
installed binaries matched. No compiler or PATH change, no Windows access.

Lean 4.37.0 audited 47,545 declarations including 20,957 theorems.
The 26 new named theorems depend only on standard Lean axioms. The
inventory now requires 800 tests, up from 793. The inventory check,
scope check, generated tables and guards, and semantics checks passed.
This was a targeted regression run plus the full Lean audit. The complete
800-test release run and project benchmarks were outside this proof change.
All 189 broader obligations remain open.

**Next is 8.3.** Extend the expression and conversion rules through
`Family` and `Ready`, checking contextual literal widths and short-circuit
effects first. Preserve the current clients. The pilot still assumes
typed external callees and common storage primitives. It compares actual
files on the fixtures. General correspondence between typed target terms
and production Odin bytes remains open for 8.12.

### Core 8.1g · Local declarations across builds, December 17, 2026

[Proof](../../proofs/ThorLocalHistory.lean) ·
[Kernel cases](../../tests/translation_local_history.lean) ·
[Native regressions](../../tests/test_translation_local_history.py) ·
[Scope and reproduction](grammar-audit/README.md#core-81g--local-declarations-across-builds)

**Complete for the modeled local declaration histories.**
Evidence is in `dist/validation/core81g-QbTbOu4e`.
`composition` compares the complete build sequence with fresh translation
at each current configuration. `preserved` and `rejected` cover selected
declarations. `checked` connects successful native comparisons to the same
result. Negative controls show why keeping stale permissions across the
one-byte change between `:=` and `:>` gets both directions wrong.

The regular `~/Thor/thor` command uses the tested binary.
All 15 CLI invocations behaved as expected, including three rejected writes.
The 12 successful runs printed `123 2` and checked for zero outstanding
tracked storage with assertions enabled, disabled and in unchecked release.
No compiler changes or PATH changes were needed. No Windows use.

An additional matrix matched all 144 cached and uncached build pairs,
including 24 expected rejections. It crossed explicit and inferred types,
grouped and single bindings, shadowing, mutability, build modes and a
conditional write. No production discrepancy was found. `thor transpile`
can emit a deferred diagnostic for an invalid write. The tests compare
generated files and check the final build's location and branch selection.

All 228 distinct selected tests passed with no skips, including seven TLS
tests. The new suite includes 42 kernel examples and 25 native history
replays. All 176 Rust library tests and seven assertion hygiene tests
passed. The generated tables, guards, scope, semantic inventory, release
floor and whitespace checks passed. The full 793-test release run was
outside this pass. See `dist/validation/core81g-QbTbOu4e/summary.json`.

Lean 4.37.0 audited 47,094 declarations including 20,767 theorems. The
26 new named theorems use only standard Lean axioms. The release inventory
added seven tests and retained every existing case, rule and obligation.
The 189 broader obligations are still open. The model assumes complete
semantic inputs and faithful parser serialization, with the same scope,
initializer and runtime contracts as 8.1f. An unrestricted proof about the
handwritten native driver still requires deriving those inputs and
contracts from production executions. The local history result does not
close that gap.

### Core 8.1f · Native local declarations, December 17, 2026

[Generated decisions](../../proofs/ThorLocalPlan.lean) · [Proof](../../proofs/ThorLocalNative.lean) ·
[Native tests](../../tests/test_translation_local_native.py) ·
[Kernel cases](../../tests/translation_local_native.lean)

**Local plan and native connection implemented.** The [boundary and
reproduction notes](grammar-audit/README.md#core-81f--native-local-declarations)
separate two results. `plan` derives the local translation from the
declaration and child contracts without assuming a successful run.
`production` proves agreement for a checked parser subtree, Rust resolver
answers and delivered Odin bytes. The handwritten driver, extraction and
child operations still need independent refinement for the universal goal.
Build configurations and cache composition are next in 8.1g.

The first model wrapped all results of a shared allocator call. The native
compiler correctly omits that capture for a dynamic array. The model now
selects the wrappers per result type, including maps and nominal aliases.
All four slice and dynamic array combinations evaluated the allocator once
and retained zero tracked bytes in checked, assertion-disabled and unchecked
release builds. The generated parser returned identical metadata in the
three modes.

The expanded Lean inventory hit code generation depth limits. Audit modules,
theorems and definitions in separate, bounded lists. Tests require the last
module and last claim even when all three lists grow. Parser cases keep their
original release identities when their implementation moves. Both inventory
paths now use the same mapping. The 323 case contracts kept their meanings.

The normal `~/Thor/thor` command and its Odin frontend were
updated with PATH and prior local edits preserved. A new project printed
`123 2` in all three modes. A borrowed scoped owner failed at the initializer
as expected. Evidence is in `dist/validation/core81f-SIl1Zi48`. No Windows use.

The regression runs passed 185 distinct selected tests with no skips,
including seven TLS tests, plus 176 Rust library tests and seven assertion
hygiene checks. Of the 63 kernel examples, 25 compare native output and 20
reject deliberate changes to it. All 25 delivered files were also parsed in
Odin mode. Regeneration left both helper files byte-identical. The release
floor grew by six tests and 36 supporting theorems. The full 786-test
release run was outside this pass. The 189 broader obligations remain open.
Lean 4.37.0 passed the full inventory audit of 46,625 declarations and
20,562 theorems. The generated tables, guards, scope, release floor,
assertion hygiene and whitespace checks passed. The machine-readable run
summary is `dist/validation/core81f-SIl1Zi48/summary.json`.

### Core 8.1e · Odin local declarations, December 17, 2026

[Proof](../../proofs/ThorLocalEmission.lean) · [Kernel examples](../../tests/translation_local_emission.lean) ·
[Paired, native and TLS tests](../../tests/test_translation_local_emission.py)

**Complete for the local declaration rule.** The
[local emission proof](grammar-audit/README.md#core-81e--emitted-odin-locals)
connects the 8.1b reader and 8.1c–d checks to the declaration edits, target
slots, effects and pending cleanup. `fromSource` proves existence of the
translation and preservation given the child expression contracts.
`oncePerLifetime`, `staticReuse` and `cleanupBinding` connect the writes
and deferred actions to their declared sites.

In a mixed list the native compiler associated a later scoped name with
the wrong expression. A two-result call followed by a scalar saved the
explicit allocator only for the first result. Resolution, permissions,
scoped analysis and allocator capture now count result slots. An ambiguous
scoped declaration gets advice to split out the call.

The first inventory audit reached Lean's code generator depth limit.
Required names are now checked in batches. Tests delete the final name
in each inventory to check that a short last batch is enforced.
Lean 4.37.0 audited 46,081 declarations including 20,355 theorems. All
four generated Rust tables and the Odin guards matched. All 79 kernel
examples passed, including 20 shared with the native compiler. The Mac
runs passed 373 distinct selected tests with no skips, including 32 TLS
tests, plus 176 Rust library tests and seven assertion hygiene tests.
The scope, inventory, floor and whitespace checks passed. The release
floor gained 15 tests and 50 supporting lemmas. The full 780-test release
suite was outside this pass. The 189 broader obligations remain open.
No Windows use.

The ordinary `~/Thor/thor` command uses the tested binary
with PATH unchanged. A temporary project printed `123 2` with zero bytes
outstanding in checked, assertions-disabled and unchecked release runs.
An invalid owner after two blanks failed at the borrowed initializer.
Evidence is in `dist/validation/core81e-8ugo392Z/summary.json`. Next is
8.1f, relating the native parser, resolver and Rust emitter to the model,
including rendered allocator helpers and the target token stream.
Configuration and cache composition follow in 8.1g.

### Core 8.1d · Immutable locals, December 17, 2026

[Proof](../../proofs/ThorLocalAccess.lean) · [Kernel examples](../../tests/translation_local_access.lean) ·
[Paired, native and TLS tests](../../tests/test_translation_local_access.py)

**Complete for the local access rule.** `sourceTrace` connects the 8.1b
declaration and 8.1c bindings to the access check for any finite sequence.
`exactPath` characterizes the executable decision. `captured` follows a
protected origin through aliases, projections, copies and branch joins.
`once` and `staticReentry` check group introductions against the supplied
lifetime log. The [scope and assumptions](grammar-audit/README.md#core-81d--immutable-locals-and-borrowed-views)
include a complete account of uses, layouts and external result origins.

The compiler now consumes blanks without granting a writable alias, saves
parallel RHS values before the first store and avoids merging a previous
straight-line pass's final value into an unrelated initializer. Parentheses
preserve local header identity. The two ends of a branch must replace the
same header before old permission facts can be dropped. Type switch arms
cannot unconditionally replace outer bindings. Fixed arrays now freeze
the real inline record before constructing a qualified view. Array components
share a summary, so overwriting one cannot unlock its siblings. This can
conservatively reject reusing the same component after replacement.
The [record-copy workaround](../slice-access.md) ran in all three modes.

Lean 4.37.0 audited 45,595 declarations including 20,100 theorems. Four
generated Rust tables and the Odin guards matched. All 134 kernel cases
passed, including 36 shared with the native compiler. The final Mac runs
passed 176 Rust library tests, 377 distinct compiler-runner tests with
no skips and seven assertion hygiene tests. The 377 include 39 TLS tests.
An earlier optimized test hit an assertion inside Odin. It passed alone,
on both suite reruns and on six further repetitions. Its cause is unknown.
The scope, inventory, floor-preservation and whitespace checks passed.
The release floor gained 16 tests and 46 supporting lemmas. The full
765-test release suite was outside this pass. The 189 broader obligations
remain open. No Windows use.

The ordinary `~/Thor/thor` command uses the tested binary
with PATH unchanged. A temporary project printed `8 4 4` in checked,
assertion-disabled and unchecked release modes. Ordinary builds rejected
both the write through the swapped record and the direct nested write,
identifying the original immutable declaration. Evidence and summary
are in `dist/validation/core81d-qZ1RROrI`.

**Next** · 8.1e covers emitted Odin initialization, types and observable
behavior. The general correspondence to Rust remains 8.1f.

### Core 8.1c · Lexical binding and local type selection, December 17, 2026

[Proof](../../proofs/ThorLocalTyping.lean) · [Kernel regressions](../../tests/translation_local_typing.lean) ·
[Native regressions](../../tests/test_translation_local_typing.py)

**Complete for the [local binding rule](grammar-audit/README.md#core-81c--lexical-binding-and-local-types).**
`fromSource` derives the declaration and the equivalence between its executable
check and the declarative judgment. `fullFile` composes the result over
arbitrary sequences in the 8.1b grammar. Every lexical reference, including
repeated uses and the annotation, selects the nearest binding in the old
frame. Explicit declarations retain their denoted type. Inference uses the
ordered result slots, defaults untyped values, and checks blanks before
omitting them from the new frame. The caller supplies the surrounding
environment, with canonical types and instantiated signatures. Value
legality and the general correspondence with native Rust remain separate.

The production resolver previously gave `1 + 3.0` the left operand's integer
type, treated imaginary literals as integers and could use a shift count
as the result type. Fixed literal promotion in ordinary and specialized
queries and preserved the shifted operand's type. The Lean checks reject
declarations made entirely of blanks. The older body projection also
accepts explicitly typed immutable groups, freezes every named slot and
checks for values hiding scalar type names.

On this Mac, the compiler invoked by `~/Thor/thor` matches the tested
worktree build. From a disposable project the regular shell command, native
resolver and Odin execution agreed on `f64 complex128 quaternion256 int`
in checked, assertion-disabled and unchecked release runs. No PATH change.

Lean 4.37.0 audited 44,776 declarations including 19,684 theorems.
Four Rust tables and the generated Odin guards matched. All 176 Rust
library tests and 118 distinct tests selected by the compiler runner
passed with no skips. The standalone seven-test assertion audit also
passed. The new fixture includes 71 kernel examples plus 25 generated
numeric cases. Source and SDK scope, generated inventory, previous-floor
comparison and whitespace checks passed. The release floor retains the
742 existing tests and adds seven tests and 42 supporting lemmas.
The full 749-test release run and Windows testing were outside this pass.
Local validation logs and summary are in `dist/validation/core81c-g2zbhrx8`.

**Next** · 8.1d covers immutability on direct writes, aliases and
projections. Use the declaration sites and old-frame links above. This
step adds evidence for the local rule and leaves the 189 broader open
obligations unchanged.

### Core 8.1b · Source to local declaration tree, December 17, 2026

[Plan](translation-core.md#81-local-variables) · [Proof](../../proofs/ThorLocalSource.lean) ·
[Regression derivations](../../tests/translation_local_source.lean)

**Complete for the [local declaration grammar](grammar-audit/README.md#core-81b--from-source-to-a-local-variable) on this Mac.** `Written` and `SequenceText` describe
the source forms without requiring the result tree or a depth estimate.
`total` constructs a local declaration at its source boundary.
`completeFile` derives a file with an arbitrary nonempty sequence of those
locals in a named parameterless procedure and independently derived
siblings. `fromBytes` ties names, markers, separators, types and
initializers to physical byte offsets. The exact tree and remainder are
unique for a given token stream and permitted statement terminator.

Fixed a proof limitation for nested interpolation. The last initializer
in `x, y := 0, f"{((((x))))}"` needs six expression levels and formerly
had a proof budget of three. The list now uses the reader's byte allowance
and carries that bound across the actual comma. The executable reader
already handled this case. No production compiler, vet, SDK, cache or
search-limit changes.

Lean 4.37.0 audited 43,932 declarations including 19,316 theorems. The
four generated Rust tables and Odin guards matched. All 103 distinct
targeted tests passed with no skips (64 parser, 10 semantics, 9 coverage,
13 gate and 7 assertion hygiene). The release floor preserves the previous
738 tests and adds four, plus 64 supporting lemmas. The source and SDK
scope checks, generated inventory and parent comparison passed. The grammar
audit checked 117 families with 424 constructors. Lean 4.37.0 and 4.37.1
reproduced all 100 Thor and 16 Odin replay outcomes, including the existing
23 Thor and 10 Odin reader gaps. The full 742-test release run was outside
this check. See `dist/validation/core81b-NHQ87sFC/summary.json`.

This result is scoped to the documented operands and lexical rules.
Additional child syntax needs its own derivation. Native parser refinement
is still 8.1f. The global inventory retains 189 open obligations. No Windows
access or language decision.

Next is 8.1c. Connect the source-derived trees to scope and shadowing,
then prove symbol selection, explicit types and inference.

### Core 8.1a · Local variable grammar, December 17, 2026

[Plan and next steps](translation-core.md#81-local-variables) ·
[Grammar and former counterexample](grammar-audit/README.md)

The Lean file and statement grammars now share `Names`, `Variable` and
`ExprValues`. `LocalBinding` supplies the same rule to procedure bodies,
nested statements and control-flow headers. Explicit and inferred
initializers support both `=` and `>`. Bare typed variables retain their
type. The [positive proof](grammar-audit/Gap.lean) replaces `typedGap`
and covers arbitrary tokens after the semicolon in either tail mode.

Fixed the Lean reader for mixed and multiply scoped groups. Each `~`
belongs to the preceding binder, including across comments. The model
rejects marks on discards, typed declarations and file variables. Scoped
edits keep source order before the immutable edit. No production compiler,
vet, SDK or search-limit changes. The 189 open inventory obligations remain.

The release floor adds the declaration derivations and native packet
comparisons, preserving all 736 earlier tests. The grammar inventory lists
101 inductive families and 377 constructors.

**Complete for the 8.1a grammar goal on this Mac.** Lean 4.37.0 audited
43,492 declarations including 19,148 theorems. The four generated Rust
tables and Odin guards matched. All 99 distinct tests passed across the
parser (60), semantics (10), coverage and release gate (22) and assertion
hygiene (7). An additional 105 syntax cases matched native parser packets
and positions. The 100 Thor inputs and 16 Odin replays reproduced the
earlier baseline on Lean 4.37.0 and 4.37.1, including 23 Thor and 10 Odin
reader gaps. The source and SDK scope check, generated inventory and
parent floor comparison passed. The full 738-test release run was outside
this check. See `dist/validation/core81a-xMIoGETi/summary.json`.

The 8.1b checkpoint above covers the next source derivation.

### Core 7 replay selection, December 17, 2026

The [release gate](translation-gate.md) now requires every named replay in
the proof inventory. The 724 earlier tests remain. Eleven additional
replays cover 16 obligations across checked functions, indexing and syntax
cache reuse. One new selection regression brings the floor to 736 tests,
including all 142 distinct replays. The source review includes the three
additional test modules. The development-only Core selection is unchanged.

On the Mac all 11 added replays, 22 gate and coverage tests, and seven
assertion hygiene tests passed. The source scope check, parent comparison
against the saved 724-test floor and full discovery passed. See
`dist/validation/core7-replays-MlWDcG2A/summary.json`. The 736-test run
and GitHub workflow remain unexecuted. No compiler or proof changes.

### Core 7, December 17, 2026

**Core 7 complete for the declared typed domain on this Mac.**
The [release check](translation-gate.md) and [rule table](translation-status.md)
separate the typed theorem, a checked artifact and an unsupported translation.
The scope is unchanged. There are 94 rules, 323 cases, 19 assumptions and
626 obligations, of which 437 have a scoped model and theorem and 189 remain
open. No production compiler, vet, cache or search-limit changes.

- The portable release, patch release and installer refresh now wait for
  verification. A fresh run compares individual identities and proof links,
  the reviewed sources, the parent floor if present, generated decisions,
  native tests, two kinds of linked replay and paired build timings.
  A successful report is written only after rechecking the inputs.
- Lean 4.37.0 (CI version) and 4.37.1 audited 43,473 declarations
  including 19,146 theorems. All four generated Rust tables and the
  generated Odin guards matched. All 405 compiler comparisons on 4.37.0
  agreed with Lean across verdicts, ownership, cleanup, composition and workers.
- All 89 distinct targeted tests and seven assertion hygiene tests passed.
  The release theorem statements compiled under Lean 4.37.0 and 4.37.1.
  Tests deliberately lose proofs and rule links, swap projects, omit tests,
  change a compiler identity, regress one timing cell and change the
  inventory during a run. The [generated challenges](translation-challenge.md)
  ran with checked, assertion-disabled and unchecked builds.
- Both fresh linked output and newly generated saved certificates matched
  all 52 individual baselines. The same 15 of 30 examples and 2 of 22
  local projects verified. The other 35 were unsupported in both runs.
  No mismatch, error or timeout. These are linked project results under
  their own assumptions, separate from the typed production grammar.
- Twelve alternating pairs per workload and cache state against the saved
  pre-Core-5 driver, with the same working tree and SDK for both drivers.
  Median paired overheads for cold and warm ordinary builds were +1.29%
  and −1.16% for `comptime_modes`, +0.15% and −0.76% for `parallel`, and
  +0.19% and +1.23% for `scoped_owners`. All six were within 5%.
  The normal shell resolved `~/Thor/thor`, whose driver matched the
  tested binary. It built and ran `examples/parallel`.
- The reference inventory, source scope, workflow syntax and local links
  passed. Local evidence is in `dist/validation/typed-core7-I1pM9yGd/`.
  The complete 724-test release selection and GitHub job were not run
  here. No release was created. No Windows access.

**Next decision.** Retain the typed guarantee and expand the connection
to real bindings and expressions incrementally. Core 8 remains a separate
decision about proving the entire source-to-output path. See the
[tradeoff](translation-gate.md#decision-after-core-7).

### Core 6, December 17, 2026

**Core 6 complete on this Mac for the declared finite domains.** The [challenge definitions](translation-challenge.md)
record the independent expectations and exact finite domains. These checks
add regression evidence. The 189 open obligations retain their prior status.

- The final run matched 256 native cases in each of three modes with
  a direct Python calculation. Lean compared both machines with independent
  expectations across those modes, 384 allocation refusals and 64 panics.
  All 1,664 changed typed programs were distinguished.
- The 32 production programs checked generated Odin, saved control evidence,
  a native result and kernel replay across cache histories. All 128 altered
  images were rejected. Corrected a test assumption that every revision
  must miss the cache. Edits outside `#run` may reuse a valid result.
- Fixed map validation in the optional verifier. Require integer v1 metadata,
  the declared local map inventory and exact native source coordinates.
  The ordinary `thor` command on a cached project rejected incompatible
  versions, a leftover map and a reference to the wrong identical space.
  Restoring the originals returned `verified`.
- The kernel audit passed across 43,473 declarations including 19,146
  theorems. Rust tables, generated Odin checks, the reference inventory,
  semantic coverage and assertion hygiene passed. All 72 distinct targeted
  tests and seven assertion hygiene tests passed. Both expanded suites
  completed without skips. Local logs and the combined test list are in
  `dist/validation/typed-core6-c99dffw_/summary.json` and adjacent files.
  No Windows access. Next is Core 7, the release checks.

### Core 5, December 17, 2026

**Core 5 complete for the declared production grammar on this Mac.** The [production checker](translation-production.md)
connects the typed Core 4 model to delivered Odin for the
[listed fragments](translation-extensions.md#typed-production-replay).
`ThorProduction.refinement` checks a proposed typed program against a
source unit. `ThorProduction.sound` ties each accepted region to the exact
file image and control records. The grammar and external contracts limit
that result. The 189 open obligations remain open.

- Added `thor verify-translation . --typed --certificate DIR --json`.
  Kernel replay and the Odin check are opt-in. An unsupported source,
  incorrect delivery, malformed input or resource stop earns no theorem.
  A cold build, a real cache hit and uncached emission agreed. A stale
  target with recomputed digests was rejected.
- Corrected private prefix selection on repeated collisions, import selection
  for forced and generic calls, and runtime dependency review for packages
  named like Lean imports. The command help points to the tested toolchain.
- Recovered the interrupted run's two failures in the ownership and
  whole-package suites. Both came from the reader splitting an f-string
  the shared scanner delivers as one token. Both now pass. Regressions
  check capture offsets, names, extra arguments, formatting and cleanup.
  The earlier inventory checks overlapping review updates also pass.
- Rebuilt the ordinary Mac command and ran the native example with checked,
  assertions-disabled and unchecked release settings. The ordinary command
  also replayed the corrected f-string and returned `verified` on a
  cached production example with an unchanged native driver.
- The 4,096-element case with a from-end read and the largest signed
  word passed. A 4,097-element case transpiles and reports `unsupported`.
  The kernel audit passed across 43,473 declarations including 19,146
  theorems. Generated Rust tables, Odin guards, structured buffers,
  semantic coverage, language reference and assertion hygiene passed.
- The combined Stage 5 runs now have passing results for 266 distinct
  tests, including 95 run after resuming. This is targeted validation,
  not a new run of the entire repository. Local evidence including the
  superseded failures is in `dist/validation/typed-core5-2pcxebky/summary.json`
  and adjacent logs. No Windows access. Next is Core 6.

### Core 4, December 17, 2026

**Core 4 complete for the declared typed domain, local Mac.** The [rule and case inventory](translation-extensions.md)
covers all 94 rules and all 600 links across 323 cases. The 189 open
obligations retain their original status. No Windows work.

- The inventory separates 51 typed projections, 23 static checks, eight
  standalone fragments and four rules each for inputs, delivery and
  companion commands. These are review categories, not percentages of
  language behavior verified. The original 626 obligations are unchanged.
  The source inventory now pins 621 files. The 29 new named results are
  supporting lemmas.

- `ThorExtension.bridge` checks structural lowering against source expansion,
  `coverage` includes invalid units and `correct` establishes the Core 1
  contract. Static refusals preserve category and site. Dispatch checks
  losing candidates. Worker results cover all complete modeled schedules.
- Added unconditional panic and fixed a model error that reinterpreted
  wide unsigned field results as signed words. Both mixed extensions and
  wide fields passed through the ordinary Mac command under checked,
  assertions-disabled and unchecked release settings. The production
  compiler and vet were unchanged.
- The regression suite includes 104 Lean checks and independent matrices
  of 192 phase requests and 640 worker configurations. The policy theorem
  compares demand-first rules with the mode-first selector. A selected
  compile-time trap cannot silently turn into runtime work.
- The kernel audit passed for 43,076 declarations including 19,033 theorems.
  The four Rust tables, generated Odin guards, structured buffer proofs,
  language reference, all 278 operation inventory links, seven standalone
  assertion checks and the SDK scope scan passed.
- All 256 distinct maintained tests passed without skips in the targeted
  extension, static, runtime, dispatch, phase, library, call, indexing,
  typed interpreter and inventory suites. Reports are in
  `dist/validation/typed-core4-otf_ryhv/`.

**Handoff to Core 5.** Connect the [resolved rules](translation-extensions.md)
to production plans. Start with a resolved call inside a scoped helper
result, including an unchanged native region. Check actual declaration
identity, operand capture, helpers, exits and output bytes on cold and
cache-hit paths. Require evidence that the extracted inputs, static gates
and helper data correspond to that exact translation. Keep unsupported
sites distinct from disagreements and retain the original open obligations
until those connections are proved.

### Core 3, December 17, 2026

**Core 3 complete, local Mac.** See [the supported operations](translation-flow.md)
for grammar, policy assumptions, validation and proof scope. No Windows work.

- [`Flow.correct`](../../proofs/ThorTypedPaths.lean) establishes translation
  availability, interface and behavior preservation for typed regions. The
  stronger `everyJoin` result relates full cursors, including pending exits,
  caller environments, handlers, heap generations and effect histories.
  `runsForever` proves a loop can emit one cleanup event on every iteration
  indefinitely. There is no test bound in the theorem.
- [`Contexts.replace`](../../proofs/ThorTypedContexts.lean) composes
  expression rewrites on either side. [`Flow.Patch.preserves`](../../proofs/ThorTypedOccurrence.lean)
  permits independent edits of identical occurrences, including in
  repeated loop bodies, registered handlers and call continuations.
- Fixed a shared model error. Reborrowing a saved slice could use the
  entire backing array. [`Storage.savedRange`](../../proofs/ThorTypedStorage.lean)
  now proves the interval is preserved and write permission cannot increase.
  Separate expected-value tests check offset, length, permissions, expired
  generations, allocation refusal and the two forms of transfer.
- Added 102 Lean checks, kernel examples, four well-typed incorrect targets
  and independent oracles for 625 simultaneous assignments and 64 callee
  and cleanup combinations. All 256 valid assignment combinations and the
  loop, return and cleanup fixture passed through the ordinary Mac `thor`
  command with checks on, assertions disabled and unchecked release flags.
- The review pins 616 files. The 58 new named lemmas are supporting
  evidence. Counts remain 94 rules, 323 case contracts, 626 obligations and
  189 open. No production compiler, vet or build flags changed.
- The kernel audit passed for 42,210 declarations including 18,557 theorems.
  All four generated Rust tables, Odin guards and structured buffer checks
  passed. All 95 distinct maintained tests passed without skips across
  operations, typed expressions, evaluation, the indexing pilot, boundary,
  scope, coverage, semantics and assertion hygiene. All seven standalone
  assertion checks, the language reference and the SDK scope scan passed.
  Reports are in `dist/validation/typed-core3-pho_6lgb/`.

**Original handoff to Core 4.** Map rules and cases onto the operations, starting with
`eval-order`, `eval-choice`, `eval-exit`, `eval-defer`, `eval-trap` and the
storage rules. Identify the cases that need more operations before granting
coverage. Preserve the current distinctions between 59 core, 19 static,
8 input, 4 delivery and 4 companion rules.

### Core 2, December 17, 2026

**Core 2 complete, local Mac.** See the
[typed expression domain](translation-typed.md) for the grammar, effective
modes, proof dependencies, tests and limits. No Windows work.

- `ThorTyped` fixes identity, layout, permissions, effect budgets, arguments,
  live storage and complete observations. `ThorTypedSource` and `ThorTypedOdin`
  give the six expression and indexing pilot forms independent syntax,
  static judgments and interpreters.
- [ThorTyped.correct](../../proofs/ThorTypedBridge.lean) proves translation
  availability for all well-typed source expressions in this fragment.
  `rejection` handles invalid input. `inhabited` constructs a permitted
  caller for every well-formed interface. `ThorTyped.Results.both` excludes
  internal type errors and checks normal and early result types.
- Added 106 executable Lean checks, a stream prefix proof, five kernel
  counterexamples and 524 input cases for each interpreter against an
  independent oracle. The mixed native program passed in checked,
  assertion-disabled and unchecked release modes through the ordinary
  `thor` command. The scope, language reference and assertion hygiene checks
  passed. The full audit checked 40,634 declarations including 17,627
  theorems. All four generated Rust tables and the Odin guards matched.
- All 91 distinct maintained tests passed without skips across typed
  expressions, evaluation, the indexing pilot, boundary, scope, coverage,
  semantics and assertion hygiene. All seven standalone assertion hygiene
  checks passed too, including the extra historical Python reference case.
  Local logs and JSON reports for the focused suites are in
  `dist/validation/typed-core2-nj45nc5m/`. The review now pins 606 files.
- All 30 new named lemmas are supporting results. The inventory still has
  94 rules and 626 obligations with 189 open. The production emitter,
  compiler and vet are unchanged. No new native guarantee is claimed.

**Original handoff to Core 3.** Start with replacement of related actions in typed
expression contexts. Extend to multiple stores, control flow, allocation,
transfer and unwinding while preserving every observable prefix. Keep the
frontend audit paused as specified in the roadmap.

### Core 1, December 17, 2026

**Core 1 complete, local Mac.** Saved the [revised roadmap](translation-core.md)
and [formal boundary](translation-boundary.md). Universal frontend work
is paused at the audit below. The kernel audit passed with 38,779 declarations
and 16,642 theorems. All 116 grammar audit results reproduced, including
the known missing derivations. The 189 open language obligations remain open.

- [ThorBoundary](../../proofs/ThorBoundary.lean) separates availability,
  refinement, static rejection and soundness for arbitrary certificates.
  It composes translations and instantiates the contract for six existing
  expression constructors. No new production language obligation is closed.
- The inventory links all 94 rules and 626 scoped obligations to 323 cases
  and 19 reviewed assumptions. The boundary checker also accounts for all
  22 node and 24 packet fields. Pin the review scripts separately from
  translation evidence. See the [review procedure](translation-review.md).
- The packet comparison now preserves non-default by-pointer, subtype,
  type-assertion and partial-statement flags. The direct indexing reader
  declines additional metadata outside its model instead of dropping it.
  No change to the native compiler, vet, PATH or existing search limits.
- All **124 distinct maintained tests** selected across translation boundary,
  parser, indexing pilot, semantics, coverage, scope and assertion hygiene
  passed without skips. The seven standalone hygiene checks also passed.
  The language reference and scope review matched the local pinned SDK
  (107,004 implementation sites in 348 files). The broader inventory now
  reviews 600 files, including proof and audit inputs. No remote tests.
- Negative checks include empty target behavior, changed interfaces and
  call domains, reordered or doubled effects, a bad configuration choice,
  a wrong interval endpoint, unexpected failure or divergence, missing
  diagnostics, an always-declining checker and removed review assumptions.

**Original handoff to Core 2.** Define the shared typed Thor and Odin representations
and their independent execution rules. Start with the indexing and expression
models. Replace the worked example's unit configuration and interface with
real type, placement, caller and mode judgments. Do not require 1.6g or a
per-program checker to succeed as a premise of the typed source domain.

### 1.6g completeness audit, December 17, 2026

**Open.** See the [audit, evidence and G1–G8 exit gates](grammar-audit/README.md).
The g5 proof checkpoint remains intact. This review changed documentation
and added standalone audit artifacts only. No compiler, vet, search limit,
PATH or production Lean changes. Local Mac only.

- A clean replay matched the recorded results for 100 accepted Thor inputs
  and 16 of those in Odin mode. The model read and matched 77 Thor and
  six Odin projections. The remaining 23 and ten failed at file derivation
  after a successful scan. The two counts overlap.
- [Gap.lean](grammar-audit/Gap.lean) proves a different issue. The model
  reads a typed local but the current statement grammar cannot derive it
  at any depth. A parser match alone cannot close a proof obligation.
- The [inventory](grammar-audit/inventory.json) maps 178 native procedures,
  71 explicit visitor variants and 100 Lean inductive families by area.
  It indexes 374 constructors checked against the Lean environment.
  These are review units, not counts of open obligations.
- **Recommended next step pending approval.** Define the independent
  source and observation target in G1, including the omitted parameter,
  subtype and type-assertion flags. For G2 reuse the file-binding relation
  in statement contexts and prove a family of declarations through file
  assembly. Preserve local-only restrictions. Replace the temporary gap
  witness with a positive theorem when it is fixed. Re-estimate then.
  The provisional 23–50 engineer-weeks covers 1.6g alone.

### 1.6g continuation, procedures, default arguments and dialects, December 17, 2026

**Open, local Mac only.** Recovered the interrupted procedure derivations
and completed the next set of grammar and dialect proofs. The changes
are in the Lean parser model, grammar, tests and inventory. The native
compiler, vet, search limits, PATH and Windows PC are unchanged.

1. `Calling`, `Conditions`, `Tagged` and `Procedure` compose standard
   and quoted signatures, `where` expressions, result and bounds tags,
   prototypes and bodies. `labelsExact` and `tagsExact` characterize
   the tag reader in both directions. `Phrase.composed` connects these
   rules to declaration lists. A Lean witness combines all three
   signature modifiers and a body. Conflicting bounds tags fail.
2. Corrected model discrepancies found by comparing against the
   production parser. The first pass disagreed on 22 of 120 accepted
   declarations, then 25 of 72 mixed initializers and 32 of 72 ordinary
   file variables. The corrected reader matches all three sets and a
   separate 92 cases. The checked-in matrices compare 72 procedure and
   declaration cases, 49 defaults and conversions, and 40 expressions
   in eight contexts. These sets overlap. They test syntax and packet
   layout, without assuming that every example is well typed.
3. `ExplicitType` admits a full type derivation when a cast or assertion
   cannot use the short type parser. File variables use the same nested
   expression readers as local bindings. `variableRead` covers inferred,
   typed and uninitialized bindings with grouped names. Tests check
   the distinct edits for file and parameter `:>`, default locations,
   condition lists and flags, including six deliberately incorrect packets.
4. `commonExact` and `fileCommon` derive the model's common dialect
   criterion from individual declarations, including nested nodes.
   Documentation, parent indices, and automatically attached foreign
   conventions preserve this classification. `sharedFileFromSource`
   uses one lexical derivation and derives the absence of edits and
   the position evidence for that subset. The two-declaration Odin
   witness supplies neither a successful file read nor a packet check.

**Final local validation.** All 250 distinct targeted tests passed,
including all 241 from g4 and nine additions. The 57 parser tests include
all 32 bundled source files, kernel proofs for casts and type assertions
with a complete map type, and negative cases for eleven nested
nonshared forms. The other groups cover 148 frontend tests, 44 inventory,
scope and assertion checks, and a native configuration test. Rebuilt
the proof dependencies and reran the cache and unified groups after
their freshness checks detected stale modules. The clean Lean audit
checked 38,711 declarations including 16,620 theorems. The four generated
Rust tables, Odin guards and structured buffer checks passed. The
inventory lists 94 rules and 889 linked tests. There are still 189 open
obligations across the roadmap. This work strengthens an existing
scoped theorem.

The ordinary command resolved to `~/Thor/thor` and
`thor check .` passed in `examples/demo`. A temporary project added a
file-level procedure value, immutable binding, generic `where` condition
and inferred default to the g4 smoke program. Its explicit checks
passed and it printed 18 in checked, assertions-disabled and unchecked
release modes. The evidence index at
`dist/validation/frontend-grammar/g5-passing.json` records test names,
logs, input hashes, audit results and shell checks.

**Next in 1.6g.** Extend the inductive expression grammar through rich
nested type operands and callback-valued defaults in all positions.
Discharge local reader depth and lookahead premises, and derive
the remaining token gaps, edit positions and partition witnesses from
source validity. See the [proof boundary](translation-model.md#from-a-file-partition-to-a-packet).
The later typed and native correspondence work stays in 1.6h–j.

### 1.6g continuation, file grammar and positions, December 17, 2026

**Open, local Mac only.** The recovered work and this pass extend
`proofs/ThorFrontGrammar.lean`, `proofs/ThorFrontParse.lean` and
`tests/test_translation_parser.py`. See the [file composition
proof](translation-model.md#from-a-file-partition-to-a-packet).
No production compiler, vet, search limit or PATH changes in this pass.

1. Aggregate types, fields, unions, literals, type parameters, signatures,
   callbacks and nested procedure bodies now have composable grammar
   rules. Nested bodies take their implicit-result mode from their own
   signature. Diverging procedure types can end at `-> !` without stealing
   the next declaration or a following body.
2. Added contextual operators, method calls, type assertions, casts,
   propagation, directives, interpolation, comprehensions, initialized
   guards, loop clauses, `do` and statement and value switches. The tests
   include 36 aggregate and procedure comparisons and 57 contextual
   comparisons with native output. The term, interpolation and control
   proofs cover subsets of the wider executable comparison.
3. `scanExact`, `headersExact`, `prepareExact` and `interpolationExact`
   now work in both directions. `positionsExact` accounts for comment
   spans, `do` and the five binding and parameter marker lists. Tests
   change byte endpoints, remove separators, select the wrong enclosing
   field and attach markers to the wrong parameter.
4. `entriesExact`, `selectionExact` and `detailedExact` decompose the
   model reader relative to its individual `topLevel` calls.
   `fileFromPieces` uses independent syntax evidence instead. A finite
   grammar derivation per nonempty source piece suffices to derive the
   outer declaration depth and count budgets. Tests use two different
   witness depths, nested sibling declarations, a zero-consumption
   rejection, reordered and missing entries, and both dialects.
5. Added `TypeSuffix` and `BitMembers` and extended `Ty` for qualified
   applications, matrices and layout, sets, bit sets and bit fields.
   Six further native comparisons include nested types and a generic
   return. A mutation swaps the two operands of a matrix while preserving
   its role labels. The proof rejects the changed child order.

**Final local validation.** All 241 distinct targeted tests passed.
This includes all 232 from `g3-passing.json` and nine additions. The 48
parser tests include comparisons of the projected packet and secondary
positions for all 32 bundled Thor files. There were 148 related frontend
tests, 44 inventory, scope and assertion tests and a separate native
configuration test. The clean Lean audit checked 38,481 declarations
including 16,520 theorems. All four generated Rust tables, the Odin
guards and the structured buffer checks passed. The rule inventory
has 94 rules and 880 linked tests. The 189 open obligations across the
roadmap are unchanged. This pass extended an existing scoped obligation.

The ordinary command resolved to `~/Thor/thor` and
`thor check .` passed in `examples/demo`. A temporary project combining
a diverging callback type, a generic record, a matrix, a bit field,
an anonymous `fn` and a counted loop printed 18 in checked,
assertions-disabled and unchecked release modes. The evidence index
`dist/validation/frontend-grammar/g4-passing.json` records log names,
input hashes, kernel results and shell checks.

**Next in 1.6g.** Start with `signatureWith`, `procedureTags` and
`readValue`. In particular a leading quoted convention, a `where`
condition and trailing result flags are executable cases that still
need composable source rules. Connect the narrower expression type
reader to complete type derivations, and cover rich defaults and
general declaration forms. Derive inner reader bounds and dialect
eligibility from independent syntax. Finally establish that every valid
file admits a partition, preparation and position witnesses. Do not
substitute the `LocalRead` converse or a finite replay for that argument.
Typed and native correspondence remain in 1.6h–j.

### 1.6g continuation, December 17, 2026

**Open.** This pass ran locally on the Mac. The production parser had
been appending every file tag twice. It now clears the preliminary list
after file selection and collects each occurrence once. The regression
keeps repeated identical directives at distinct CRLF byte offsets. The
Lean reader also now rejects a bare type on the second iteration
variable, matching the native diagnostic. For a typed index, write
`for value, (index: int) in xs`. A bare type is legal on the value
in a numeric range.

**What Lean proves.** In [ThorFrontGrammar](../../proofs/ThorFrontGrammar.lean),
`Headers` and `headerSpan` connect file selection and visibility to the
byte offset used by `activeSource` and `inactiveSource`. For selected
files, the proof composes the scanner and token grouping with the file
grammar, including the common Odin dialect check. The new rules derive
nested expressions, calls, ordinary operators, index and slice forms,
single-result value switches, assignments, local bindings, explicit and
implicit returns, deferred commands, braced conditionals, conditional
loops, one- and two-variable iteration and ordinary statement switches.
Typed procedure signatures, grouped parameters, defaults, multiple
results, attributes and multi-entry regions compose with these bodies.
The proof requires derivations of the syntax, with token lookahead and
depth bounds. See the [exact scope](translation-model.md#the-inductive-file-grammar).

**Evidence.** The parser comparison now includes interpolation pieces,
dynamic format fields, switch arm spans and comprehension metadata.
The 91 generated declarations include 24 combinations of loop headers
and switch bodies. Tests construct derivations independently, compare
the resulting packet with native output, alter expected metadata and
check rejection. All 32 bundled Thor files matched the expanded packet
comparison. The ordinary shell resolves `thor` to
`~/Thor/thor`. A fresh project with repeated tags, an
inactive file, a typed numeric range, collection iteration and a switch
printed 21 in checked, assertions-disabled and unchecked release modes.
Removing the index parentheses failed at the index in the same project.
`thor check .` also passed in `examples/demo`.

**Final local validation.** All 232 distinct targeted tests passed,
including 39 parser tests, 148 related frontend tests, 44 inventory,
scope and assertion tests and one additional native configuration test.
The clean Lean audit checked 37,536 declarations including 16,162
theorems. All four generated Rust tables and the generated Odin guards
matched. The scoped inventory still has 189 open obligations across
the full roadmap. The local evidence index is
`dist/validation/frontend-grammar/g3-passing.json`. The latest
`test_formal_matrix` run uses the expanded 91-case matrix.

**Remaining work in 1.6g, in dependency order**

1. Extend `Ty`, `Head`, `Post` and `Initializer` together. A type can
   contain a length expression, and a literal can contain types and
   nested literals. Start with aggregate fields, type definitions and
   positional or keyed literals. Include nested procedure types and
   procedure literals with their own bodies.
2. Cover the remaining contextual cases, including membership,
   `or_else`, directives, interpolation, comprehensions, initializers
   and post statements in loops, and type and compile-time switches.
   Prove the additional source ranges and metadata for these forms.
3. Establish that every valid file in each dialect satisfies the
   lexical, syntax, separator, resource and eligibility premises.
   `activeSource` alone does not produce those witnesses. Keep validity
   independent of successful reader execution. The separate typed and
   native implementation obligations remain in 1.6h–j.

### 1.6g continuation, typed procedures, December 16, 2026

**1.6g remains open.** Work stayed on this Mac. The new entry point is
`ThorFrontGrammar.sourceGrammar`. It combines byte-counted file headers,
lexical derivations, operator grouping, line continuations and declaration
rules. The operator and continuation proofs work both ways on all token
lists. The header proof establishes the offset for complete leading
`#+` lines, leaving their configuration meaning to the package reader.

- `formalRead`, `procedureRead` and `returnBlock` handle any positive
  number of individually named parameters with plain type names, a
  single plain result type and one explicit scalar return or implicit
  scalar `fn` result. The suffix and optional semicolon are checked.
- `entryRead` composes declarations with a simple attribute, a literal
  `when … do`, a named foreign import and a single-entry foreign block.
  The tests include a bodyless prototype inside a foreign block.
- In 49 signature/body variants and 18 follow-up cases the final Lean
  projection agreed with native packets. Model fixes include the newline
  boundary after contiguous `---`, standalone and implemented `-> !`
  signatures, raw calling conventions, result and bounds tags, directives
  inside `where`, and disabling implicit returns for a resultless `fn`.
  The projection now requires both flags for `#optional_allocator_error`.
  Deliberate changes to flags, roles, names and source spans must fail.

A permanent 67-case matrix adds 18 combinations of parameter counts,
return forms, terminators and following declarations to the 49 original
variants. The clean Lean audit checked 36,679 declarations including
15,870 theorems. The four generated Rust tables, generated Odin guards
and structured buffer proofs passed. All 32 bundled files still match.
The inventory covers 94 rules and 866 linked tests. It still counts 189
open obligations across the full roadmap. No search limit changed.

**Validation on this Mac.** All 226 distinct targeted tests passed. This
includes 34 parser tests, 96 frame, cache, unified, graph, dispatch and
body tests, 52 input, package, frontend and structure tests, and 44 scope,
coverage, assertion and semantics tests. The logs and per-test index are in
`dist/validation/frontend-grammar/g2-*.log` and `g2-passing.json`.
The clean proof run is in `g2-kernel.log`.

The ordinary shell command resolved to `~/Thor/thor` and
passed `thor check .` in `examples/demo`. This work changes proofs and
validation, leaving the compiler, vet and PATH unchanged.

**Next within 1.6g.** Generalize the expression and statement derivations
beyond scalar returns to calls, operators, local bindings, multi-statement
blocks and control flow. Extend type and entry rules to grouped, unnamed,
generic and defaulted fields, several results, general attributes and
multi-entry conditional and foreign blocks. Derive file and dialect
eligibility and close the remaining metadata gaps for selection tags,
interpolation format parts and switch payloads. Specialized readers still
have narrower syntax. Keep 1.6h–j separate.

### Release step 1.6g, source coverage, December 16, 2026

**1.6g remains open.** The 1.6g work here ran on this Mac. The last
interrupted comparison had 21 matching files, four differences and seven
stops. After rebuilding the production parser, all 32 bundled Thor files
match the projected packets, including 16,492 syntax rows. The comparison
starts at source bytes and checks roles, groups, feature order, mutable
rows, comprehension parts, declaration separators, edits and additional
field, layout and lifetime metadata. It fails on an unsupported file.
The original five whole-file kernel reductions remain in the suite.

- Added number and interpolation rules, procedure literals, compound and
  generic types, local declarations, set and comprehension wrappers,
  compile-time and value switches, layout and bounds directives, optional
  semicolons before ternary colons, field tags and comment boundaries.
- The independent model missed three `using` aliases in `switch-results`.
  Promoted members of a direct record parameter now target the owner slot.
  A second discrepancy was specific to Odin. Its parser omits declaration
  separators even on common syntax. Mixed-source regression tests cover
  that distinction.
- The active discovery path, declaration reader and condition reader now
  share the packet scanner. The new proofs cover active header tokens,
  escape counting, consuming an interpolation without consuming the suffix,
  assembling sequences of declarations, dialect projection and parent order
  for every constructed syntax tree. See the [model review](translation-model.md).
- The Python structure reader still gave the blank in an unnamed result
  a one-byte span. The current parser gives it a zero-width position at the
  type start. The SDK demo replay failed at line 1956 until this was fixed.
  Regressions require distinct name and type spans, including one-byte types.

**1.6g restart checkpoint.** `ThorFrontGrammar.source` now discharges the
scanner and declaration-read premises for imports, grouped scalar constants,
nullary procedure signatures and empty procedures with nested directives.
`ThorInput.packetScan` unifies the old assignment, package, range and scalar
call scanners with the packet scanner. `lexicalTotal` handles comments,
quotes, escapes, numbers and interpolation under the model's lexical rules.

The 1,200-row limit on the **test comparison** is gone. The old observer
rebuilt the frame table per identifier. Reusing it and filtering by name
allowed the full demo to run and exposed six differences, five involving
`SEASON` and one involving `UNREACHED`. The default-configuration comparison
now excludes inactive declarations and stops on unresolved binding guards.
All 32 files match the projected names, scopes and edges. No compiler
search limit changed.

The projection also covers calling conventions, selected import members,
wildcards and member positions. Forced Odin mode rejects Thor import
extensions. The comparison includes 718 comments, 33 immutable bindings,
9 scoped bindings, 10 parameter markers and one `do` across the examples.

**Validation on this Mac.** 210 distinct tests passed. This includes 28
parser tests, 37 input/package/frontend tests, 96 frame, cache, unified,
graph, dispatch and body tests, 15 structure tests and 34 coverage, scope
and assertion checks. The Lean audit checked 36,294 declarations including
15,687 theorems. All four Rust tables and the generated Odin guards matched.
The SDK inventory and assertion checks passed. The ordinary shell command
resolved to `~/Thor/thor` and passed `thor check .` in
`examples/demo`. The compiler and vet executable did not change in this pass.
The proof and test logs are in `dist/validation/frontend-grammar/`. See
`g-passing.json` for the successful runs and `g-finished-kernel.log` for the
final audit. The registry still has 189 open obligations across all stages.

### Release step 1.6, unified frontend correspondence, December 16, 2026

**Step 1 is still open.** Parts 1.6a–f of the
[release roadmap](translation-release.md#closing-step-1) have scoped
proofs. Part 1.6g is underway. The
[model review](translation-model.md#what-the-combined-frontend-proof-establishes)
lists the assumptions. All new work and validation ran on this Mac.
Evidence is under `dist/validation/frontend-unified/`.

- `ThorFrontClosure` characterizes traversal success for a constructed
  world. Successful traversal produces precisely the reachable keys.
  `ThorFrontProject` derives active declaration slots, queries every
  modeled identifier, polymorphic name and selector, and includes misses.
- `ThorFrontUnified` joins lexical uses and typed traces, including uses
  in lifted defaults. `ThorFrontHistory` proves the answers independent
  of modeled cache history starting empty. `ThorFrontCanonical` computes
  the unique acceptable report without receiving a compiler report.
  `ThorFrontOrigin` traces every recorded reference in a reached body
  to a registered declaration slot. Changing a use of `y` to its sibling
  `x` in both the name trace and the typed result fails validation.
- The projected parser now handles more signatures, aggregates, callback
  defaults, control headers, typed iteration, switch arms and deferred
  blocks. Corrected conditional registration, lifted body ordering,
  declaration-only intrinsic exports, pre-package tag offsets and comment
  group placement. These changes concern the independent reader.
- Fixed a production bug. An unnamed parameter in `proc(int)` could
  falsely count as a use of an in-scope `i`. In `proc(Δ)` it could split a
  UTF-8 character and abort the build (`beforeunit.log`, `unicode-before.log`).
  Implicit names now consume zero bytes. Rust ignores anonymous slots
  even in older packets.
- Compared the independent report to actual cold, repeated and reloaded
  observations for 112 positive inputs from 95 composition methods
  (149 source inputs before runtime imports). All matched before and after the
  scanner change (`projects.log`, `expanded-projects.log`).
  The sweep used effective source bytes. Separate tests check overlays
  against the original disk contents. Direct and batched lookups agreed
  across 98 individual files, 31,350 identifiers and 78,398 observations.
  All 15 emitted Odin files matched the prior Rust executable on the
  fixture, `parallel` and `demo`, using the same frontend (`compare.log`).
- Started 1.6g. `ThorFrontLex` checks UTF-8 names and literal boundaries,
  escaped delimiters, scalar counts for runes, raw and triple-quoted
  literals. It proves byte spelling of emitted non-semicolon tokens,
  round-trip encoding of accepted non-ASCII names and the interval lookup
  used for name character classes. The earlier typed package reader
  still needs these capabilities. The table comes from the current SDK.
- The installed Odin tokenizer and the executable Lean table agreed on
  identifier classes for every code point from U+0000 through U+10FFFF
  (`docscan.log`). `Correspondence.test_identifier_alphabet` repeats the
  check. See `tools/translation_alphabet.py` to review a changed SDK.
- Applied the packet scanner and `ThorFrontParse.derive` to all 32 bundled
  `.thor` files. Before the scanner change six stopped in the scanner,
  23 in the grammar and three produced complete packets (`examples.log`).
  At that checkpoint all 32 scanned and five packets matched native output and per-file
  observations (`expanded.log`, `docscan.log`). These are
  `examples/imports/{demo,selected}.thor`, `examples/demo/guide/guide.thor`,
  `examples/no_alloc_io/demo.thor` and `examples/string-repetition/main.thor`.
  `Correspondence.test_documented_packets` compares all files the reader
  admits and guards against losing those five. This is isolated packet
  evidence. It does not verify the projects or their dependencies.
  The other 27 files then stopped at or within a declaration (`admission.lean`).
  Scanner success does not establish correct tokenization on those files.
- The full Lean audit checked 35,467 declarations including 15,359
  theorems. All four generated Rust tables, generated Odin guards and
  structured buffer checks passed (`kernel.log`). The semantics and
  translation scope checks passed. Across the entire inventory 437 of
  626 scoped obligations have theorem links, with 189 still open.
- 176 Rust library tests and 328 distinct Python regression tests passed,
  including 25 combined frontend cases and 16 parser tests (`unit.log`,
  `passed.json`, `project-tests.log`, `packet-tests.log`). These include
  deliberate mismatches, assertion hygiene and coverage checks.
- Updated the normal `~/Thor/thor` command's Rust binary
  and matching parser source, preserving local edits and PATH. All 30
  bundled example directories passed `thor check .` (`shell-examples.log`).
  The UTF-8 callback built and ran with checks, with assertions disabled,
  and with unchecked release options. An unrelated procedure named `i`
  is now correctly reported unused. Separately, vet reports the simple
  fixture safe and the UTF-8 callback fixture undetermined because it lacks
  a verified callback contract (`shell.log`).

**Next obligations.** Continue 1.6g with numeric forms and interpolation.
First distinguish `0.25` in `big_comptime` and `.33333` in `native_run`
from selectors and range operators. Check literal kind, extent and
operator precedence against native output. Other gaps include directives
and attributes, top-level assertions, untyped literals, comprehensions,
switch expressions and declaration alternatives. Use real tags, comments
and absolute offsets. Prove that every valid syntax derivation
can be read, without assuming that the reader succeeds.

For 1.6h, extend typed analysis to every source form, including external
package interfaces and generic-only modules. For 1.6i, relate the actual
Odin parser, Rust resolver, loader changes and downstream consumers to
these results. For 1.6j, prove the universal step 1 exit criterion with
no input premise requiring successful verification.

### Release step 1.5, native resolution and cache correspondence, December 16, 2026

**Mac only. Scoped checks passed.** Evidence in
`dist/validation/frontend-resolver/`. See
[resolver and cache correspondence](translation-model.md#native-resolver-and-cache-correspondence).

- Three cases failed with the previous resolver (`before.log`). Discovery
  can now see a missed import after an untracked lookup, including a
  worker fork or a resumed snapshot. A recursion cutoff cannot publish
  a tentative binding or type. A pending symbol prevents publishing
  completed permission results even without a package directory. Source
  views and evaluation digests now include the support collection name.
- `ThorFrontMemo` generates the Rust decision functions. `ThorFrontCache`
  proves preservation of fixed cold answers and discovery requests across
  arbitrary lookup orders in the model. `ThorFrontReuse` connects answers
  keyed by full specialization to the checked, reachable package graph.
  The four-pass tests reject stale configuration, overlay and callback
  reports. All seven new Python tests passed (`cache-all.log`), including
  the permanent comparison of direct and batched lookups. The sweep matched
  all 78,398 observations at 31,350 identifier sites in 98 files evaluated
  individually (`corpus-final.log`).
- The first efficiency pass exposed loss of independent completed calls on
  an import retry. The compiler now checks each plan at publication time.
  The `retained` theorem justifies carrying independently closed plans
  forward when the cold semantics are unchanged. All 60 efficiency,
  dependency and parallelism tests passed after the fix (`perf-final.log`).
- All 175 Rust library tests and 559 distinct Python tests across 41 selected
  suites passed without skips (`unit3.log`, `passed.json`). This includes all
  110 composition tests rerun after the retry fix (`latest0.log` through
  `latest2.log`), the 173 resolver and dependency cases (`finalqueries.log`)
  and assertion hygiene. The full Lean audit checked 34,591 declarations
  including 15,007 theorems (`audit.log`). The generated files, grammar,
  inventory and diff checks passed. Three new scoped obligations bring
  the inventory to 431 of 620 with theorems across 94 rules. All 189
  previously open obligations remain open.
- All 17 emitted Odin files matched the previous compiler byte for byte
  across the fixture, `parallel` and `demo` (`verified-output.log`). The
  short fixture was noisy. A follow-up with 42 paired warm measurements
  gave a median change of −1.0% (`paired.log`). These timings were taken
  during other tests and are not an isolated performance benchmark.
- Updated only the executable behind `~/Thor/thor`. The
  shell test exercised a selected import, nested shadowing, a generic
  procedure and switching the configuration back and forth (35, 55, 35).
  Normal build and run, assertions disabled and unchecked release passed
  (`shell.log`). PATH and the home checkout's sources are unchanged.

**Remaining work for 1.6.** Compose the byte-derived source and package
projections and account for the remaining native behaviors. Cache reuse
preserves a completed lookup under the modeled conditions. It cannot prove
the cold Rust lookup itself was correct. Native key extraction, completeness
of observed demands, invalidation and worker events, and stability across
namespace and filesystem changes still need general correspondence proofs.

### Release step 1.4, production parser correspondence, December 16, 2026

**Mac only.** Evidence in `dist/validation/frontend-parser/`.
See [production parser correspondence](translation-model.md#production-parser-correspondence).

- The ordinary compiler rejected `n in Box{2}.x..<5` and the inclusive
  `not_in` variant (`before.log`). The scanner for interval membership
  stopped at the literal's opening brace. It now distinguishes a literal
  from a header block, stops at `else` and `do`, and checks for an actual
  interval token before consuming it.
- Lean generates the precedence, continuation and semicolon decisions in
  the Odin frontend. The source scanner now agrees on line endings after
  keywords and `?`. The kernel checks both generated files and the
  interpretation of the decision branches. The native matrix covers 120
  token kinds across 192 contexts. All 625 pairs of binary operators in
  the sweep matched the expected grouping and the executable Lean reader.
- The byte reader proves source spelling for joined tokens and constructs
  the expected expression-file packet. Kernel reductions compare the
  projection and the Rust lexical and binding observations. Mutations
  change roles, feature order, operator grouping, edits and binding observations.
- Production parser output matched the baseline across all 98 source
  files under `examples`, `demo` and `runtime` with 74,921 nodes across
  63 raw tags (`corpus.log`). The new cases exercise inputs missing there.
- Updated only the five changed or added native frontend files in
  `~/Thor` after comparing the existing files. The Rust release binaries
  already matched. Verified `~/Thor/thor` from the
  reproduction project with normal `build` and `run`, assertions disabled
  and optimized unchecked execution (`shell.log`). PATH is unchanged.
- The final Lean audit passed for 34,222 declarations including 14,850
  theorems (`finalproof.log`). All 165 Rust library tests passed
  (`lib.log`). All 327 distinct Python tests from 18 suites passed with
  no skips (`passed.json`), including 11 new parser cases
  (`final-parser.log`), all 110 composition cases (`composition0.log`
  through `composition2.log`), and assertion hygiene. Inventory, grammar,
  language reference and diff checks passed. The two new scoped obligations
  bring the count to 428 of 617 with theorems across 94 rules. The 189
  previously open obligations remain open.

**Remaining work.** The infix loop proof is parametric in the nested
reader. Native statement parsing, full lexical coverage, error recovery
and the complete JSON projection have no universal refinement theorem.
The current fragment provides source-derived checks to compose with
resolver and cache correspondence (1.5). Keep those assumptions visible
when assessing universal frontend equivalence (1.6).

### Release step 1.3, grammar and lexical scopes, December 16, 2026

**Mac only.** Evidence in `dist/validation/frontend-grammar/`.
See [grammar and lexical scope](translation-model.md#grammar-and-lexical-scope).

- Fixed generic unions capturing package symbols outside their declaration.
  The previous command rejected a valid call to `T(n)` in a pure function
  with a syntax error at the unrelated union declaration (`before.log`).
  The new resolver identifies the package function in both declaration
  orders and preserves the local generic inside the union.
- The generated scope rule covers all 84 implementation kinds
  including the fallback. The 592,704 synthetic context checks and
  bundled parser packet comparisons passed. A new Rust variant now
  requires a scope decision. The grammar inventory separately accounts
  for 83 specific forms, five flags and native fallback classification.
- Typed project replay now checks lexical links in both directions. It
  caught missing interval declarations and incorrect self-links in the
  inactive arm of `when`. Both are fixed. Tests also check typed loop
  annotations, branch-local shadowing, assignments and deferred blocks.
- The final Python run passed 395 distinct tests across 19 suites. All
  discovered IDs match `passed.json`. That includes 110 composed cases
  (`composed0.log` through `composed2.log`), 18 new tests across the three
  edited suites, and assertion hygiene. All 165 Rust library tests passed,
  including the cold and restored scope index check (`rust.log`).
  The rule, grammar and diff checks passed (`check.log`).
- The ordinary login shell resolves `~/Thor/thor`. The release binary
  matches this worktree. The pure-call reproduction, ordinary call and
  typed loop with interval switch passed in checked, assertion-disabled
  and optimized unchecked runs through that command (`shell.log`). PATH
  and the main checkout's sources are unchanged.
- The final Lean audit passed for 33,652 declarations including 14,640
  theorems. Generated Rust decisions and Odin guards matched
  (`finalproof.log`). This checkpoint covers scope opening for all
  tags and extends the typed source fragment. The 94 rules still
  have 426 of 615 scoped obligations with theorems, leaving 189 open.

**Remaining work.** Coverage of every tag does not imply composition of
all source forms. The typed reader still has gaps including labeled jumps,
type-switch narrowing, nonliteral local definitions and combinations of
compile-time declarations with callback effects. Keep these explicit
alongside production parser correspondence (1.4), resolver and cache
equivalence (1.5) and the universal frontend theorem (1.6).

### Release step 1.2, structural types, December 16, 2026

**Mac only, scoped checks passed.** Evidence under
`dist/validation/frontend-structure/`. See the
[model review](translation-model.md#structural-type-resolution) and
[source regressions](../../tests/test_translation_composed.py).

- **Reader.** `ThorFrontStructure` derives an entire promoted member path
  and proves uniqueness on success. Each sibling must complete. An
  ambiguous, circular or incomplete search supplies no evidence of
  uniqueness. Checked facts include the receiver, path, conversion sites,
  enum selections and array components. The observer now distinguishes a
  lexical use from the label and member suffix in `X{x=x.x}`.
- **Alias boundary.** Standalone Odin and the Thor run distinguish
  `Q :: lib.Pair` from aliasing an unspecialized generic by a bare local
  name. The reader requires qualification for an open imported constructor.
  An instantiated alias can be chained in the same package.
- **Production corrections.** Before the fix, the resolver left
  `Pair(B=$Y,A=$X)` generic and reported two winners for `Cell(int)`
  against `Cell($T)`. The compiled program selected the concrete overload.
  A shared argument lookup now follows labels and resolves the value
  node. Component scoring uses written patterns before type substitution.
  On the previous compiler a concrete record overload in a checked
  `fn` could fail as ambiguous (`specific-before.log`). The rebuilt
  compiler selects it and still rejects the generic sibling when it
  would read mutable global state (`alternate.log`).
- **Inventory.** `structural-types` and `structural-dispatch` bring the
  total to 426 scoped obligations with theorems out of 615. All 189
  previously open obligations remain open. The added `labels` theorem
  rules out a permutation that moves an explicit label to another slot.
  `specific` orders a spelled scalar above a binder in an otherwise
  identical record pattern.
- **Validation checkpoint.** Five focused tests passed on the revised
  compiler, including the named pattern under `#run` and a checked
  overload (`labels-final.log`). All 16 field/receiver/overload matrix
  cases matched with deliberate path mutations rejected in replay
  (`matrix-final.log`). The user's `~/Thor/thor` now invokes the tested
  release binary. Four project fixtures ran in checked, assertion-disabled
  and unchecked optimized modes with the expected results (`shell-final.log`).
  No PATH change.
- **Independent checks.** All 36 combinations of the six possible label
  orders in the parameter pattern and six orders at the construction
  site passed (`order.log`). Each replay checked the three native
  bindings against the declared names, then rejected a swapped binding.
  Both matrices ran under all three build configurations. These 52
  generated cases are separate from the project validation corpus.
- **Test status.** The 111 companion and 86 native regression tests
  passed, including assertion hygiene, type parameter, checked call,
  pure record, auto-cast and callback suites. Seven additional replays
  passed after formatting the observer. Inventory checks and
  `git diff --check` passed (`scope-final.log`). All 95 cases collected
  by the composed suite passed (`composed-final.log`). The separate
  focused run includes the additional checked-overload regression,
  bringing the composed total to 96, of which 24 are new. The kernel
  audit checked 33,395 declarations including 14,544 theorems. The
  generated Rust tables, Odin guards and structured buffer checks
  passed (`kernel-final.log`). All eight lower-level parser tests and 23
  call translation tests passed (`reader.log`). The 324 distinct passing
  test IDs in `passed.json` exactly match discovery for the 16 selected
  suites. No Windows run.

The next planned round is 1.3, grammar and scope. This checkpoint covers
the structural fragment described in the model review. Keep value-based
record parameters, general union selection, arbitrary enum initializers,
implicit promoted conversions and remaining ranking cases visible when
extending that grammar. Production parser, resolver and cache equivalence
and the final universal theorem remain separate work.

### Release step 1.1, advanced calls, December 16, 2026

**Mac only.** Evidence under `dist/validation/frontend-flow/`. See the
[model review](translation-model.md#results-and-callback-interfaces-in-the-project-reader)
and [source regressions](../../tests/test_translation_composed.py).
This checkpoint uses 1.1 for the advanced call round after December 16's
signature work. The full release step 1 remains open.

- **Runtime origins.** `ThorFrontFlow` separates a callback's static
  signature from the targets reached by assignments, swaps, branches,
  loops, nested exits and alias copies. The loop checker returns no result
  unless it verifies entry and preservation. It never treats its iteration
  allowance as the number of times the program can loop.
- **Calls.** `ThorFrontTargets.projected` connects the checked source
  report to an upper bound on callback targets along a specified finite
  chain of direct and known indirect calls. Omitted defaults use the
  lifted literal. An override supplies its own origin. The regression
  follows a reassigned argument through two procedures and rejects a
  hop to an unselected procedure.
- **Interfaces and defaults.** Compare nested input signatures at every
  path after substitution. Check terminal variadic groups, spreads and
  composed result type queries. Resolve forwarded integer and Boolean
  expressions against the caller's declared constant parameters before
  substituting the callee's own bindings. Check lexical identity to
  exclude locals that shadow a parameter.
- **Inventory.** Two new scoped obligations bring the inventory to 424
  with theorems out of 613. All 189 existing open obligations remain.
  The statement and path theorems concern completed modeled executions.
  Deferred calls with recorded flow, general closures, callback-valued
  results and universal agreement with native executions remain outside
  them.
- **Validation.** All 72 composed frontend tests, including 15 new
  regressions, and all 81 companion tests passed. See
  `composed-final.log` and `companion.log`. The scope and inventory
  checks passed in `scope.log`. The user's `~/Thor/thor` produced
  `0 5 false 3 5 true` in checked, assertion-disabled and unchecked
  release modes. The release binary matched this worktree. No compiler
  or PATH change. See `shell.log`. The Lean audit checked 33,001 declarations,
  including 14,359 theorems. All four generated Rust tables, the Odin
  guards and the structured buffer proofs passed. See `audit.log`.
- **Independent comparison.** `matrix.py` enumerated reachable triples
  of callback identities for 28 pairs of branch actions, including swaps,
  rotations and duplicate sources. The predicted sets matched at all
  three call sites in each example. One concrete input for each of the
  197 reachable arrangements across those examples ran in all three
  build modes. See `matrix-final.log`.

**Status.** The scoped 1.1 round is complete. No language decision
or production change was needed. The broader frontend goal still
requires a proof that production paths implement the modeled semantics.

### Release step 1, callback signatures and constant expressions, December 16, 2026

**Step 1 remains open.** Mac only. Evidence under
`dist/validation/frontend-interfaces/`. See the [reader scope](translation-model.md#results-and-callback-interfaces-in-the-project-reader)
and [regressions](../../tests/test_translation_composed.py).

- **Callback signatures.** The project reader checks fixed positional
  inputs and ordered results, including nullary, void, named, mixed-type and
  generic interfaces. Lifted defaults have their own parameters and result
  names. A single-result type query can use multiple earlier operands.
- **Reassignment.** `callbackWrite` and `replacement` require a mutable
  binding and the same kind and slot types, including independently
  inferred input and result types. The native resolver reports the
  declaration of the signature even after assignment. Branch, simultaneous
  swap and loop tests check actual runtime selection separately.
- **Default expressions.** `ThorFrontConstant` shares the expression
  reader's operator table. `reportedDefaults` connects each reached
  ordinary default to the corresponding native span and value, including
  overrides. A digit fold keeps decimal evaluation kernel-reducible.
- **Constraints.** Bind closed integer and Boolean actuals after named
  argument permutation and use them in defaults and mixed type/value
  predicates. Local references to `$N` point at the dollar token.
  Models and inventory updated. 422 of 611 scoped obligations have
  theorems. The 189 open obligations remain open.
- **Replay correction.** A lifted symbol may use a sibling's reserved
  prefix even though the import uses this file's own. The original byte
  comparison sometimes failed depending on the temporary path. Separate
  the two hints for project replay. Force different hints and change a
  single inserted argument in the regression. Keep standalone replay strict.
- **Odin limitation.** With `$N:int`, standalone Odin 8169255b9 rejected
  `(N+1)*3` as a default but accepted `(1+N)*3`. The reader checks the
  resolver for both. The latter ran via the ordinary Mac command in all
  three modes. No compiler binary change required.
- **Validation.** All 57 composed frontend tests passed, including 13
  new cases. Five fresh reruns of the lifted test passed. An additional
  ten signed division and remainder cases agreed with Lean and ran in
  checked, assertion-disabled and unchecked release modes. See
  `composed-verified.log`, `lift-repeat.log`, `matrix.log` and
  `default-check.log`. All 252 distinct targeted tests passed, including
  the call, procedure body and whole-program replay suites. See
  `passed.json` for the list. The compiler comparison covered 405 cases.
  The final Lean audit checked 32,340 declarations including 14,060
  theorems. All generated tables and guards matched. See `audit.log`,
  `audit-final.log` and `scope.log`.

**Next.** Track possible runtime targets across branches and loops.
Support symbolic forwarding of constant arguments, richer defaults and
higher-order or variadic signatures. Prove the correspondence to emitted
Odin beyond the existing scalar overlap. The successful reader and native
tests still do not cover every production execution.

### Release step 1, results, callbacks and type constraints, December 16, 2026

**Step 1 remains open.** Mac only. Evidence under
`dist/validation/frontend-results/`. See [results and callback interfaces](translation-model.md#results-and-callback-interfaces-in-the-project-reader)
and [tests](../../tests/test_translation_composed.py).

- **Results.** `ThorFrontResults` preserves labels, order and arity through
  substitution. The project reader checks named slots, assignments, discards,
  bare returns, forwarding, parentheses and mixed lists of single and
  multiple results. The earlier reader only expanded a call at the end
  of a list. Native checks accept it at any position. `slotOrder`,
  `orderedReturn` and `assignArity` cover the corrected behavior.
  An implicit `fn` return is one expression, which may supply many slots.
- **Callback values and captures.** The observer and Lean reader compare
  direct and indirect plans separately. Unary callback interfaces retain
  callable kind, declaration location and substituted types. Lifted defaults
  get a fresh value frame and inherit type bindings. Tests include invalid
  captures, changed symbols and a missing nested call.
- **Defaults and constraints.** A trailing type query on an earlier unary
  callback supplies its result type. The checker compares the substitution
  and matching overrides. Type predicates include equality, inequality,
  membership, exclusion, grouping, negation and Boolean combinations.
  The closed scalar file bridge now includes examples with named outputs,
  callback arguments, lifted defaults and a dependent result query.
- **Compiler correction.** In `up, a, _, down := plus, pair(x), minus`,
  the old resolver lost `down` and rejected `ti.result_type_of(down(a))`.
  A mixed declaration now defers the later bindings until the resolver can
  match each target to its initializer and result index. Ambiguous widths
  and unsupported result operators remain unresolved. The ordinary Mac
  command uses the tested release executable. See `before.log` and
  `ordinary-final.log` for the same project before and after.

**Verification boundary.** The inventory now has 610 scoped obligations,
421 modeled and 189 still open. Next extend callback interfaces beyond
one argument and one result, follow reassigned callbacks, and handle
general default expressions and value constraints. Aggregate emission,
all production parser and resolver executions, and cache correspondence
remain outside these scoped theorems.

**Validation.** 180 distinct targeted tests passed, including all 44
composed frontend tests (24 added since the preceding checkpoint).
See `passed.json` for the exact test list. The full Lean audit passed, followed by a
fresh audit of the affected modules after the implicit-return refinement.
All 405 compiler comparisons agreed with Lean on the revised binary.
See `results-audit.log`, `compiler-comparison.log`, `checks-final.log`,
`final-scope.log`, `native-final.log` and `results-replay.log`.

### Release step 1, composing packages and typed expressions, December 16, 2026

**Step 1 remains open.** Mac evidence under
`dist/validation/frontend-composition/`. See the [proof boundaries](translation-model.md#typed-calls-across-a-discovered-project)
and [regressions](../../tests/test_translation_composed.py). No Windows work.

- **Project and declaration identity.** `ThorFrontCatalog` collects
  declarations across the discovered source image, follows aliases from
  their defining files and keys records by file and keyword offset.
  `ThorFrontApply` combines overload selection, generic shadowing,
  supported constraints and argument grouping.
- **Typed expressions.** `ThorFrontExpr` checks grouped fields, record
  construction, pointers, selectors, indexing, slicing, operator precedence,
  both conditional spellings and nested calls. `ThorFrontBodies.exactKeys`
  proves that every reachable procedure and substitution pair occurs exactly
  once, starting with active monomorphic bodies. Insufficient traversal
  fuel cannot certify a partial graph.
- **Connecting the proofs.** `ThorFrontCompose.selectedBody` ties every
  reported call plan to a declaration read from an active file and to the
  target row with matching bindings. `ThorFrontJoin.sameFile` checks a
  closed scalar file against Odin emitted for the whole directory.
  The output theorem applies only to that file, within the existing
  reconstruction grammar.
- **Issues corrected in verification tooling.** The shared Lean lexer
  omitted `%`. The first catalog reader treated built-in types as ordinary
  identifiers in `where`. A combined test exposed that an imported pure
  function was compared using a Rust debug string on one side and a
  procedure tag on the other. Both now identify the callable kind and
  declaration location. No production compiler or vet change was needed.

**Inventory.** Six new scoped obligations bring the total to 607, with
418 modeled and 189 broader obligations open. The next frontend work is
to compose multiple and named results, callable values, captures,
dependent defaults and more general constraints with this traversal.
The general correspondence of native parsing, resolution and caches
still needs proof. Aggregate Odin emission and execution require
additional work in later release steps.

**Validation.** 184 distinct tests passed, including 20 new tests and
all 153 from the previous checkpoint. See `passed.json`, `existing.log`,
`checks.log`, `confirm.log`, `matrix-final.log` and `native.log`.
All 405 compiler comparisons agreed with Lean. The complete kernel audit
passed, including the checks on generated Rust and Odin. The composed
modules and their dependencies also passed a separate kernel audit.
See `kernel.log`, `audit.log` and `scopeaudit.log`.

The ordinary Mac command resolves to `~/Thor/thor` and uses an executable
byte-identical to the worktree release build. The three-file example
passed checked, assertions-disabled and unchecked optimized runs.
An additional 12 runtime runs crossed both declaration orders, two
configuration-selected field types and the same three build modes.
See `command.log` and `matrix-run.log`. The permanent matrix test also
checks that relabeling an imported `fn` as a `proc` prevents acceptance.

### Release step 1.1–1.4, body and call resolution, December 16, 2026

**Step 1 remains open.** This pass extends two source readers.
[Model and proof boundaries](translation-model.md#comparing-source-resolver-and-odin-output).
Mac evidence under `dist/validation/frontend-bodies/`. No Windows work.

1. **Lexical frames.** `ThorFrontScope` and `ThorFrontRead` now visit
   nested blocks, branch and loop conditions and bodies, early returns
   and deferred calls. Each new local is bound after its initializer.
   Siblings cannot see each other's bindings. The local replay in
   `ThorFrontSpecialize` checks declaration offsets even when an inner
   and outer binding have identical types.
2. **Defaults and packs.** `ThorFrontArguments` proves parameter order,
   group cardinalities and occurrence conservation. Literal defaults
   belong to the declaration file and do not score as caller arguments.
   During comparison, the model initially treated a named or spread
   variadic slice as one element. It now distinguishes those forms,
   carries the spread marker through nested calls and handles untyped
   Boolean literals. An empty generic pack can yield an unresolved
   planner result. That result cannot initialize a later inference.
3. **Constrained specializations.** `ThorFrontInstances` links membership
   in the existing scalar graph to a declaration, permitted substitution
   and body with matching outputs. A dependent type default must agree
   with the selected callback result. The Rust test observer loads a
   project twice. It asks the same resolver for unbound, int, i32, int
   and unbound results, repeating each query to check cache behavior.
4. **Indirect calls and recursion.** The path theorem preserves the
   `fn` restriction through arbitrary finite chains including back edges.
   The checker distinguishes the formal used for an indirect call from
   the callback supplied by the caller or forwarded by a helper.
   `ThorFrontSpecialize.emitted` links native replay to the same graph
   as the reconstructed Odin bytes and frame agreement. Eight paired
   cases exercise constraints, overloads, pure and forwarded callbacks,
   lifting, recursion, dependent defaults and explicit overrides.
   Changing a callback to another of identical type on either side fails.

**Remaining work.** Compose the block and specialization readers.
Generalize from single-file scalar specializations to imported and
aggregate types, richer constraints, arbitrary default expressions and
procedure values. The local identity check covers saved call arguments,
not every use of every place. Prove production parser, native resolver
and cache correspondence beyond observed executions. The output bridge
retains the existing Odin template assumptions and does not establish
universal production equivalence. The inventory adds four scoped
obligations. The 189 open obligations still include broader cases.

**Validation.** 153 distinct tests passed, including 25 new tests.
See `passed.json`, `bodies-matrix.log`, `original.log`, `final-tests.log`,
`verification.log` and `native.log` in the evidence directory. The full
Lean audit checked 30,892 declarations including 13,502 theorems,
the generated tables and guards matched, and 405 compiler comparisons
agreed (`audit-current.log`). Rule, scope and assertion checks passed.
The ordinary `~/Thor/thor` ran the combined example
in checked, assertions-disabled and unchecked release configurations
(`shell.log`). Its Rust compiler matched the tested binary byte for
byte. This pass changed the proof and test harness, with no change to
the shipped compiler or shell configuration.

### Release step 1, automatic discovery and nested calls, December 16, 2026

**Step 1 remains open.** Mac evidence under `dist/validation/frontend-graph/`.
The replay now starts from an entry directory, file contents, editor
overlays, collection roots and configuration. It derives the file order
and active imports itself. The test observer calls production `Project::new`
twice with the same cache, then queries each resolver twice. The model
receives no parser packet, directory graph, supplied file order or inferred
types from Rust. It checks the observed paths, inclusion flags and call plans.

**Compiler corrections.** Odin resolved `sub/`, `sub/.` and `sub/other/..`
as `sub`. Thor found the files but sometimes lost the namespace, so
`#run sub.twice(3)` failed even though the runtime call worked. Bare
`..` and `set:.` also need a name from the source directory or collection
root. The resolver, lowering, evaluation, specialization, purity, migration
and unused-import analysis now derive the same implicit name. Explicit
aliases take precedence. This leaves the path used for actual I/O intact.

**Proof scope.** Three modules and the extended reader add 27 named
theorems. The inventory now links 659 tests and records 408 scoped
results in 597 obligations for 94 rules. The 189 broader obligations
remain open.

- `ThorFrontWalk` proves termination with a complete finite catalog,
  no duplicates, inclusion of exactly the reachable vertices and
  failure on a missing reachable vertex. Shared children and cycles
  require no larger search budget. A cycle in the discovery graph
  says nothing about the legality of a cyclic program.
- `ThorFrontDiscovery` selects regular files in a finite directory
  image. It handles overlay replacement and additions, the modeled
  filename and header tags, relative paths, collections, aliases,
  wildcard and selected imports. Inactive files introduce no edges.
- `ThorFrontRead` reads nested positional and named arguments inside
  direct calls, fresh bindings, discards and direct returns. Internal
  slots use source byte positions and cannot be user identifiers.
  Call-free return expressions are opaque. Unsupported expressions
  containing a call cannot fall back to that opaque case.
- `ThorFrontGraph.certificate` links the ordered report to reachable
  files and active declarations. Within each active body, each argument
  using a saved result preserves its site and label and has a producer
  earlier in the same dependency order. At least one plan wins there
  and all winners agree on the type used. The report uses source order
  and preserves all occurrences. It checks every reported winning plan
  for visibility, compatibility, substitution and maximal score.
  Dependency order is for inference. Runtime evaluation order is step 2.

**Remaining gaps.** The image assumes complete, canonical, case-sensitive
files and valid intervening directory paths. Filesystem identity, symlinks,
support-package exceptions, general SDK and build constraints, hostile or
malformed inputs, and Rust implementation and cache equivalence are outside
these results. Calls still cover straight-line `proc` bodies and single-level
overload groups. Next extend the model to lexical scopes and calls in
control flow, then defaults, variadics, constrained generics and indirect
calls. Include the native parser and resolver links for those forms.
A matching projection does not certify a whole program or Odin emission.

**Validation.** The Lean audit checked 30,551 declarations including
13,363 theorems. All 405 independent compiler comparisons agreed with
Lean (`kernel.log`). All 14 graph and 16 dispatch tests passed
(`replays.log`), along with 48 import, resolution, cache and configuration
tests (`native-last.log`), 165 Rust library tests (`unit-last.log`)
and 33 inventory, scope and assertion checks (`verify-last.log`).
The additional source pin check rebuilt the 31-module indexing dependency
chain after the final Rust test fixture edit (`index-pin.log`).
An earlier run passed 225 compiler tests and 75 additional tests with
one native Windows-only UNC test skipped. Suites overlap. No Windows
machine was contacted.

**Installed and measured.** All 16 generated depth cases (one to
eight nested calls, two types and two return forms) matched. Removing
an occurrence failed the check in each case (`matrix.log`). The final
binary includes the test fixture revision in its compiler hash. Repeated
the six path variations and both native runtime regressions with that
binary before copying it to `~/Thor`. Verified `command -v thor` and
`thor build .` in three project directories through fresh login shells.
`thor run .` printed the expected `4 6`, `4 6` and `8 12` in checked,
assertion-disabled and unchecked release modes. See `ship-local.log`,
`sync.log` and `shell.log`. No PATH or checkout edits in `~/Thor`.

The local timing check alternated the old and new compilers for 16
pairs per project. Each pair used fresh disposable compiler caches
followed by warm builds. All generated Odin files matched byte for byte
for these previously working inputs (`bench.json`). Changes in median
build time stayed within 5%.

| Project | Cold before → after | Warm before → after |
| --- | --- | --- |
| Imported nested generics | 154.1 → 156.4 ms | 151.8 → 152.5 ms |
| `examples/slice_access` | 267.1 → 265.5 ms | 262.1 → 261.0 ms |
| 96 indexing procedures | 177.8 → 178.7 ms | 163.4 → 163.5 ms |

### Release step 1, multi-file dispatch, December 16, 2026

**Open.** Mac evidence under `dist/validation/frontend-dispatch/`.
Reproduced a file-private helper masking a public package helper in
`#run` while ordinary execution chose the public helper. The lexical
index now retains file-local declarations in their own file. A separate
index lets diagnostics explain an inaccessible name after lookup fails
without supplying a viable plan. Negative tests then caught two generic
`#run` messages that lost the privacy reason. The scheduler now asks
for that reason before reporting an unresolved call.

Checking against Odin revealed that bare `@(private)` and explicit
`@(private="package")` override a `#+private file` default. The resolver,
diagnostics and generated type checks now share one declaration rule.
The next runtime test exposed two additional problems in generated
Odin. Checked implementations inherited the default and the caller
could be given a private group member's name. Generated checked bodies
in file-private units now have package scope when declared at top level.
A sibling calling through a different name gets a generated reference
in the defining file. Direct access is checked against the original name.

A conditional file-private variable and an unrelated mutable package
variable with the same spelling also emitted duplicate immutability
markers. Marker grouping now follows the declaration’s scope. Tests
vary the configuration and check writes to both variables.

**Evidence.** Five new Lean modules add 38 named theorems. There are
405 scoped results in 594 obligations for 94 rules. The 189 broad
obligations across the roadmap remain open.

| Module | Scope |
| --- | --- |
| ThorFrontFiles | First active definition in file and package order, qualified lookup, exclusion of file-private bindings outside the declaring file, nested conditions, unknown arm retention and last-definition flag precedence. |
| ThorFrontScore | Scalar compatibility and weights for typed values, literals, generic parameters and containers. The ordinary build uses the generated Rust policy in `dispatch_policy.rs`. |
| ThorFrontInfer | Generic binding retention and substitution through nested shapes. Successful argument arrangement preserves arity and is a permutation of the original occurrences. Every argument must match. |
| ThorFrontDispatch | Resolve group members at the declaration site. For fully selected declarations, keep every maximum-score plan in order and reject lower scores. Keep incompatible tied results unknown. Forward a local initializer only after all winners agree on its type. |
| ThorFrontRead | Parse bytes independently and compare file and byte identities, selected bodies, argument locations, substitutions and inferred result. Require a complete chain of local initializers in each active caller. A successful comparison links each reported winner to an active visible declaration, compatible arguments, a substituted result and absence of a better viable signature. |

**Limits.** The reader projects signatures, single-level overload groups
and direct calls from void bodies, discarded or bound by a fresh
`:=`. It accepts flat relative imports, file privacy with declaration
overrides, nested Boolean `when` and `#config`, a
subset of scalar and container types, positional and named arguments
and integer literals. The file list and directory identities are given.
Bodies of procedures with a return type are opaque. The replay covers
file visibility during lookup. Package privacy at external uses and
the emission of checked implementations are exercised by native tests.
This makes no claim about general evaluation or final Odin assignability. Earlier proofs
of unknown alternatives and conditional family ranking still require
the appropriate inputs. They do not yet derive every generic branch
from source. The source theorem requires a successful comparison and
does not prove totality or arbitrary equivalence of the production code.

**Next boundary.** Compose the reader with build-tag and package
discovery, selected imports, promotions and local scopes. Extend inference
through nested calls, dependent defaults, constrained type
parameters, variadics and generic conditions. Relate those paths to
incremental resolver state. Keep step 2 on hold.

**Validation.** The full Lean audit passed. The final binary agreed
with all 405 comparison cases in the separate vet suite. All 16 new
dispatch regressions, 164 Rust library tests and 33 scope, coverage and
assertion checks passed. The inventory links 645 tests. Earlier runs
also passed 151 resolver and translation tests, 168 call and import
tests and 113 evaluation and checked-call tests. Suites overlap.
See `proofs-complete.log`, `diff-last.log`, `dispatch-tested.log`,
`library-last.log`, `coverage-tested.log`, `suite.log`, `more.log`
and `scheduler.log`.

**Installed command.** Updated the release binary under `~/Thor` only.
A login shell resolved `~/Thor/thor`. The original
collision now prints `2 3` in checked, assertion-disabled and unchecked
release runs. The group and declaration override each print `2 2`.
The configuration-dependent generic chain prints `12 12` or `2 2`,
and removing the public helper triggers the file-privacy diagnostic.
See `sync.log`, `shell.log` and `only.log`.

**Final rerun.** All 128 native regression tests passed on the final
binary (`native-last.log`). Sixteen alternating pairs per workload,
each with a fresh compiler cache then a repeat, gave identical Odin
bytes for both versions on all three unaffected workloads. Median
elapsed build times in milliseconds follow (`bench.json`, `bench.log`).
These measurements include the Odin backend.

| Workload | Cold before → after | Warm before → after |
| --- | --- | --- |
| Three-file conditional overload | 159.13 → 159.42 | 154.90 → 154.26 |
| Bundled slice access | 268.17 → 269.84 | 264.71 → 264.90 |
| 96 indexing procedures | 183.32 → 184.77 | 168.39 → 167.72 |

The largest median increase was 0.79%, within the 5% target. These
samples do not establish a bound for arbitrary programs.

### Release step 1, parser packets and scope construction, December 16, 2026

**Open.** Local Mac evidence is in `dist/validation/frontend-frames/`.
This pass connects five additional scoped obligations to 36 named Lean
theorems. The inventory contains 400 scoped results in 589 obligations
across 94 rules. The 189 open obligations span the roadmap. New detailed
results leave their broader obligations open.

**Compiler fix.** The type in `for Number: Number in 1..=3` used to
resolve to the new value, causing a false unused-type warning. A range
binder is available at its own name and inside the body. The type,
initializer and iterable still use the enclosing scope. Tree membership
also distinguishes a synthetic comprehension body from its iterable
when they span overlapping bytes. This covers typed index bindings too.
The feature reader now selects the producer's underlying syntax kind
before retagging any of several nodes that have identical spans. The AST
cache revision includes the generated policy. No change to search limits.

**Evidence and limits.**

- `ThorFrontSyntax` generates `rust/src/frontend_rules.rs` via
  `python3 tools/check_vet_proof.py --write-index`. The audit checks the
  generated file byte for byte. This covers the grammar target, scope tags
  and header decision. Rust still supplies the surrounding operations.
- `ThorFrontOverlay` derives kinds and operand/selector overrides from raw
  feature spans and preserves the identity and parent order of rows.
  `ThorFrontFrames` proves that the compressed lexical chain built from
  ordered rows agrees with a direct parent walk. The former proof that
  assumed a supplied chain can now use this construction.
- `ThorFrontResolve` derives the lexical candidate list, binder regions,
  declaration order, field inputs, role and group links and the first
  eligible binding for plain names in one active file. A successful replay
  checks every observed row, including misses. The projection checks UTF-8
  byte spelling, distinguishes the synthetic comprehension callee, and
  selects descendants for the extra loop, guard and output links.
- `ThorFrontRange` constructs parser rows and binding targets independently
  from bytes for integer aliases, a parameterless entry, nested typed
  ranges with decimal or name bounds, and discarded reads. It checks
  scope restoration and tracks attached package comments and empty
  parameter positions. Two successful replays on the same input must
  have identical projected rows and observations. This is a conditional
  uniqueness theorem. It does not establish that every input has a
  successful replay, nor that the native parser implements this function.
- The new tests feed the Odin parser's original response to the Rust
  observer, before `thor ast` has normalized it. Negative controls alter
  parents, operators, scopes, symbol identities, row count/order, a role,
  expression kinds, byte spans and source text. The independent raw
  packet checks exercise all 30 top-level example folders. The earlier
  `ThorIndexFrontend.installed_roles` check now points to the new offset
  of the unchanged 621-character resolver excerpt.

**Validation on this Mac.** All 164 Rust library tests passed. The selected
211 compiler, worker and resolution tests passed on rerun, along with
33 coverage and assertion checks and five new frontend tests. Reproduce
the new tests with `python3 -m unittest tests.test_translation_frames`.
The source reader was also exercised at five generated depths of repeated
shadowing, including references to the outer name in both bounds. The
concrete kernel examples cover one complete typed range from bytes and
five raw-packet comparisons. Additional variants use executable Lean
comparisons. See `lib.log`, `suite-final.log`, `coverage-final.log`,
`frames-complete.log`, `nested.log` and `scope-last.log`.
The final kernel audit covered 29,412 declarations including 12,900
theorems (`kernel-complete.log`). The native comparison matched all
80 verdicts, 48 ownership, 36 cleanup, 77 composition and 164 worker
cases (`audit-final.log`).

Updated the existing shell compiler binary after checking its baseline
hash. The regular login-shell command resolved to `~/Thor/thor`. The
reproduction built and printed 1, 2, 3 under checked, assertion-disabled
and unchecked release configurations. The false unused type warning
disappeared. The separate bounded vet memory verdict for this example
remains undetermined. See `baseline.log`, `sync.log` and `shell.log`.
The user's PATH and existing source edits were preserved. No Windows
connection was made.

**Performance.** The isolated rerun completed 24 alternating pairs per
fixture, each with a fresh cache then a warm build. The old and new
builds emitted byte-identical Odin in every completed comparison.
Median wall times in milliseconds (`bench.json`, `isolated-repeat.log`).

| Fixture | Cold before → after | Warm before → after |
| --- | --- | --- |
| Single index procedure | 160.2 → 159.3 | 157.2 → 158.5 |
| slice_access | 270.6 → 269.6 | 265.3 → 267.8 |
| 96 index procedures | 183.6 → 183.0 | 166.8 → 168.1 |

The initial concurrent timing showed a slower warm slice build. That
difference did not persist in isolation. An earlier isolated attempt
stopped during pair 20 on an internal assertion in Odin dev-2026-10
8169255b9 (`escape_group_worker`, `bench-isolated.log`). That run did
not record which compiler invoked Odin at failure. The rerun used the
same build flags with additional failure logging. The underlying Odin
failure is unresolved.

**Next boundary.** Derive more grammar forms from source and compose the
packet reader with active declaration registration, multi-file fallback,
promotions, polymorphic fields, types and overload viability. Production
execution of the Odin and Rust code and equivalence of every cache path
remain open. Tests of those paths are finite. Keep step 2 on hold.

### Release step 1, shared frontend, December 16, 2026

**Open.** Resumed from the [saved roadmap](translation-release.md) and
the parser packet. Worked on this Mac only. Local evidence is in
`dist/validation/frontend-step1/`. The step 1 exit criterion still requires
a derivation for arbitrary production inputs. Keep step 2 on hold.

**Bug fixed.** In `switch x in x` the old resolver linked the subject at
byte 86 to the new alias at 81, giving it type `Unknown`. The repaired link
targets the parameter at 53. The case bodies at 111 and 136 still use
the alias and narrow to `int` and `[]int`. See `old.json` and `new.json`.
This fixes a spurious unused parameter diagnostic in `thor vet`. The new
binder applies to statements after the colon of a case belonging to that
switch. It cannot shadow a type in its own case label or a name in the
subject. The regression includes an indexed subject and nested switches.

**Proof boundary.** Eight new modules contain 57 named lemmas and
theorems. The inventory now has 395 scoped theorem results in 584 rows
for 94 rules. The same 189 broader obligations remain open across the
roadmap. These counts measure evidence granularity and do not estimate
the percentage of the language verified.

| Module | What the kernel checks | Remaining premise or boundary |
| --- | --- | --- |
| ThorFrontBytes | Every non-semicolon token emitted by the independent lexer comes from exactly its claimed position in the source. | Covers the grammar in ThorInput. Semicolons can be synthetic. |
| ThorFrontRoles | The bounded parent walk agrees with the transitive parent relation. The first matching descendant wins, with first non-owner fallback. | The given wire table has parent-before-child order. The proof does not construct that table from source. |
| ThorFrontPolicy and ThorFrontLookup | The eligibility expression implements the declarative visibility rule. Searching per-name lexical buckets picks the first eligible active binding across frames or reports absence. | Requires the right frames, order, active state and per-use facts. Pre-bound projections and package fallbacks are separate. |
| ThorFrontPackage | A successful ThorPackage read selects enabled inputs, locates tokens after build headers and attributes every binding to a local, qualified or promoted declaration with its original file. | Limited to the supported package grammar, its configuration model and the input file list. |
| ThorFrontUses | For every operand in a file accepted by ThorInput, the checked declaration slots give the same first-use capture order as the expression model. | Model-level slots. Full parser and native symbol table equivalence remain open. |
| ThorFrontReplay | Reconstruct ordered operand links from bytes and reject changed offsets, targets, types, ordering or counts. | Checks individual inputs. Section bounds must be immediate. The observer is test instrumentation. |
| ThorFrontRank | Preserve order, ties, substitutions and lower-scoring alternatives of a winning conditional procedure family. | Requires the right viable plans, scores and identities. Inferring these from arbitrary calls remains open. |

**Production connection.** `python3 tools/check_vet_proof.py --write-index`
now also regenerates `binding_policy.rs` and `overload_policy.rs`. The
ordinary audit checks exact byte equality. Rust uses both modules on the
normal path. The argument extraction, Rust emission templates and Rust
execution are distinct from the Lean semantics. No per-build Lean process,
extra command-line option or change to search limits is required.

**Validation.** The full kernel audit covered 29,068 declarations,
including 12,778 theorems (`audit-final.log`). All 162 native library
tests passed (`library-final.log`), including exhaustive comparisons for
the 128 visibility inputs and the 66,430 overload lists of up to five
plans over three families and three scores. The 188 selected compiler
and resolution tests (`suite.log`) and 51 package, coverage, scope and
assertion tests (`coverage-final.log`) passed. All eight new regressions passed across
`frontend-final.log` and `bundled.log`. `test_bundled_roles`
compared the parser role links and dynamic span lookups to an independent
parent walk on all 30 bundled example folders (`bundled.log`). The new
source comparison checks six inputs and rejects six deliberately incorrect
link sequences per input, including a changed type and a wrong binder.
Use `python3 -m unittest tests.test_translation_frontend` to rerun the new
tests. No Windows tests were run.

**Timing.** `bench-final.log` and `bench.json` compare the old and new
release binaries in alternating order, 12 pairs per cache state and
workload. These are local spot checks during validation, with other tests
running. Generated Odin matched byte for byte on the three unchanged
workloads. The indexed switch reproducer was checked separately because
its corrected slice type replaces the old generic type dispatch with
direct normalization (`subject.diff`).

| Workload | Cold median change | Warm median change |
| --- | ---: | ---: |
| Direct index | +0.50% | −0.07% |
| `slice_access` | −1.89% | +0.03% |
| 96 procedures | −1.04% | +2.28% |

**Local install.** Replaced only the matching release binary under
`~/Thor`. A login shell resolved `~/Thor/thor`.
`thor vet` no longer warns that the subject is unused. Its project-wide
memory safety verdict for this union example remains undetermined, a
separate check. `thor build .` and `thor run .` succeeded, and the indexed
subject produced `6 9` under checked, assertion-disabled and unchecked
optimized flags (`sync.log` and `shell.log`).


**Next proof work.** Connect raw grammar productions to the actual parser
wire rows and role overrides, including equal-span wrappers. Establish
complete file discovery, configuration, cache decoding and warm/cold
equivalence for those rows. Derive the scope inputs for each use, including
projections, imported members and captures. Finish type inference, argument
arrangement, family identities, shape scores and substitution proofs before
composing these claims across all downstream queries. A successful replay
on fixtures cannot discharge any of those universal obligations.


### Stages 12–17, shared expressions, December 16, 2026

This is the [follow-on to Stage 11](translation-completion.md#shared-expression-work-after-the-indexing-pilot).
Run evidence is under `dist/validation/shared-expressions/`. Mac only.
The initial compiler was the Stage 11 binary below. The new release binary
has SHA-256 `e9f7f1c897b72811bc71fb31f7efeccd466dd485d424ee0635f894ed904dd270`.

| Stage | Change and check |
| --- | --- |
| 12 | `ThorExprScope` proves nearest lookup, typed operands, ordered free variables and unique frame entries. Exercised shadowing, repeated uses and invalid bindings. |
| 13 | `ThorExprCapture` proves that a relative frame recovers each referenced location at any nesting depth. Its value and address results apply before committing simultaneous stores. |
| 14 | `ThorExprEmission` reconstructs nested helpers and proves a partition of replacements and unchanged bytes. Comparing actual output exposed a mistake in placing definitions at procedure entry. Derive the nearest block instead, including the separate scope of a guarded return. Test a moved helper explicitly. |
| 15 | `ThorExprComposition` allows different rewrites under reads, addresses, ranges, continuations, exits and overlapping writes. `ThorExprTree` extends location renaming to complete structured trees including implicit result and status slots. |
| 16 | `ThorExprPlan` generates `rust/src/capture_plan.rs` for `Lower::closed`. `ThorExprNative` relates abstract set insertion to the first occurrence of each symbol, with any node payload. Check all four query and temporary name variants. Regenerate with `python3 tools/check_vet_proof.py --write-index`. |
| 17 | `ThorExprReplay.checked` compares all generated bytes for [supported files](translation-input.md#nested-expression-helpers). `ThorExprDelivery` connects restored links and managed publication under explicit premises. Replayed nested reads and writes, a rebinding call and helpers in a guard and its return block. |

The inventory now records 387 scoped results across 576 obligations.
All 189 previous open obligations remain open. The eight additional rows
name smaller results within the remaining work. They do not count as a
percentage of language coverage.

**Timing.** Each pair uses the same source path for both compilers,
alternating order, with a fresh temporary cache and a second consecutive
build. Every emitted Odin file matched by relative path and SHA-256 across
both compilers and both cache states. Replay is outside the build path.

| Workload | Pairs per state | Cold median before → after (ms) | Warm median before → after (ms) |
| --- | ---: | ---: | ---: |
| Direct signed index | 16 | 147.89 → 147.91 | 145.58 → 144.69 |
| `slice_access` | 16 | 260.33 → 256.35 | 254.62 → 254.32 |
| 96 procedures | 16 | 172.63 → 173.60 | 158.39 → 158.67 |
| `demo` | 10 | 12,263.00 → 12,280.22 | 1,172.67 → 1,172.05 |

**Local command.** Updated the tested release executable, verification
modules and their included source files under `~/Thor/rust/target/release`.
Kept PATH and all existing source edits. In a fresh login shell
`~/Thor/thor` built and ran the nested lookup, returning
42 with checked, assertion-disabled and unchecked optimized flags.
`thor verify-translation main.thor --evaluation --json` returned
`accounted` via `ThorExprReplay.checked` in a separate project.
See `sync.log` and `shell.log`.

**Validation.** The final Lean audit checked 28,531 declarations including
12,480 theorems, with 51 new handwritten lemmas across the nine expression
modules. All 160 Rust library tests passed. All 94 distinct Python tests
selected for this round passed across the final runs. The combined
evaluation run had one stale mutation that searched for a declaration
immediately after a brace. Corrected it to rename the actual declaration
and reran the three relevant tests successfully. See `results.json`,
`focused.log`, `evaluation-final.log`, `pilot.log`, `scope-final.log`,
`native-expressions.log`, `native-tests.log` and `audit-final.log`.
The 128 combinations of aliased and disjoint nested stores ran in all
three build modes. The SDK scope check, assertion hygiene, rule inventory
and whitespace checks passed. Build outputs and temporary Lean objects
were removed after checking both release digests.

**Next proof boundary.** For an arbitrary computed key, derive the same
ordered free-use stream from the native parse tree and resolver as from the
checked source grammar. The scan theorem starts with that stream. Cache
agreement still requires a correct parser response, restored nodes and
matching symbol links. Publication assumes one writer and stable paths.
The file proof assigns semantics to matched templates. Establishing those
semantics from a general Odin parser, arbitrary computed bases, every
storage representation and interactions across passes remains open.
Keep the distinction between the typed tree results, per-file replay and
a release theorem for all compiler invocations.

### Stage 11 indexing generalization, December 16, 2026

[Detailed scope and timing table](translation-index.md#general-indexing-results).
Mac only. No Windows connection. Evidence in `dist/validation/index-general/`.
Starting compiler SHA-256 `72f3921d78b06a31791b93b03086a90da72abb85ec7a232e3d5751ca46846a37`.
Tested release SHA-256 `0cb09f66a51ab65bd35ea336e0a1ac2d79f5a94154c46df0da858d6199dd7be7`.
Updated the release binary used by `~/Thor/thor` without changing PATH or
the existing edits in `~/Thor/frontend`. From new project directories a
login shell ran `thor build .` and `thor run .` on both bug reproductions
in checked, assertion-disabled and unchecked release modes.

1. `ThorIndexExpressions.preserves` covers typed nested operations and
   arbitrary leaf effects, including early exits and divergence. `writes`
   covers parallel destinations, RHS evaluation and overlapping commits.
2. `ThorIndexGeneral.admit` checks the input grammar, symbol resolution,
   capture identities and parser round trips. `accepted`, `alternate` and
   `delivered` quantify over all admitted sources. Both input models handle
   arbitrary groups of integer and slice parameters. Six real source files
   passed, including grouped parameters in a different order. Checked all
   twelve native parser responses and compared actual resolver decisions.
3. `ThorIndexProgram` generates `rust/src/index_policy.rs`. Fixed excess
   demand for an address in keys and endpoints such as `data[keys()[i]]`
   during a write. Fixed selection from a rebound slice during an unsigned
   endpoint call. The native results now agree with the independent examples.
4. `ThorIndexRendering` matches normalized live helper bodies. Checked
   twenty actual bodies and fourteen deliberately incorrect mutations.
   `ThorIndexStorage` covers wide signed and unsigned bounds, UTF-8 bytes,
   capacity, borrowed permissions, invalidated views and partial failures.
5. The inventory records 379 scoped results out of 568 reviewed obligations,
   with 189 still open across the language. No open obligation was removed
   on the strength of a finite replay. All 60 tests linked to the two index
   rules passed. Across the pilot, linked, variants, general and hygiene
   runs, 285 distinct Python tests passed with no skips. The 58 paired
   comparisons per cache condition produced identical Odin across the
   four unchanged workloads. Maximum median slowdown was 2.96% warm
   and 0.83% cold. See `bench.json`, `shell.log` and the test reports.
   The final kernel audit checked 27,669 declarations including 11,986
   theorems. The generated tables and guards matched. All 160 Rust library
   tests passed. The SDK scope audit, semantic inventory, assertion hygiene
   and whitespace checks passed. See `audit-final.log`, `native-tests.log`,
   `scope.log`, `general-final.log` and `passed-before-native.json`.

**What remains.** There is no unconditional theorem about every native
execution. The direct-file proof requires the input-only admission check.
The typed semantics start after capture and storage selection. The next
implementation boundary is to derive the environment and place for each
arbitrary computed operand from the enclosing program and prove the native
parser, resolver, dispatch, helper construction and cache paths refine that
derivation. Broader file composition, target representations, invalidation,
native-only routes and OS publication still need the assumptions recorded
in the review. Do not treat the new local results as a whole-compiler proof.


### Stage 11 indexing, parser bytes to file publication, December 16, 2026

[Scope, assumptions and reproduction](translation-index.md#from-the-external-parser-to-publication).
Mac only. No Windows connection. Evidence under `dist/validation/index-native/`.
The regular login shell resolves `~/Thor/thor`. Updated only its tested release
binary, preserving PATH and the three existing edits in `~/Thor/frontend`.
The regular command checked, transpiled, built and ran the right-hand slice
file. Lean accepted the saved output. Checked, `-disable-assert` and unchecked
release runs returned the selected value. The regular command also passed
the forced publication failure and retry test.

- Reproduced a stale generated file on the previous compiler. Remove a source,
  interrupt the next publication at a map write, then retry. The previous
  manifest had already dropped the obsolete path. `project.rs` now records
  the union until cleanup finishes. The common path still publishes the
  manifest only once. `frontend.rs` also leaves a pre-existing temporary
  file alone if exclusive creation fails. See `retry-before.log`, `build.log`
  and `normal.log`. The fix prevents new orphans. It does not infer ownership
  of unlisted files abandoned by a previous version.
- Added independent tree construction, full compact protocol decoding for
  this fragment, a scoped identity resolver, helper state and managed-file
  proofs. `ThorIndexPublish.delivered` derives the checked result or trap
  from the three source files with modeled caches and arbitrary prior
  interruptions. Its filesystem requires stable paths and one writer per
  destination. `ThorIndexReplay.retry` also permits differing response bytes
  when individual replies for this request agree after decoding. This
  matters because Odin can serialize role maps in different orders.
- Kernel replay checked ten actual parser responses across five files,
  native Rust resolver identities, and lowering with and without preceding
  queries. The regression compares the project output and backend inputs,
  mutates packet framing and names, and exercises repeated write failures.
  `tools/check_vet_proof.py --compiler rust/target/release/thor-rust` audited
  27,050 declarations, including 11,650 theorems. Generated tables, guards
  and all 405 executable comparisons passed. The six scoped additions bring
  the inventory to 374 obligations with theorem evidence and 189 open.
- Local suites passed 160 Rust library tests, 39 cache/CLI/retry tests, 26
  other linked tests, 42 pilot and inventory tests and seven assertion
  hygiene tests. The retry test is shared by two groups. All 43 tests
  linked to `index-sequence` are covered. Evidence includes `audit-final.log`,
  `lib.log`, `linked.json`, `recovery.json`, `pilot-final.json`,
  `final-checks.log` and `regular-lean.log`.

**Remaining work.** The native implementations have concrete replay evidence.
There is still no proof that every execution of the Odin parser and Rust
driver refines these models. Next connect the actual parser walk, Rust
symbol and type queries, and helper generation to the model with a checked
implementation bridge. Account for file selection, cache metadata, path
and module allocation, sidecar contents and actual filesystem calls. Expand
beyond the closed direct reads only with corresponding source and target
semantics. Keep the pilot distinct from the full-language claim.


### Stage 11 indexing, frontend, dispatch and parser cache, December 16, 2026

[Proof scope and reproduction](translation-index.md#from-input-tokens-through-both-parser-caches).
Mac only. The ordinary shell resolves `~/Thor/thor`. Updated its local
release binary, preserving PATH and the three existing frontend edits.
The validation directory is `dist/validation/index-route/`.

- Reproduced a legacy cache mismatch. With the old raw packet for `xs[i]`
  at the key for `ys[i]`, `thor ast` returned `xs`. Both cache layers now
  check an unambiguous schema, parser context and complete source before
  decoding. Unsupported old records miss once. The regular command returned
  `ys` on both a fresh parse and a subsequent cache hit. Its generated
  Odin matched across `build` and `transpile`. See `reproduction.json`,
  `shell.log` and `shell-check.json`.
- `ThorIndexRows` derives pre-resolution nodes from input tokens.
  `ThorIndexFrontend` resolves roles and parent links. `ThorIndexDispatch`
  interprets the preceding gates and pins the complete `access` prefix,
  through the call to `slice_read`. `ThorIndexCache` proves completed
  record separation even under digest and bucket collisions.
  `ThorIndexArena` checks the independent binary node reader and writer.
- `ThorIndexProduction.closed` composes these results with the renderer
  and Odin interpreter for the three closed sources. `composed` adds the
  raw cache with one frontend premise about this input's cold parser
  output. Physical checks compare the actual node table bytes on all
  three sources and the frontend rows and output on two further variants.
  Negative cases include incorrect role ancestry, stale equal-typed names,
  malformed node records, wrong dispatch, changes to the guard and source
  positions. The inventory has 368 scoped obligations with theorems and
  189 general questions still open. The six additions refine the pilot.
- 159 Rust library tests, 40 cache-related tests, 26 other linked tests,
  41 pilot and inventory tests, and seven assertion hygiene tests passed.
  See `lib-final.log`, `caches.log`, `linked.log`, `pilot-final.log` and `hygiene.log`.
  The execution cases include checked, `-disable-assert` and unchecked
  release builds. No compiler or vet search budget changed.

- The final audit checked 26,500 declarations including 11,473 theorems.
  All 405 native comparisons, the generated Rust tables and Odin guards,
  the local SDK inventory and the regular command's saved-file replay
  passed. See `audit-final.log`, `scope.log` and `shell-replay.log`.
- Compared the local release before and after the parser record change
  on the `ys[i]` pilot, alternating order over 20 pairs. A cold build used
  a fresh project cache and output directory. A warm build reused both.
  Median milliseconds were 154.57 to 154.27 cold (−0.20%) and 152.73 to
  151.10 warm (−1.07%), both within 5%. All 80 timed builds produced
  identical Odin. See `timings.json`, `compare.log` and `binaries.json`.
  This measures the small pilot only.

**Remaining boundary.** Prove cold frontend agreement, including the
external Odin parser and Rust deserialization, and refine the actual
resolver queries and mutable lowering context to the modeled decisions.
Then establish that the native driver and physical stores implement the
modeled publication and handoff. The source pins and observed executions
do not prove those implementation claims. There is no unconditional
native executable theorem yet.

### Stage 11 indexing, production handoff, December 16, 2026

[Source-to-file check and replay instructions](translation-index.md#source-to-file-check).
The domain check now takes only Thor bytes. For every input in that
domain, `ThorIndexDelivery.preserves` proves the decoded plan produces
a unique modeled delivery and the read recovered from the Odin bytes has
the same behavior. For the three closed files `exact_pair` also proves
that the full observation check accepts exactly one frontend packet and
file delivery, across all supported paths and private salts. This resolves
the earlier fixed-path limitation without changing the Stage 10 reader.
The new proof reduces its edit list first, then proves the resulting
layout identity for symbolic names and paths.

The first comparison of a frontend packet could mistake the declaration
of `ys` for its use in `ys[i]`. Both resolve to the same slot. The revised
checker reconstructs all spans from the input and rejects this change.
The real compiler produced correct code in the tested cases. No changes
to the production binary, PATH, flags or search limits. Mac only.

Validation evidence is under `dist/validation/index-production/`.

- All 41 tests linked to `index-sequence` and all 26 inventory and scope
  tests passed without skips. The 15 pilot tests are included in the 41.
  See `pilot.json` and `linked.json`. Seven assertion hygiene tests passed.
  Execution tests include checked, assertion-disabled and unchecked release
  builds. The file proof covers the checked profile.
- The 30 real invocations exercised five different sources plus a restored
  source, cache hits and misses, disabled caching, certificates, builds and
  runs. Tests inspected the bytes handed to Odin and rejected changes to
  the source packet, runtime, build options, source map and emitted files.
  A spaced negative literal is valid Thor but outside the pilot. The replay
  command reports that distinction. See `outside.log`.
- The ordinary shell resolved `~/Thor/thor`. Both `thor transpile .` and
  `thor build .` produced byte-identical Odin in the test project. The
  saved file passed `python3 -m tools.translation_index`. See `shell.log`
  and `identity.json`.
- Lean checked 25,810 declarations, including 11,223 theorems, and the
  generated Rust tables and Odin guards matched. All 405 compiler
  comparisons agreed. The audit took 201.95 s including the comparisons
  while other tests were running. See `audit.log`. The updated inventory
  counts 362 scoped obligations with theorems and 189 open. The four
  additions concern the pilot. The broader claims remain open.

**Next boundary.** Prove that the real frontend and preceding Rust
branches always supply the recovered packet and take the modeled route.
The observer verifies delivered files. It cannot show that every driver
execution reaches delivery, or that the physical cache and filesystem
always implement the model. General compiler verification remains open.

### Stage 11 goal and roadmap, December 15, 2026

The goal is to prove ahead of time that every valid Thor program produces
Odin preserving its specified behavior. See the [seven-part hybrid plan](translation-hybrid.md)
for the production theorem, reuse estimates and completion tests. Keep
the Stage 10 tools as independent regression checks.

**11A–G signed read pilot implemented and tested on macOS ARM64.**
The general production guarantee is still open. The [pilot review](translation-index.md)
records proof boundaries, binaries and cost. Test evidence is in
`dist/validation/stage-eleven-index`. The selected
path is an ordinary value read from a known slice in `Lower::access`.
Preserve the saved header, one evaluation of each operand, the original
bound location and the independent final native subscript check. The
runtime allows the upper endpoint for slices. An element read must still
trap there. Keep the independent Stage 10 readers unchanged. Older Stage
11 entries below refer to the superseded 9–15 work plan.

- 11A–D. `ThorIndex.lean` checks the saved-view simulation, width, last
  element, empty input and nesting proofs. `ThorIndexBytes.lean` resolves
  three closed source files through the existing reader, including two
  same-typed bindings. The typed model allows arbitrary operand effects.
- 11E. `ThorIndexPlan.lean` checks both the generated and handwritten
  modules. `ThorIndexDecode.lean` proves the encoding in both directions.
  `ThorIndexBridge.lean` checks the shipped signed normalization guard
  and the interpretation of the decoded steps.
- 11F–G. `ThorIndexBridge.package_model` connects the three inputs to the
  helper, modeled delivery and observed call behavior. The original independent
  whole-file equality used a fixed path and salt. Generalizing that equality
  by direct reduction took over three minutes without finishing. The helper
  text theorem is parametric. Real output with the project-specific path and
  salt is tested separately. The frontend, outer dispatch, full Odin reader,
  and live cache and file operations still need production proofs.
- All 168 timed builds preserved the generated Odin files. Worst median
  overhead was +1.05% cold and +1.04% warm. The ordinary `~/Thor/thor`
  command now uses the tested release without changing PATH. The saved
  pilot passed `--whole`. The Rust library passed 159 tests.
- The six local groups started with 6,697 selected tests. Reconcile
  them with the targeted runs using `collect.py workers.json` inside the
  validation directory. The final inventory includes three added tests.
  **6,681 passed, 19 skipped** across 6,700 distinct maintained cases.
  All 39 checks linked to `index-sequence` ran, including 13 new pilot
  tests. The separate 26 inventory and scope checks and seven assertion
  hygiene checks passed. The untested cases require Windows or its SDK
  (17), Linux XDG behavior (one) or fish (one). No remote sessions.
- The first run found a fixture discovery error and a transient crash.
  The rejection test tried to read three groups of valid proof fixtures
  as negative examples. Discovery now checks both halves of each rejection
  pair. The corrected test and the opt-in Finder test passed. In the native
  worker fallback test, macOS reported signal 11 in Odin's LLVM type
  lowering with assertions disabled. The test invokes Odin directly.
  All 13 consecutive reruns passed, including the original configuration.
  The underlying Odin failure remains unexplained. See `odin-summary.json`.
- The Lean 4.37.0 audit took 256.86 seconds with the compiler comparisons.
  It passed 25,281 declarations including 10,966 theorems and all 405
  comparisons. The translation workflow now pins 4.37.0. The older 4.36.0
  exceeded 180 seconds on `ThorIndexBytes.lean`, which took 12.25 seconds
  alone on 4.37.0. No timeouts or compiler search budgets were increased.
  The locally repeated workflow proof command without the compiler
  comparisons passed in 114.87 seconds. The inventory has 358 scoped
  obligations with theorems and 189 open.

**Original follow-up.** Derive the known-slice decision, effective mode and
capture slots from the production frontend. Then connect the complete
printer, cache and handoff to the existing model before expanding the
claim to other classes of indexing. No language change was needed.

### Stage 10 complete for the admitted fragments, 2026-12-15

[Run the example](translation-input.md#check-a-whole-project) or read the
[assumption review](translation-model.md#whole-project-acceptance). Start
any follow-up with the [coverage inventory](translation-coverage.md).
The independent checker remains opt-in.

- [ThorWhole](../../proofs/ThorWhole.lean) derives `Correct request delivered`
  from a successful kernel check. The request chooses the proof family.
  The linked case derives entry and repeated-call agreement from one table
  of providers. Five closed single-file families retain their respective
  judgments. The compile-time reader retains its dependency chain.
- [ThorPipeline](../../proofs/ThorPipeline.lean) adds an eighth family.
  It connects a local or imported scalar `#run` result to a generated
  formatting procedure, including the capture, ordered writes, private
  imports and cleanup. The original source enters the cache model.
- [ThorDelivery](../../proofs/ThorDelivery.lean) relates the full proposal
  to a second enumeration of the private Odin directory. The
  [driver](../../tools/translation_whole.py) checks eligibility, evidence,
  tools, SDK, runtime contracts, resources and the actual application files.
  It rechecks them around an explicit Odin check. The package reader now
  recognizes the SDK formatter import used by the ownership reader.
- Four scoped obligations were added to `emit-certificate`. The inventory
  records 353 modeled obligations and 189 open ones across 94 rules.
  The kernel audit covered 24,282 declarations including 10,499 theorems.
  All 405 compiler comparisons agreed. Generated Rust tables, Odin guards
  and structured buffer proofs passed.
- Verification is opt-in. Completeness, unrestricted composition, the
  correctness of external implementations and a verified OS adapter
  remain open. Reassess the cost of cold Lean module compilation before
  choosing a producer or build policy. Keep the Windows PC offline.
- On this Mac, 151 distinct targeted tests passed across 13 suites, including
  11 [whole-project tests](../../tests/test_translation_whole.py). These
  exercised all eight families, all four compile-time modes, changed inputs
  before and during delivery and invalid evidence. The 30 bundled examples
  each passed ordinary `thor check`. That run measured build compatibility.
- Updated the ordinary `~/Thor/thor` command. It verified the documented
  program in 106.63 seconds including cold Lean module compilation. The
  program ran with checked, assertion-disabled and unchecked release flags.
  A saved three-package translation with the result changed from 6 to 7
  and a recomputed digest was rejected with exit 1. The native help now
  documents `--whole` and resource exhaustion.
- Evidence is in `dist/validation/stage-ten/`. See `tally.json`,
  `audit-final.log`, `all-whole.log`, `examples.json`, `native-fresh.log`,
  `shell-fresh.json` and `shell-changed.json`.

### Stage 9 complete for the admitted helpers and worker protocols, 2026-12-15

Start with the [service examples](translation-input.md#check-generated-helpers),
[native assumptions](translation-model.md#generated-services-and-native-context)
and [parallel model](translation-model.md#parallel-completion). The inventory
now has 349 obligations with theorems and 189 open.

- [ThorServiceInput](../../proofs/ThorServiceInput.lean) checks both complete
  files for decimal interpolation, slice multiplication and big literals.
  [ThorServices](../../proofs/ThorServices.lean) proves agreement on rendering,
  positional values and ordered stateful iteration, including the prefix
  observed before a callback failure.
- [ThorSchedule](../../proofs/ThorSchedule.lean) proves exact per-lane
  histories, completion and progress for arbitrary modeled interleavings.
  [ThorMailbox](../../proofs/ThorMailbox.lean) covers handoff, cancellation
  before send, join and cleanup. Its queue theorem equates a physical ring
  with a list for every finite command history, including delivered values
  before the first error. Native tests exercise allocation failures, partial
  or failed launches, four queue sizes and four queue errors in three modes.
- Fresh projects now check generated support packages just as detached
  certificates do. The [runtime table](../../tools/translation_interfaces.py)
  states the conditions and outcomes for all 25 bundled production units.
  [ThorNames](../../proofs/ThorNames.lean) checks lexical providers for
  unchanged Odin. [ThorTrace](../../proofs/ThorTrace.lean) covers debug hook
  selection. Fixed the compiler suppressing hooks when an unrelated attribute
  value contained a word such as `naked`.
- The kernel audit covered 23,974 declarations including 10,374 theorems.
  All 405 compiler comparisons agreed with Lean. The generated Rust tables,
  Odin guards and structured buffer proofs passed. Lean accepted 42 extra
  compiler outputs and rejected all 42 modified copies.
- The ordinary Mac command resolved to `~/Thor/thor`. It exercised the debug
  fix and ran the comprehension and formatting example in checked,
  assertion-disabled and unchecked release modes. It accepted the documented
  package and rejected a changed multiplier in saved Odin. Linked replay of
  `examples/imports` accounted for 40 Odin groups, checked 171 record fields,
  four dependent defaults and the type-query shim. All 30 examples passed
  `thor check`.
- On this Mac, 516 distinct tests passed across 31 targeted suites with
  no skips. These include 14 [service regressions](../../tests/test_translation_services.py)
  and the 163-test package, workspace, resolution, phase and worker run.
  Logs and JSON evidence are in `dist/validation/stage-nine/`. See
  `tally.json` for the deduplicated list and `audit-ring.log` for the final
  kernel audit.

**Open boundaries.** The exact file reader accepts three closed grammars.
The native contracts assume the stated SDK and allocator behavior. The
parallel results require independent effects, terminating callbacks and
progress of started threads. General extraction of arbitrary helper bodies
and proof of the runtime implementations remain open. Windows stayed offline.

**Handoff to [Stage 10](translation-completion.md#10-establish-one-whole-project-soundness-theorem).**
Bind file and package proofs, the generated helpers, reachable native
contracts and the exact inputs to Odin into one acceptance theorem.
Reassess coverage and release policy after Stage 10.

### Stage 8 complete for the admitted compile-time forms, 2026-12-15

Start with the [runnable example](translation-input.md#check-compile-time-results)
and the [proof boundaries](translation-model.md#compile-time-evaluation-and-reuse).
The inventory adds nine scoped obligations across all four phase families.
It now tracks 339 obligations with theorems and 189 open. Ordinary builds
still use the native evaluator. Lean runs on request.

- [ThorFresh](../../proofs/ThorFresh.lean) compares source calls with
  independent execution, including the first matching alternative,
  arbitrary nesting of the supported selectors, mandatory demand and
  selected failure. [ThorRunParse](../../proofs/ThorRunParse.lean) reads
  the actual source and records call spans.
- [ThorRunOutput](../../proofs/ThorRunOutput.lean) checks the selected
  site, the complete Odin emission and the indices used for reconstruction.
  [ThorRunInput](../../proofs/ThorRunInput.lean) ties that same job to
  canonical values and independent fresh allocations.
- [ThorReuse](../../proofs/ThorReuse.lean) proves equality of checked
  reuse and fresh results for any candidate and any finite modeled
  history. [ThorRunPackage](../../proofs/ThorRunPackage.lean) checks
  local import chains, call unwinding, loaded bytes and file presence.
- Fixed the scheduler treating an early default as an immediate match,
  skipping inner guards after admitting an outer arm, and eagerly
  evaluating later comma-separated alternatives. Each isolated test
  of an alternative has its own dependency roots and request identity.
  Literal lists keep the single-helper path.
- [Native regressions](../../tests/test_comptime_switch_order.py) cover
  checked and unchecked execution, skipped and required failures,
  cache reuse, statement and value switches and nested control.
  [Proof regressions](../../tests/test_translation_phase.py) exercise
  all 192 policy settings, actual cache values, modified byte streams,
  stale resources, interruptions and repeated allocations.
- On this Mac, 523 distinct tests passed across 36 targeted suites
  during the stage, with no skips. The final release runs included all
  21 phase proof tests, 66 switch tests and 113 mode, scheduling and
  cache tests. The kernel audit checked 23,205 declarations including
  10,003 theorems. All 405 compiler comparisons agreed with Lean.
  The generated Rust tables, Odin guards, structured buffer proofs,
  inventory, README and assertion hygiene checks passed.
- The ordinary Mac command resolved to `~/Thor/thor`. It ran the nested
  switch and comma-list regression in checked, assertion-disabled and
  unchecked release modes. All 30 bundled examples passed `thor check`.
  Verification accepted the documented package and rejected the saved
  output with the folded result changed from 15 to 5. Logs, counts and
  JSON results are in `dist/validation/stage-eight/`.

**Open boundaries.** These proofs assume faithful discovery and capture,
the stated runtime interfaces and successful allocations. The checker
derives admitted results independently. Native evaluation processes,
physical caches, other value shapes, arbitrary dependency graphs and
complete diagnostic correspondence remain open. Windows stayed offline.

**Handoff to Stage 9** with [generated helpers, packages and worker behavior](translation-completion.md#9-verify-generated-helpers-packages-and-worker-behavior).
Start from the runtime interfaces used in the stage 8 output proof.

### Stage 7 complete for the admitted static checks, 2026-12-15

Start with the [contract example](translation-input.md#check-ownership-contracts)
and [formal scope](translation-model.md#mandatory-checks-and-erasure).
All 16 families have scoped obligations. A seventeenth links a checked
function to the caller state for the same invocation. The inventory now
lists 330 obligations with theorems and 189 open across all stages.
Ordinary builds still perform their own checks. Lean runs on request.

- [ThorDuties](../../proofs/ThorDuties.lean) compares each body path with
  the promise at the returned status, even for unused declarations.
  [ThorChecks](../../proofs/ThorChecks.lean) covers lexical settings,
  reachable allocations, worker joins and shared guards.
- [ThorStaticParse](../../proofs/ThorStaticParse.lean) and
  [ThorCaller](../../proofs/ThorCaller.lean) recover the declaration,
  effects and caller from source bytes. [ThorStatic](../../proofs/ThorStatic.lean)
  uses the same decision for rejection and preservation.
  [ThorStaticInput](../../proofs/ThorStaticInput.lean) checks exact output
  bytes for a file or singleton package. [ThorCheckedFn](../../proofs/ThorCheckedFn.lean)
  derives the pure clone precondition from the reached heap through
  forwarding calls.
- Fixed verification preflight dropping semantic profile flags and
  package discovery misclassifying `thor:pure` and `thor:workers`.
  Corrected the formal policy for global bounds and type-check switches.
  Checked emitted LLVM in five configurations, including local overrides.
- [Stage 7 regressions](../../tests/test_translation_static.py) include
  160 permission combinations, 36 conditional exits, altered Odin, and
  15 diagnostic cases with checked source positions and nine execution
  cases. Both sets ran in checked, assertion-disabled and unchecked release builds.
- 507 distinct targeted tests passed. One cross-target test for inactive
  configurations needs the Windows SDK and was skipped. The kernel audit
  checked 22,160 declarations including 9,633 theorems. All 405 model
  comparisons agreed. Generated Rust tables, Odin guards, structured
  buffer proofs, assertion hygiene and the coverage inventory passed.
- The ordinary Mac shell resolved `thor` to `~/Thor/thor`. It accepted
  the documented file and unchecked package, built and ran the example,
  rejected a saved Odin assignment changed to `nil`, and diagnosed the
  wrong cleanup in a regular build. Local logs and JSON results are in
  `dist/validation/stage-seven/`. The Windows PC stayed offline.

**Open boundaries.** Source replay covers specific direct calls, tables
and worker forms. General extraction of callback targets, arbitrary field
and control flow, runtime synchronization and the safety of all checked
functions remain open. The library interfaces are assumptions.

**Handoff from Stage 7** to [compile-time evaluation and reuse](translation-completion.md#8-prove-compile-time-evaluation-and-reuse).
Connect fresh and cached results to the same inputs and settings.

### Stage 6 complete for the admitted storage model, 2026-12-15

Start with the [runnable example](translation-input.md#check-storage-across-calls)
and [proof boundaries](translation-model.md#storage-across-calls).
Each of the eight rule families has a new scoped obligation. The broader
obligations for general source coverage and composition stay open.
Ordinary builds run the scoped checker. Only opt-in translation verification
uses Lean.

- [ThorLive](../../proofs/ThorLive.lean) permits sparse renaming of
  lifetime identities. It preserves aliases, the live heap, projected
  ranges and permissions. [ThorHandoff](../../proofs/ThorHandoff.lean)
  covers nested result occurrences, the named-owner ledger, repeated
  references, release before promotion and partial allocation.
- [ThorLifetime](../../proofs/ThorLifetime.lean) connects the scalar
  frame boundaries to a borrowed input and fresh owned result. It checks
  caller observations through forwarding chains, moves, relocation,
  temporary use and cleanup. [ThorUnwind](../../proofs/ThorUnwind.lean)
  derives the release order from the executed source prefix. It also proves
  heap restoration after an explicitly recoverable failed allocation.
- [Reader](../../proofs/ThorOwnerParse.lean) and [output check](../../proofs/ThorOwnerInput.lean)
  bind the actual bytes for the listed slice and formatting forms.
  Renaming a private allocator capture is allowed. Sharing it across two
  declarations, changing the source view or returning a different binding
  fails replay. The [tests](../../tests/test_translation_owners.py) include
  56 intervals checked against independent expectations and native output
  in checked, assertion-disabled and unchecked release builds.
- Fixed a false double-cleanup diagnostic for scoped `pure.clone` through
  generic helpers. [Scoped analysis](../../rust/src/scoped.rs) now uses
  the substitutions for the current call and restores the caller's
  bindings on return. A generic alias still fails. Reproduced the original
  failure with the previous binary. Alternating 18 warm `thor check`
  measurements per binary on 64 concrete scoped calls gave medians of
  115.1 ms before and 112.4 ms after. This is a local smoke benchmark.
- The staged driver now recognizes libraries under the actual `THOR_ROOT`.
  It continues to reject extra user source units. The package reader
  tracks the scoped runtime dependency. The Mac shell resolved `thor`
  to `~/Thor/thor`. It passed the generic build, run, file replay in
  checked and unchecked profiles and singleton package replay. It rejected
  the borrowed variant and altered saved Odin.
- 476 distinct targeted tests passed with no skips. This includes
  19 ownership replay tests, 84 prior translation tests, 43 semantics,
  inventory and assertion checks and 330 compiler, TLS, debugger and
  vet tests. Lean audited 20,981 declarations including 9,198 theorems.
  All 405 comparison cases and the generated tables and guards agreed. Evidence is under `dist/validation/stage-six/`. Testing
  stayed local on this Mac.

**Handoff from Stage 6** with mandatory static checks and ownership contracts.
Keep the proof of accepted translations distinct from the justification
for each rejected program. The Stage 6 model assumes valid caller storage,
the semantics of runtime templates and a correct named-owner ledger for
general results. Nested ownership trees and partial failure have model
evidence beyond the reader's flat slice grammar. The new generic clone
case has native regression coverage. Arbitrary polymorphic wrapper
translation is still open.

### Stage 5 complete for the admitted scalar call model, 2026-12-15

Start with the [reproducible example](translation-input.md#check-scalar-calls)
and [proof boundaries](translation-model.md#specialized-calls-and-recursion).
The seven call families have one more scoped, replayable obligation each.
The ordinary shell command uses the same files on this Mac.

- [Resolution](../../proofs/ThorCalls.lean) derives concrete procedure
  instances from the fixed declarations. Retain the enclosing specialization,
  call site, actual callback, selected declaration, purity and ordered slots.
  A missing body cannot close the graph. Checked nil is a separate case.
- [Frames](../../proofs/ThorFrames.lean) relate recursive source lookup
  to emitted continuations for all step counts. With the same initial
  state, locals, values, suspended work, traps and traces agree. The
  divergence example grows a stack without assuming a depth limit.
- [Parsing](../../proofs/ThorCallParse.lean) and
  [reconstruction](../../proofs/ThorCallInput.lean) cover a single file or
  singleton package. Corrected normalized caller text, original grouping,
  insertion before trailing trivia, compact lifted signatures, spaced
  query operands and stable reduction of multiple edits in the kernel.
  General generic operators that require a separate generated record
  helper stay outside this production.
- [Regression tests](../../tests/test_translation_calls.py) include
  swapped callbacks of equal type, cross-instance evidence reuse, changed
  comparisons, output slots and helper operands, incorrect metadata,
  mutual recursion and guarded nil dispatch. The native grid checks
  180 results per build mode against both execution models and an
  independent arithmetic reference. Checked, assertion-disabled and
  unchecked release results agree.
- 226 distinct targeted tests passed on the Mac. These comprise 23 call
  tests, 61 prior reader and evaluation tests, 43 inventory, semantics and
  assertion checks, and 99 compiler and TLS cases. Lean audited 20,088
  declarations including 8,792 theorems. All generated decisions and 405
  comparison cases matched. The shell resolved `thor` to `~/Thor/thor`,
  accepted the checked package and unchecked file, and rejected a changed
  argument in saved Odin. Evidence is local under
  `dist/validation/stage-five/`. No Windows access was used.

**Resume at Stage 6** with storage across calls. Start from
`ThorFrames.crossing` and `restore`. Carry the alias and live-storage
relation through a returned owner, including scratch promotion and
cleanup. The byte check covers generic procedures and monomorphic pure
functions. Polymorphic pure functions have graph coverage with storage
wrappers still to connect. The wider type and import surface remains
open in the [inventory](translation-coverage.md).

### Stage 4 complete for the admitted expression and control model, 2026-12-15

Start with [structured control](translation-input.md#check-structured-control)
and the [model boundary](translation-model.md#structured-control-and-infinite-execution).
The ordinary shell command on this Mac uses these files. No Windows work
or remote tests were involved.

- [ThorValues](../../proofs/ThorValues.lean) checks integer interpretation,
  signed exponents, dyadic rounding and float dispatch, record padding,
  byte repetition, concatenation and reductions. [ThorTree](../../proofs/ThorTree.lean)
  derives expression equivalence for arbitrary nesting and any continuation.
  The optional status projection agrees with the ordered result mask.
- [ThorSteps](../../proofs/ThorSteps.lean) proves agreement of effectful
  plans by induction on blocks. Every execution prefix agrees, including
  the final state after a trap or an early return. The infinite path
  characterization and a constructive looping example need no trip limit.
  An incomplete primitive stays incomplete.
- [ThorStructured](../../proofs/ThorStructured.lean) verifies a closed
  signed-integer file or singleton package against all emitted bytes.
  It checks the validator and scratch prelude of admitted scalar functions.
  Fixed the new reader's handling of switch prefixes without imports,
  captures of mutable variables, scope placement of local helpers and
  file-wide loop marker numbering. Saved the failure status before
  cleanup in the promoted-result model.
- The [inventory](translation-coverage.md) adds one obligation for each
  of the 20 Stage 4 rule families. Ten of these new obligations also have
  structured byte replay. See the table for the individual obligations.
  Earlier site checks retain their own scopes. A scoped proof cannot
  certify an arbitrary program or an unrecognized helper.
- The [new regressions](../../tests/test_translation_structured.py) include
  negative translations and 462 model, native and independent arithmetic
  comparisons per build mode. The 16 additional composition probes matched
  after correcting the reader. Checked, assertion-disabled and unchecked
  release observations agree. The machine reports and shell results live
  locally under `dist/validation/stage-four/`.
- All 230 distinct targeted tests passed. This includes 16 structured
  tests, 45 existing input and evaluation tests, 43 inventory, semantics
  and assertion checks and 126 native language cases. Lean audited
  18,684 declarations including 8,233 theorems. The normal command
  resolved to `~/Thor/thor`, accepted the documented example and the
  nested-loop and local-selector combination, and rejected the altered
  comparison and capture in saved output.

| Stage 4 evidence | Families |
| --- | --- |
| Added structured file checks | `eval-exit`, `eval-defer`, `expr-array`, `expr-ternary`, `expr-power`, `expr-extrema`, `loop-typed`, `switch-result`, `switch-compare`, `fn-tail` |
| Added model proof with existing narrower site or program checks | `expr-membership`, `expr-interval`, `expr-repeat`, `expr-concat`, `expr-struct`, `switch-skip`, `optional-panic`, `optional-list`, `optional-return` |
| Numeric model only | `emit-conversion` has the finite dyadic rounding argument. Proving selection of the correct generic conversion and binding it to the output remains open. |

**Stage 4 handoff.** Continue with resolved calls. Prove the call boundary before
using a callee's behavior in place of an atomic outcome. Include divergence
inside calls, generic substitution and callback targets. Retain the current
assumptions about inherited Odin and runtime primitives, and require a
checked file derivation before extending the byte-level claim.

### Stage 3 complete for the checked assignment grammar, 2026-12-15

Use [the assignment example](translation-input.md#check-evaluation-and-stores)
with `thor verify-translation . --evaluation --json` in place of the
operand-only check. This opt-in mode applies to an admitted file or package
on a supported 64-bit host. All validation here ran on this Mac.

- [ThorEvaluation](../../proofs/ThorEvaluation.lean) derives the child
  simulation from the typed terms. `saved_cell`, `assignment` and
  `rebind` prove when addresses are captured and where the stores go.
  `schedule` and `stopped_at` isolate any occurrence in a list.
  Conditional execution, projection, call frames and stores compose over
  the admitted operations. Theorems cover every call depth, with explicit
  incomplete outcomes at the cutoff.
- [The byte reader](../../proofs/ThorInput.lean) now handles half-open
  slices and short-circuit equality chains with a single early return.
  Fixed two reader errors. Sort helper definitions by bytes and admit a
  metadata import for calls even when no indexing helper is needed.
  Runtime negation uses signed 64-bit arithmetic including the minimum.
- [Regression tests](../../tests/test_translation_evaluation.py) reject a
  late address capture, a duplicated identity call and a write after a
  return. Both evaluators passed 864 comparisons in total against an
  independent Python oracle. All 96 valid alias combinations passed
  natively in checked, assertions-disabled and unchecked release builds.
  Concrete observations use executable Lean checks. The general proofs
  and the actual input derivations still use the kernel.
- The local kernel audit checked 17,455 declarations including 7,700
  theorems. All 405 compiler comparisons and generated tables and guards
  agreed. All 35 new handwritten theorems link to seven additional
  obligations across the six stage 3 rules. The inventory tracks 467
  scoped obligations, 278 with theorem links, 181 with replay links and
  52 with composition links. Those counts overlap. The 189 broader
  obligations remain open. The SDK check covers 323 case contracts.
- The user's zsh resolved `thor` to `~/Thor/thor`. Its updated proof
  tools accepted fresh and saved package output and the checked and
  unchecked single-file runs. A substituted call of the same type
  returned `mismatch` and exit 1. Four incompatible scope selections
  returned exit 2. The compiler binary and PATH are unchanged.
- All 99 targeted tests passed without skips. These comprise 16 new
  evaluation and native tests, 29 file and package tests, 11 translation
  site tests and 43 inventory, semantics and assertion checks. The tests
  are indexed in `dist/validation/stage-three/tested.json` alongside the
  local logs, CLI evidence and previous proof-tool files.

**Next boundary.** Continue with the [stage 4 expression and control-flow
work](translation-completion.md#4-close-expression-and-control-flow-composition).
Start with nested value-producing choices, keeping the link from file bytes
through typed operations to execution. The current proof uses the semantics
of the recognized Odin templates, including the normalization contract.
General Odin parsing, runtime implementation, arbitrary nesting, termination
and compiler-wide coverage remain separate work.

### Stage 2 complete for the first assignment grammar, 2026-12-15

Use the [package example](translation-input.md#check-a-package) to resume.
`thor verify-translation . --operands` checks the current host package or
a saved candidate directory. The single-file form remains available.
All work here ran on this Mac. No other computer is required for replay.

- [ThorPackage](../../proofs/ThorPackage.lean) derives selected members,
  namespaces, typed slots, procedure identities, literal resources, static
  storage and expected Odin from source bytes. `active_image` connects a
  successful check to a specific source file, typed plan and Odin image.
  `determines` prevents the candidate from choosing a different plan.
- [The driver](../../tools/translation_package.py) checks actual directory
  membership and rechecks file, resource and support-package observations
  after kernel replay. The artifact reader now catches omitted or repeated
  simple promotions and checks the collection root for SDK overlays.
- [Package regressions](../../tests/test_translation_package.py) cover
  same-signature procedures, selective, blank and wildcard imports, using,
  captured bounds, stale inputs, status codes and changes to both sides.
  The [file regressions](../../tests/test_translation_input.py) include
  comments, static literals, read-only copies and malformed tokens.
- The 94-rule inventory now has 460 scoped obligations, 271 with theorem
  links, 174 with replay links and 47 with composition links. The counts
  overlap. 189 general obligations remain open. The 323 case contracts
  and 106,640 implementation sites did not change.
- The final kernel audit covered 16,787 declarations including 7,378
  theorems. All four generated Rust tables, the Odin guards and 405
  comparisons with the local release compiler agreed. The review indexes
  660 handwritten claims, including 16 new package theorems. All 16 link
  to scoped obligations.
- 110 distinct targeted tests passed. These cover 29 file and package
  tests, 32 structure and certificate tests, six workspace cases and
  43 inventory, semantics and assertion checks. Batch artifact and named
  result replay now reject source changes during the proof. The host
  artifact inventory and applicable resource, SDK and literal origin
  checks passed on all 30 bundled examples (36 active files). These
  application checks do not establish behavioral equivalence.
- The reference, SDK, review and case checks passed. The normal zsh
  command resolved to `~/Thor/thor`. With the updated proof tools it
  accepted the documented two-file example, its saved Odin and the
  single-file rebind case. Substituting a same-signature call in the
  generated helper returned `mismatch` and exit 1. The release compiler
  binary and PATH are unchanged. Local logs are under
  `dist/validation/stage-two/`.

**Next boundary.** Stage 3 can use the typed operations for the header
replacement and parallel assignment in `REBIND`. Prove evaluation order,
normalization, aliasing and writes from those operations. Preserve the
original byte link for every grammar extension. Wider project replay still
depends on the host, frontend, projections and library contracts described
in [input evidence](translation-input.md#broader-inputs-and-assumptions).

### Stage 1 complete for the reviewed language, 2026-12-15

Use the [eight-step release roadmap](translation-release.md) through stage 10,
then reassess. The figures below are historical.

- The [case inventory](translation-cases.json) now records 323 cases across
  all 94 rules. Each case states its meaning and links to the applicable
  judgments, rejection conditions and named open obligations. The
  [review guide](translation-review.md#stage-1-scope) shows how to inspect
  a case and explains the six remaining trust assumptions.
- Checked 90 SDK syntax variants, 118 token kinds, 83 reader forms, five
  flags, 31 infix or conditional operators, 182 documented annotation and
  option names, nine ownership clauses and 57 basic declarations. The
  68 ordered rendering statements include seven outside the earlier
  61 dispatch entries. The audit checks 106,640 implementation sites in
  336 files within a 438-file review. Sites indicate where to inspect.
  They are neither distinct language rules nor successful proofs.
- Verification on this Mac passed 43 tests across `test_translation_scope`,
  `test_translation_coverage`, `test_semantics` and `test_assertion_hygiene`.
  The SDK comparison, language reference check, semantic inventory review,
  case lookup and site export passed. CI now checks the selected Odin
  source revision. No Windows run, compiler change or new Lean result
  was part of this checkpoint.
- At stage 1 the proof inventory had 450 scoped obligations. 261 have theorem
  links, 164 have replay links and 47 have composition links. These counts
  overlap. 189 remain open. The earlier kernel audit checked 16,276
  declarations including 7,244 theorems. Of 644 handwritten theorems,
  429 have direct rule links and 215 support other work.
- Reopen stage 1 if a new form, helper, configuration, branch or source
  changes the inventory. Review both the source and the case assignments.
  A successful inventory check cannot establish their semantic accuracy.

### Before the package reader

The [input evidence](translation-input.md) covers an independent Lean byte
reader for a restricted assignment grammar, including direct operands,
reconstructed address/load helpers and replacement of a captured header.
General projects still rely on host selection, frontend and projection
assumptions. Extend independent derivations for actual input and output
bytes, bindings, types, permissions and locations. Keep the `REBIND` example
in `tests/test_translation_input.py` as a regression. Do not let the
producer supply the meaning of an operand or helper as a premise.

The earlier certificate rerun on this Mac matched all 52 previous outcomes.
The 17 verified and 35 unsupported results are application regressions only.
The ordinary shell command accepted the byte proof for the rebind fixture
and verified 124 groups in `examples/slice_access` under the project assumptions.

### Language coverage, 2026-12-15

Start with [verification by obligation](translation-coverage.md) and the
[review procedure](translation-review.md). Track each language obligation
and its assumptions. Application counts below are regression checks.

- The inventory has 94 rules and 442 obligations. Of these, 253 link to
  scoped theorems and 189 describe open work. 77 rules have some theorem
  evidence and 17 have none. The audit classifies 628 named handwritten
  theorems, 413 with rule links and 215 supporting other work.
- 156 obligations have replay links, including four that only check input.
  47 have composition links. 28 have both output replay and composition
  evidence on the same obligation. Even these can depend on unproved
  premises. No rule has an exhaustive end-to-end claim.
- The review manifest records 434 source files, 80 syntax tags, 51
  functions in `lower.rs`, 37 lowering modules and 61 outer dispatch
  choices. Changes require review even inside an existing template.
  Nested choices still need manual inspection. Inspect a single rule with
  `python3 tools/check_semantics.py --rule index-sequence` or export the
  entire cross-reference with `python3 tools/check_semantics.py --json`.
- Fixed a model omission. `ThorSemantics.Agree` now compares saved slice
  spans. Restoring the previous relation failed three negative controls
  for offset, length and permissions. No compiler miscompilation was
  established. `validated_sim` relates site translations with different
  private scalar temporaries under a premise on operand evaluation.
  `composed_sim` handles branches and cleanup. `sim_loop` extends related
  tests, bodies and post actions through every finite observation depth,
  including labeled jumps.
- The Lean audit passed for 15,484 declarations including 6,938 theorems.
  67 distinct targeted regression and hygiene tests passed across runs.
  The 394 tests linked in the inventory were checked for existence.
  This pass did not run all 394.
  In an ordinary shell, `thor verify-translation . --json` verified all
  124 Odin groups in `slice_access`. Separate site replay checked 21 sites
  in a mixed fixture and used the stronger theorem at 20 sites. No
  whole-project claim follows from the mixed fixture.
- Two checked macOS ARM64 normal-mode runs reproduced all 52 previous
  translation verdicts and unsupported reasons. Only the `bin_tree`
  certificate digest changed between runs. Its source modification time
  falls between them. Twelve subsequent emissions gave the same new digest.
  The local validation logs are under `dist/validation/obligations/`.

**Next proof boundary.** Derive the operand premise from actual computed
places, starting with `emit-assignment` and `index-sequence`. Include
overlapping targets, later operands that change the base and abrupt exits.
Then connect distinct generic specializations and returned owners across
calls. Keep changes general and exercise incorrect translations too.

### Application regression baseline

[Saved callback and runtime evidence](#saved-callback-and-runtime-evidence)
now covers the same 17 of 52 projects as fresh linked replay on this Mac
in normal mode. The [new host report](translation-runtime-results.json)
records the two saved runs, the fresh comparison and the 35 shared
unsupported cases. The [five-step roadmap](translation-certificates.md)
describes the proof boundary. Keep both verification paths.

**Stage 15 remains partially complete.** On macOS ARM64, 17 of the 52
projects now pass linked translation and paired name and type checks in
each compile-time mode. All 52 pass graph and interval checks. The last
Ubuntu ARM64 run covered the earlier 15 projects. A separate check covers
34 bare returns in 25 procedures across ten applications on this Mac.
See the [current results](#stage-15-named-value-results), [corpus
report](translation-corpus.json) and [model
assumptions](translation-model.md#named-aggregate-returns).
Keep 15.3 and 15.4 open. Stay off the Windows PC.

## First stage 15 checkpoint

**Stage 15 local review complete, with two original exit criteria open.**
All 52 host projects passed application graph and byte-interval checks.
13 have linked translation proofs in each mode, and 39 still have unsupported
behavioral obligations. See the [review](#stage-15-local-review), [proof
boundaries](translation-model.md#whole-project-replay) and [corpus
report](translation-corpus.json). Native runs on other platforms and full
semantic coverage are outstanding. Do not advance to stage 16 automatically.

## Stage 14 checkpoint

**Stage 14 passed the local regression and corpus gates.** See the
[review](#stage-14-final-review), [interface assumptions](translation-model.md#libraries-and-external-interfaces)
and [corpus report](translation-corpus.json). All 52 projects have complete
structural accounting. The same 13 translations verify in every mode.
The 39 unsupported projects still have open obligations for stage 15.

## Stage 14 starting point

The initial Stage 14 review on macOS ARM64 found missing
interface evidence on the closed classifier route and incomplete accounting
of imports from generated support files. Both were addressed before the
final corpus replay.

## Stage 13 checkpoint

**Stage 13 is complete for the modeled rules.** See the
[final review](#stage-13-final-review), [proof boundaries](translation-model.md#compile-time-evaluation-and-replay)
and [corpus report](translation-corpus.json). All 52 projects retain their
Stage 12 verdicts in every mode. Stage 14 is the next step when requested.

## Stage 12 checkpoint

**Stage 12 is complete for the modeled rules.** See the
[final review](#stage-12-final-review) and [corpus report](translation-corpus.json).
All 52 projects have structural accounting. In every mode, 13 have linked
translation proofs with paired resolution and 39 remain unsupported.
The new joint safety theorem is checked on four independent fixtures.
Entries below record the intervening
work and the limits of each claim.

## Earlier checkpoint on December 14, 2026

[Corpus report](translation-corpus.json) and [remaining work by step](translation-roadmap.md#evidence-and-outstanding-work-by-step).
The checked run accounted for 52 projects, 64 active files, 517,445 bytes
and 68,043 nodes. The linked matrix ran all 52 projects twice in each of
four compile-time modes. Each pass produced the same nine conditional
successes and 43 unsupported results, with no mismatches, errors or timeouts.
The batch exit code was 2 for incomplete coverage.

- The linked successes were comptime_modes, implicit_returns, imports,
  no_alloc, no_alloc_io, or-else-lists, publish, scoped_owners and the local
  empty project. The extra resolution check passed for comptime_modes,
  no_alloc and empty. The report lists the other six obligations individually.
- The separate closed-buffer certificate passed on the independent move,
  cleared and owners fixtures. It did not cover any of the nine corpus
  programs. The ordinary shell command also reported the owners certificate.
- The first normal-mode pass took 52.76 s after 45.44 s of setup. Repeating it took
  16.95 s, including fresh project extraction. All 21 scripts were reused.
  Across the full matrix the checker ran 75 scripts and reused 93.
  Ordinary builds invoke none of the verification code. Five isolated
  pairs on comptime_modes measured medians of 1.26 s and 0.33 s with other
  checks running. These are observations, not a controlled comparison.

### Test evidence and restart commands

All 75 translation tests and 9 semantics tests passed across the recorded
runs, including reruns of the changed cases. The separate assertion hygiene
run passed all 7 tests. The 285 links are inventory entries, not a claim of
running every test they name. This was a focused validation pass on macOS.
The final review included both `test_generated_compositions` and
`test_kernel_projects` after the correction to nested demand.

To reproduce the checks from the worktree root with the development
compiler built, choose a fresh output directory. The last command uses
the locations on this Mac. It will return 2 if any row is unsupported.

```sh
out="$(mktemp -d)"
python3 tools/check_semantics.py
python3 tools/check_vet_proof.py --compiler "$PWD/rust/target/release/thor-rust"
python3 tools/test_compiler.py --match 'tests\.test_(translation_.*|semantics)\.' --output "$out/tests.json"
python3 -m unittest tests.test_assertion_hygiene
python3 - "$out" <<'PYTHON'
import json, subprocess, sys
from pathlib import Path
rows = json.loads(Path('docs/validation/translation-corpus.json').read_text())['projects']
paths = [Path.home() / 'Code/Thor' / name[6:] if name.startswith('local/') else Path(name)
         for name in (r['project'] for r in rows)]
if len(paths) != 52 or not all(p.is_dir() for p in paths):
    raise SystemExit('Check the project locations before replay')
raise SystemExit(subprocess.call([
    sys.executable, 'tools/translation_matrix.py', '--repeat', '2',
    '--comptime', 'normal', '--comptime', 'required', '--comptime', 'aggressive',
    '--comptime', 'override', '--output', str(Path(sys.argv[1]) / 'matrix.jsonl'), *map(str,paths)]))
PYTHON
```

## Recovery on December 14, 2026

- The last documented milestone was stage 9. Saved results under
  `dist/validation/translation-9/` show all 52 source trees accounted for,
  8 whole translations verified, 44 unsupported, and 53 translation tests passing.
- Stage 10 was in progress. `ThorNames`, `ThorIdentity`, `ThorDispatch` and
  the corresponding Python readers were present. The 13 resolution tests and
  284 related regressions passed in the previous session. The last project
  experiment compared names and types in three inherited bodies and returned
  pending for a rewritten project. The paired reader was newer than the
  ordinary command's installed tools.
- Fresh logs go under `dist/validation/translation-resume/`. Keep structural,
  local rewrite and full project results distinct. Preserve actual failures
  and unsupported results when updating the roadmap.

## How to read the results

The linked check uses the shared type and runtime assumptions described in the
model review. The extra resolution and closed-buffer checks have independent
verdicts. None of these is a general verifier for user programs.

## Stage 10 review

- Grammar and resolution suite passed 26 cases. The source reader now resolves
  recursive static local procedures without making ordinary initializers
  self-referential. The paired reader checks a real three-file package and an
  array initializer. Lean distinguishes outer fn erasure from changing a
  callback or calling convention.
- The 10b corpus run accounted for 52 projects (16.87 s) and verified the
  same 8 translations (41.69 s with proof dependencies prepared). Only
  no_alloc additionally passed the independent resolution replay. The other
  seven use imports, phase replacements, fallback or owner helpers without a
  complete projection. Keep them conditional on the shared environment.
- Next, stage 11. Add nested expression composition and extend project replay.

## Stage 11 review

- ThorNested proves composition of unary and binary operations on ordered
  cells, branches, comprehensions and saved views through cleanup. A subscript
  that relocates the storage invalidates the saved view. A capacity-preserving
  append leaves the old length intact. The Lean fixture checks both outcomes,
  operand order and skipped work. Left-hand literal addition and multiplication
  now replay on real source and Odin, including nested compile-time calls.
- 52 accounted (16.17 s), 8 verified under assumptions (44.26 s), 44 unsupported.
  The expression model does not reconstruct every set, record, callback or
  structural type from tokens. Stage 12 uses the existing Body representation.

## Stage 12 review

- ThorSafety.linked now checks the same main as the linked translation.
  Distinct bindings, an empty starting heap, successful allocation and a scalar
  output sink are required. Every append can move or stay. Both move and
  cleared earned the additional certificate. A stale view, duplicate drop,
  missing cleanup, invalid index, opaque statement or work stop does not.
  Model coverage does not imply an arbitrary fn or vet safety theorem.
- 52 accounted (17.26 s), 8 conditional translation checks (43.27 s).
  The four earlier translation test modules passed 31 tests. Continue
  with the phase and callback reader, including changed validators.

## Stage 13 review

- A generic fn forwarding an int to a known pure formula can be replayed
  at #run. Both definitions, guarded specialization, type-library fingerprints,
  scratch, promotion, call, exact literal and witness occur in the ledgers.
  The model and width checks passed. The real implicit_returns example
  raised conditional coverage to 9 of 52 (43.02 s), with 52 source trees
  accounted (17.07 s). Arbitrary generic execution, arbitrary-precision
  arithmetic and unrestricted compile-time heaps are still open.

## Stage 14 review

- Direct interfaces now carry a versioned source digest or a missing/foreign
  obligation. Site reports include argument byte spans. ThorParallel proves
  partition coverage and disjointness, bounds, and the failure fallback
  equations. The host scheduler, native joins, synchronization and dependency
  implementations are trusted. Raylib calls require a contract.
- 52 accounted (17.48 s), 9 conditional translations (46.86 s). The
  interface, shadowing and validator regressions are in the library and
  composition suites. Continue with shared edges and incremental replay.

## Stage 15 review, December 14

- The linked checker now follows shared, transitive imports in the supported
  package layout. Dependencies precede their users. The four-package diamond
  fixture includes an inherited Odin file. Tests change an edge, omit files,
  change a declaration, and compare actual native behavior in three builds.
- Initial replay covered all four compile-time modes. In each mode 9 of 52
  projects passed the conditional linked check. All other 43 were unsupported.
  Exact-script reuse repeated 19 successful checks on the second normal pass
  without reusing source or output inventories. A failure is never memoized.
- A review after the first run added independent resolution of folded integer
  calls, fixed lengths supplied by checked constants and qualified runtime
  imports. It also added a safety check for cloned buffers and a proof
  covering worker count and the two distinct storage failure cases.
- The old mixed-source test expected a blanket refusal for Odin. The actual
  compiler copies ignored files too. The linked reader now compares header
  selection to the frontend, checks that excluded bodies are empty in the
  frontend inventory, checks the output bytes and reports the exclusions.
  Removing an exclusion from a candidate is a regression case.
- For restart, final matrix logs are in `dist/validation/translation-resume/15/`.
  Read `reviewed.jsonl` and `structure.json`. The long-running checks write to
  `reviewed-audit.log`, `check-reviewed.log`, `phase-final.log`, `final2.log`,
  `lastcomposition.log`, `lastlibrary.log` and `lastprogram.log` one directory
  above. A file ending mid-test is not a pass.

### Last review of the language definitions

A generated example failed in required mode. For
`#run outer(inner(71))` with two pure integer functions, the checker
expected the inner call in the type witness to remain unfolded. The
compiler correctly folded the inner call too. The same inner fn outside a
required expression can stay at runtime. An ordinary proc in the witness
can remain a call even if an enclosing #run requires its result.

The context is now derived in Lean, including through an intervening proc.
`ThorEval.demand_identity` proves that deriving it preserves the source
rendering, declaration dependencies and value. `Body.linked` requires a
consistent context. The project reader unwraps nested type witnesses at
matched depths. The new test generates 16 combinations of operand order,
implicit and explicit returns and evaluation modes, changes the result
of each in turn, and requires Lean to prove rejection. The native outputs
are compared to separate arithmetic expectations in three configurations.
The command resolved as `~/Thor/thor`. From the nested project, it reported
`verified` and resolved both calls in required mode.

### Remaining proof boundary

The [rule inventory](../semantics.json) contains 84 rules and 285 distinct
linked tests. 61 rules have at least one Lean entry, 35 have project replay
for at least one fragment and 23 have no Lean entry yet. These counts
describe evidence, not percentages of the language proved correct.
The Lean audit examined 8,940 declarations including 3,588 theorems.
The generated tables, Odin guards, structured buffers and all 405 comparison
cases passed. The reviewed models still assume parsing, source selection,
native primitives and the behavior of imported code as documented in the
[model review](translation-model.md).

**Resume at 10.4 for the next coverage increment.** Extend the paired
projection for generated call arguments, starting with the default
comparator on `sorted`. Check both unqualified and explicit package calls,
then shadowing and altered comparators. Require the independent comparison
before removing the shared-resolution assumption. Keep six pending
projections and 43 unsupported projects distinct. No language rule has
been relaxed to increase coverage. The stage 9 exit criterion has been met
on this corpus. Stages 10–15 all have tested increments and remaining
obligations in the [roadmap](translation-roadmap.md). Stage 16 is deferred.

### Resumed paired resolution, stage 10.4

Replayed the six pending resolutions from the previous run. The first
obligations were the generated import and comparator, slice helper,
optional helper, scoped allocator, nested callable and owned format.
A separate aliased package test confirmed that explicit qualification
also inserts the comparator. The next check must identify its package as
well as its name. Work remains local to this Mac. No Windows validation.

The four reader changes are in the worktree. The first fresh kernel
replays passed for all six previously pending name checks. The separate
qualified comparator example passed too. The actual target supplies the
private import, callback witness, optional list fields, slot addresses,
high endpoint, builder, and interpolation captures. The reader now keeps
discarded result positions, rejects a callback substitution that would
rebind its enclosing generic, and separates SDK error identity from layout.
Additional library, resolution and full-corpus runs are in progress in
`dist/validation/translation-resume/paired` and `15/paired.jsonl`.
These are results on the earlier linked fragment, with external interface
assumptions. The remaining 43 projects still need broader coverage.

The normal-mode Mac rerun in `15/paired.jsonl` gave nine linked checks
with nine checked resolutions and 43 unsupported projects in 64.71 s
after setup. The first 21-test run exposed a guard classification gap.
An imported name in a short-circuit condition can change even without
generating a helper. The classification now compares both token lists.
The standalone guard and interval fixtures passed. Also added the
dependent callback witness, pure clone, temporary string, reconstruction
and integer compile switch projections. Project verification now requires
the paired check. The expanded composition and library suite is running.

### Stage 10 reader and specialization checkpoint

The linked gate now requires the paired check. Replayed the nine projects
with checked resolution after adding declaration and field support. All nine
passed and 43 remained unsupported in `15/decl.jsonl`. The independent recursive
record, enum and promoted field fixture passed the kernel, mutation and
three native build checks in the library suite. The type reader follows
indirected recursion, rejects infinite by-value recursion, and treats two
matching promoted paths as ambiguous.

The kernel now checks substitutions in the declared signature, fixed
callback signatures and dependent result queries. A test alters the
substitution identically in both proposals, while retaining the selected
procedure, and requires rejection. The three focused dispatch tests passed
in `decl/replay.log`. The generic square in pure_callbacks now resolves at
the call site. Its emitted generic body still needs an expression rule.
Full candidate discovery and platform layouts remain reader assumptions.

The 18 composition/library tests and 22 resolution/library tests passed
before the new scalar specialization rule. The additional three tests of
dispatch derivations also passed. On the latest generic multiplication
rule, the four modes all passed strict project and paired replay for
pure_callbacks (`expr/modes.log`). Each use must instantiate the generic
as an integer, including storage in a typed procedure variable. A separate
checked digest identifies the dormant record helper. An arbitrary struct
instantiation cannot use this proof.

### Stage 11 expressions

Added a Lean proof of byte repetition by shifted binary chunks and of
equivalence of the multiplication and division forms of the 16 MiB
limit. The helper reader independently checks every chunk, bit test,
power, branch, declaration and diagnostic before compacting the target.
The first corpus replay exposed a missing default helper in the ledger.
Retest string-repetition after adding that dependency. Continue to check
paired names and types even when a kernel trace passes.

The default-helper fix passed strict and paired replay in normal, required,
override and aggressive modes (`expr/textmodes.log`). The mutation checks
passed, including a damaged bit-127 chunk and changes to dormant code.
The fresh normal-mode matrix (`15/patterns.jsonl`) checked 33 scripts and
verified 11 of 52 projects. The other 41 are unsupported, none mismatched.
The doubling theorem is independent of operand values. Recognizing the
helper implementation in tokens remains a reader assumption. Next check
the operand bindings and derive write permissions before further erasure.

### Stage 11 access paths and saved views

`ThorAccess.write_allowed` checks a closed set of restrictions under
arbitrarily many transfers. The reader distinguishes copied slots and
reference-bearing payloads. It follows positional and named parameter
bindings, alias assignments, result ordinals and member or subscript
writes, and requires explicit writable parameters even on a read-only
body. The extraction of a complete graph is still a reader obligation.
String helpers now check constant binding origins and operand types.

`slice_access` passed all four modes with 147 references, 44 typed
bindings and eight local calls (`access/modes.log`). The project includes
constant literal backing, nested record views, fixed array copies, grouped
parameters, returned views, comprehensions and optional tuples. Added
`ThorLibrary.slice_finish` and `ThorLibrary.status_once`. Separate
tests challenge the permission graph and corrupt emitted helpers.
Keep the current cross-project batch and test logs in `access/`.

### Independent checks of permissions and callbacks

The 37-test composition, library and resolution run passed before the
latest additions (`expr/suite.log`). The normal-mode matrix reached 12
linked projects with paired resolution, 40 unsupported and no mismatches
(`15/permissions.jsonl`). A subsequent targeted run covered the saved slice
views and a comparator default specialized from the element type. Both
passed kernel replay, 14 deliberately changed outputs were rejected and
both projects ran in the three native configurations (`access/mutations.log`).
The default comparator is still to be counted in a new matrix. Targeted
permission and text-shadow tests passed in `access/test.log`.

Next review enumerated arrays, bit sets, unions and inline capacity layouts
against Odin and Lean independently. The parser stores the array tag as
a child before the bracket, outside the type node's byte range.

### Index types and negative offsets

Sixteen more size/alignment comparisons agreed between native execution
in all three modes, Python and Lean. Four equal-layout substitutions
failed type equality. Sparse array prefix validation checks the exact
directive text, owner, adjacency and binding. The strict audit passed
9,703 declarations including 3,881 theorems and all 405 differential
cases before adding subscript normalization (`layout/audit.log`).

A second source-led check distinguishes array enum domains from signed
numeric indices. A signed enum key of −1 selects its declared ordinal.
A slice subscript of −1 is normalized against the saved length. Two new
projects passed the three native modes and linked and paired proof replay.
Twelve target changes were rejected (`layout/replay.log`). The subscript
proof currently treats two simple captures and integer elements. General
computed bases, endpoints and stores still need their own obligations.

Continue with overload ranking. Recheck input substitutions on losing
candidates as well as on the selected instance.

### Stage 10 ranked calls and dependent records

The new overload kernel independently checks representability, minimum
cost, ties and the consistency of generic input substitutions even for
losing candidates. This closes a gap where an incorrect specialization
could hide ambiguity. The tests include the signed and unsigned byte
limits, reordered candidates, an incorrect substitution on both sides,
five damaged outputs and three native modes (`rank/tests.log` and
`rank/mutations.log`).

The expanded-input query now constructs a result record by callback
ordinal. The README example passed linked, paired and native checks plus
six negative translations (`records/mutations.log`). Fixed the reader
that was starting in the middle of a balanced dependent signature.
The old query mutation needed to target the new argument representation.
A 43-test rerun is in progress. The normal 52-project run in
`15/typedcalls.jsonl` reached **13 verified, 39 unsupported, zero mismatches**
with 39 scripts checked. The inventory covers 84 rules with 293 linked
tests. Next check promoted field projections on both sides and the
corresponding permission paths. No Windows testing in this pass.

### Resumption, stage 10, promoted fields and recursive specialization

The read and write checks now resolve an implicit field to its complete
route, including a promoted pointer inside a value. The retained root
drives the restriction graph. An alias of a read-only slice inside the
record cannot become writable through either spelling. The project
reader also accounts for the generated using-statement feature directive.
The nested example printed `10 8` in all three configurations and rejected
five target changes. See `using-fields/replay.log` under the resume directory.

Added nominal back edges carrying the type arguments of guarded recursive
records. The Lean theorem `ThorIdentity.recursive_instance` distinguishes
the arguments even when the pointer layouts agree. Reopening the edge
recovers the same instantiated fields. Unbounded type growth, a missing
type argument and a cycle by value stay outside. The two same-sized
instantiations, recursive field accesses and mutations passed
(`rec/test.log`, `rec/replay.log`, five rejected translations and three
native configurations). The earlier 43-test run mixed a Python reader
from before the File change and modules rebuilt after it. All 68 replay
errors were a String in the new Bool field, affecting three test methods.
Rerunning those methods with matched readers and modules (`rec/fresh.log`
and `rec/projection.log`). Continuing with constraints on overloads.

### Stage 10 review, constraints and dependent types

- All three affected test methods passed with matched versions
  (`rec/projection.log` and `rec/fresh.log`). The former 68 subtest
  errors were caused by mixed definitions, with no changes to expectations.
- Type membership filters now check the complete candidate set before
  selecting a unique applicable specialization. A new Lean proof checks
  the generated chains of equalities and inequalities. Six changed
  translations were rejected. Ambiguous lists, empty matches, an absent
  binder and an omitted guard were tested separately (`where/`).
- Two inline comparators with identical signatures but opposite orderings
  exposed a verifier ambiguity. Pair each helper with its procedure and
  argument, preserve explicit replacements and keep the formal a runtime
  callback. All three native modes printed `2 0 0`. Five mutations were
  rejected (`compare/replay.log`).
- The same checked helper production now supports generic and monomorphic
  callbacks on scalar and expanded record arguments. Bind a callback
  variable from its input, never by inventing an output. Type-only uses
  of the callback and data have no runtime effect. All four cases passed
  real replay in both directions and native checks, including the 20
  rejected transformations in `gquery/replay.log`. The Lean audit then
  checked 9,953 declarations including 3,989 theorems. All four generated
  tables and the Odin guards matched. `15/stage10.jsonl` has 13 normal-mode
  project proofs, 39 unsupported and no mismatches. Those 39 do not count
  as verified. The checker now also compares layout proposals, including
  open types, with Lean. Checking representation modifiers next.
- Language boundary: only the `result_type_of` dependent default is
  implemented by the transpiler. A general `$R: typeid = T` is rejected by
  Odin. This remains a separate possible language extension.

### Layout review and stage 10 checkpoint

- The identity proposal and Lean computation now independently check sizes
  and alignment of ordinary, explicitly aligned, packed, overlapping and
  bit-field representations. The native fixture printed 24, 16, 11, 8 and
  2 bytes respectively in all three configurations. Five altered layouts
  failed replay. See `align/tests.log` and `align/replay.log`.
- Normal-mode replay (`15/layouts.jsonl`) twice returned 13 linked and
  39 unsupported. All 39 proof scripts were checked on the first pass and
  reused on the second. This is consistent with the previous stage 10 run.
  Size equality alone cannot replace a nominal identity check. Nonportable
  or open layouts still require an assumption or an unsupported result.
- Next check automatic caller metadata arguments, including whether their
  default can be replaced, the original expression bytes and the call site.

### Caller metadata

- Automatic parameters retain position-based identity and cannot be
  supplied by callers. Ordinary defaults can be replaced. The input
  expressions execute in written order. Canonical caller text uses the
  label in the whole call, excludes it in a parameter capture and is
  empty when the underlying default was omitted. Location fields retain
  their runtime names and types. The first linked fragment admits flat
  argument expressions in direct calls. More complicated renderings and
  calls through metadata-bearing callbacks need separate evidence.
- The native fixture, paired checks, eight changed translations and
  focused resolution tests passed (`metadata/final.log`, `metadata/test.log`).
  The development run exposed a Lean name collision and a string operation
  that reduced in the evaluator but not the kernel. Both were fixed.
  Rerun the full composition suite on the final definitions.

### Resolution review and expression work

- The cross-check now covers automatic, defaulted, variadic and constrained
  parameters in the linked grammar. The permission graph treats a typed
  immutable declaration's separator separately from a comparison operator.
  Taking a mutable address, assigning a view to a writable binding later,
  or exposing a restricted reference through an aggregate store requires
  write access. A reference iterator checks the collection, not its new
  iteration variable. The generic access fixture passed paired resolution
  and all native modes. Seven wrong transformations failed and the focused
  tests passed (`slice/final.log`, `slice/real.log`). The 52-project
  normal-mode repeat after these changes retained 13 verified and 39
  unsupported (`15/callaccess.jsonl`). No change to limits.
- Repetition now uses a recursive constant expression. Both operand orders,
  UTF-8, zero, concatenation, grouping and multiple inner helpers passed
  including seven mutations. The given outer base is rebuilt from its
  children. Its meaning cannot be chosen independently by the environment.
  See `nesttext/cases.log`, `nesttext/model.log` and `nesttext/first.log`.
  Next work on integer powers, then field operations.

### Stage 11 restart on the Mac

- Recovered the integer power work and its two fixtures. Runtime powers
  use the declared width, including signed wrap before a nested exponent.
  Closed natural expressions are recomputed independently. The prior focused
  run passed both tests with 14 changes to the candidate (`pow/final.log`).
- Added linked integer record arithmetic for two named operands and a
  stable local update. The model uses the actual width of each field.
  The paired reader reconstructs the operator and argument bindings from
  generated helpers. The first mixed i8/int fixture passed the project
  check, eight mutations and all three native builds (`11/initial.log`).
  A separate legacy record model truncated unequal lists. Require equal
  arity before combining them. Next, recheck the kernel and compose
  conditional, collection and exit rules in nested contexts.

### Nested rule checks

- Added the typed plan in `ThorCompose.lean`, with a proof by induction
  through nested operands, arms, optional continuations, return delivery,
  loops, defers, comprehensions and set observations. The saved-view
  checks distinguish mutation, rebinding and retirement.
- Extended linked replay for scoped typed range helpers, labeled control
  transfers and fixed expansion. Added local replay for integer set
  literals, key operations and `or_return`. The same set key can have
  several effectful producers, all of which must run. The named failure
  tuple is read only after the optional operation fails.
- All 48 combinations of switch selection and nested exits agreed in
  Python, Lean on both sides and the three native builds (`11/nesting.log`).
  The Lean audit checked 10,910 declarations, including 4,368 theorems.
  All 405 compiler comparisons, generated tables, guards and structured
  buffer checks passed (`11/audit.log`). The 40 structure and resolution
  cases and seven assertion checks passed. No change to search limits.
  Check `11/{composition,rules,features,matrix}.log` and the final corpus
  counts before marking the stage complete.

### Stage 11 first corpus review

- Source accounting covered all 52 projects, 64 active files, 517,445 bytes
  and 68,043 tree nodes in 20.76 s on macOS ARM64. Both passes in each of
  normal, required, aggressive and override mode had the same 13 linked
  translations with checked resolution and 39 unsupported projects.
  None of the 416 rows had a mismatch, timeout or error. The batch exits
  with code 2 for incomplete coverage. Buffer safety remains pending for
  all 13. See `15/stage11full.jsonl` in the local validation directory.
- The first normal-mode run took 87.81 s after 47.91 s of setup. The
  repeat took 21.29 s with fresh extraction. The full batch checked 117
  scripts and reused 195. Five ordinary build pairs during other validation
  had cold and warm medians of 1.16 s and 0.33 s. These are timing samples
  with the unchanged compiler, not a controlled performance comparison.
- The 39 translation rule, replay and validation tests and 83 feature
  and specification tests passed (`11/rules.log` and `11/features.log`).

### Stage 11 product review

- The flat record rule left the traversal of nested products implicit.
  Added `ThorProducts.traversal` and `ThorProducts.compound` for a resolved
  tree of typed projections. The scalar plan can stop before the store.
  Separate examples cover empty padding, a lost distinct type and a
  right operand that changes the selected element before it is read.
  The native indexed update returned 42 and 9, with one index event and
  one right-hand event, in checked, assertion-disabled and unchecked runs.
- Rechecked 38 independent Lean observations in `nesting.lean` including
  cyclic permissions, cleanup failure and a malformed optional tuple.
  The ordinary shell resolves to `~/Thor/thor`. Linked verification of
  `tests/fixtures/composition/iterations` passed all 27 Odin groups and
  paired resolution. The local set fixture validated six sites with the
  installed and working-tree readers. Project replay correctly reports
  that fixture as unsupported. No fallback to a weaker judgment occurred.
- CI now selects all translation test modules. For the final review use
  `11/{composition,all-nesting,products-native,audit-products,matrix-products}.log`
  alongside the completed grammar, resolution and rule suites. The second
  full replay uses `15/stage11products.jsonl` to refresh the evidence after
  adding the product theorem.

### Stage 11 final review

December 14, 2026. The ten stage 11 items are checked against the
[resolved model](translation-model.md#expression-and-control-flow-composition).
Its induction covers arbitrary nesting within the typed plan grammar.
The theorem assumes shared primitives and correct resolution. Support
for recovering a plan from actual Thor and Odin files varies by rule.
Keep these separate in any later report.

- Lean checked 11,021 declarations including 4,402 theorems. All 405
  compiler comparisons, four generated Rust tables, generated Odin guards
  and structured buffer checks passed (`11/audit-products.log`).
  The [inventory](../semantics.json) lists 85 rules and 307 linked tests.
- All 96 translation tests selected by CI passed here, including the 41
  project fixtures, rejection of deliberately changed output and the
  48 independently calculated event sequences. The 118 distinct feature
  and specification tests and seven assertion hygiene tests also passed.
  Total 221, with no skips. Checked, assertion-disabled and unchecked
  native builds agreed on the new observations. The 38 nested examples
  and seven product examples were checked separately in Lean.
- The ordinary `thor` command in a login shell verified the iterations
  and fields projects with 27 and 19 Odin groups respectively, no missing
  groups and paired resolution checked. The installed verifier matches
  the tested files. The Rust compiler executable and PATH are unchanged.
- The [final report](translation-corpus.json) uses
  `15/stage11products.jsonl`. Its 416 outcomes exactly match
  `15/stage11full.jsonl` by project, iteration, compile-time mode,
  resolution, buffer status and compiler digest. Each of the eight
  passes had 13 verified and 39 unsupported with zero mismatches,
  timeouts or errors. The first normal pass took 90.99 s after 50.29 s
  of setup, the repeat 18.29 s. The full batch checked 117 scripts and
  reused 195. The final comparison is reproducible with `11/final-check.py`
  in the local validation directory.
- No language decision or change to the search limits. This review used
  local macOS ARM64 only. Buffer safety is still pending on the 13 linked
  projects. The 39 unsupported projects each have a first obligation in
  the report. Closing those gaps belongs to the later project work.

## December 14 restart after stage 11

Resuming stages 12–15 in order. The working tree includes earlier
uncommitted proof and compiler work. Preserve it. The baseline is
`15/stage11products.jsonl` under `dist/validation/translation-resume`.
New logs go under `current/{12,13,14,15}` there. The Windows PC is
out of scope. Keep process exit 2 distinct from a successful proof.
Start with the closed-buffer transfer theorem in `ThorSafety.lean`,
then check the compile-time evaluator, dependency evidence and
whole-project replay in order. Keep all existing verification limits.

### Stage 12 recovery on the Mac

The interrupted run had implemented stored subview offsets and a first
clone-callee check. Its temporary formatting replay failed during kernel
reduction of a decimal initializer. Replaced the native-only conversion
with a bounded decimal fold. The five local replays (temp, owners, subviews,
move and cleared) passed with paired resolution and closed-buffer checks.
See `current/12/restart.log`. Continuing stage 12 only. No remote machines.

### Stage 12 intermediate review

Closed buffers now check normal and early returns, including cleanup on
both paths. A second projection of the same fixed-buffer entry checks
VetReplay bounds and ownership. Both subviews and unwind passed this
joint check. The typed region and ownership contract modules compile,
including partial initialization failure, checked erasure, transfers,
scratch exit, specialization and induction over returning calls.
These are rules for resolved inputs. They do not read arbitrary source.
Next, check precise fixed-size clone lengths, add the negative replay
fixtures, audit the proof inventory and refresh the corpus report.

### Stage 12 linked validation

The exact-extent clone rule now obtains the result length from the actual
argument in VetReplay. Its ownership projection counts one new generation.
The joint theorem also retains the universal checked-fn premise for every
such callee. Seven fixtures passed in the three native configurations.
Subviews, unwind, owners and cut_clone passed the joint check. Dynamic
handoffs and temporary formatting passed the buffer-only check. The Mac's
ordinary shell resolved `~/Thor/thor` and reported `ThorSafety.transfer`
on cut_clone. All assertions in the new native tests compare saved results.

The first 96-test run hit the default Lean reduction budget on two older
set observation comparisons. Replaced repeated unfolding of the entire
state with a kernel comparison of the successful value and exact events.
No limit changed. The whole-project test is running separately in
`current/12/kernel.log`. The other tests continue in `translation.log`.
The new whole-file contract fixture has passed a direct replay. Check
`semantics.log` and `audit-final.log` for the final runs. The corpus file
is `15/stage12final.jsonl`. Use `current/12/save_report.py stage12final`
after all 416 rows have been written. The corpus command normally exits 2
for incomplete coverage. Review every outcome before updating the report.

### Stage 12 final review

Completed the modeled scope of 12.1–12.5 on macOS ARM64 on 2026-12-14.
See [ownership evidence and its limits](translation-model.md#ownership-evidence-and-its-limits)
and [the project report](translation-corpus.json). No language decision
was needed. Stage 13 is the next step when requested.

- The kernel now derives a fixed-buffer bounds and ownership program from
  the exact linked entry and rechecks direct pure clone calls. It establishes
  successful completion as well as the absence of live modeled generations.
  A checked trap can be memory-safe but cannot satisfy this stronger result.
  The ordinary shell command resolved to `~/Thor/thor`. From cut_clone and
  unwind it returned exit 0, checked paired resolution and the joint
  `ThorSafety.transfer` theorem. Only the verification payload needed updating.
- The two narrow contract variants compare the actual source and generated
  Odin ledgers. The test changes both consistently as well as changing
  only the target. More general typed graphs, failure paths, scratch,
  recursive bodies and conditional contracts have separate model proofs.
  Do not count those as automatic verification of arbitrary projects.
- The audit passed for 11,733 declarations including 4,704 theorems across
  the proof repository. All four Rust tables, Odin guards, 405 comparison
  cases and the structured-buffer checks passed. The rule inventory now
  links 85 rules to 310 distinct tests. That is inventory coverage.
- All 108 distinct translation and semantics tests passed across the runs,
  plus seven assertion-hygiene tests. The first 96-test run had one error.
  Its set comparison exceeded the default Lean reduction budget. The
  revised comparison checks the same successful values and exact events
  within that budget. The full affected test passed on rerun. The other
  twelve tests passed together. There were no skipped cases. This is
  focused validation, not the entire compiler suite.
- All 52 projects had structural accounting, with 64 active files, 517,445
  bytes and 68,043 nodes. All 416 rows matched the prior stage for project,
  mode, iteration, translation status, resolution and buffer status. Each
  of eight passes gave 13 linked translations with paired resolution and
  39 unsupported. None of the 13 has a closed-buffer certificate. There
  were no mismatches, timeouts or errors in the matrix. The matrix ran
  117 proof scripts and reused 195. The first normal-mode pass took 96.13 s
  after 73.66 s of setup, the repeat 21.05 s. Five ordinary build pairs on
  comptime_modes gave medians of 1.31 s cold and 0.36 s warm with other
  checks running. The compiler executable and search limits were unchanged.
- Logs under `dist/validation/translation-resume/current/12` include
  `audit-final.log`, `translation.json`, `kernel.json`, `semantics.json`,
  `hygiene-final.log`, `review.json`, `managed-cut_clone.log` and
  `managed-unwind.log`. The complete matrix is `15/stage12final.jsonl`
  under the same validation root. A shell wrapper tried to assign zsh's
  read-only status variable after the matrix finished. The recorded
  individual rows and counts were checked directly. Preserve the portable
  report and use a different output name on any repeat.

### Stage 13 final review

Reviewed 13.1–13.9 on macOS ARM64. No language decision or search-limit
change was needed. The compiler and the ordinary shell command use the
same tested executable. No Windows or remote validation was performed.

- **13.1–13.4.** `ThorCompute` links a typed source plan with two complete
  token streams. Tests include wrapping u128 arithmetic, narrowing and
  widening, zero trips, recurrence base cases, every enum branch, arrays
  and named field witnesses. `ThorEval` now carries explicit demand
  across multiple nested calls, including ordinary procedure arguments.
  Existing generic and callback ledgers remain part of the project checks.
- **13.5–13.7.** `ThorPayload` proves ordered initialization, snapshot
  before release, independent caller generations and preservation of the
  other result after release. `ThorDigits` checks large integer backing
  blocks and canonical rational results. The exact binary scaling rule
  checks signed zero and the value equation independently of the helper.
  The [model review](translation-model.md#compile-time-evaluation-and-replay)
  records the closed grammars, library assumptions and remaining gaps.
- **13.8.** In normal and aggressive modes an optional parent could try
  to execute a blocked argument. It now stays at runtime. Explicit requests
  still diagnose the barrier unless override is selected. TLS checks the
  absence of that spurious diagnostic and the resulting hover type.
- **13.9.** On the first build, `#run sq(sq(triple(2)))` folded the inner
  square in its type witness. A scalar cache hit lost that replacement
  in required and normal modes. The emitted value stayed 1296. Hits now
  process the arguments with the same demand as fresh requests. The new
  regression first failed in both affected modes. It now compares equal
  bytes with caching disabled, empty and warm in all four modes. A separate
  scheduler test confirms actual reuse and compares the nested results.
- The proof audit checked 12,473 declarations including 5,010 theorems,
  four generated Rust tables, Odin guards, 405 comparison cases and
  structured-buffer proofs. The inventory links 85 rules and 317 tests.
  Across the pass 240 distinct tests passed, including 166 native suite
  cases, 30 reference cases, 24 translation and safety cases, 18 compute,
  semantics and assertion tests and two separate cache and live TLS tests.
  These are targeted suites. The two new whole-file proofs do not confer
  project coverage on programs outside the reader.
- Final matrix with executable `ab5fd39078ac`. All 52 source trees
  accounted. All 416 rows match Stage 12 across the two passes and four
  modes. Each set has 13 verified translations and 39 unsupported. No
  translation mismatch, timeout or tool error occurred. The runner returns
  2 for unsupported programs. It checked 117 scripts and reused 195.
  Normal-mode project replay took 100.645 s then 22.092 s. Five ordinary
  builds of `comptime_modes` had median cold/warm times of 1.3104/0.3553 s
  during concurrent validation. These timings are descriptive.
- Local evidence under `dist/validation/translation-resume/current/13`
  includes `before-cache.log`, `final-focus.log`, `final-native.json`,
  `translation.json`, `reference.json`, `complete-units.log`, `reuse.log`,
  `new-tls.log`, `final-audit.log`, `ordinary-timing.json` and `shell.log`.
  The final matrix is `15/stage13warm.jsonl` under the validation root.
  The installed command ran both policy fixtures and verified the deeper
  one with paired resolution and zero unaccounted groups.

### Stage 14 dependency checkpoint

Both program and linked project replay now check the ordered occurrences of
trusted parts and imports against the Lean source and target ledgers. The
report covers compiler support imports on both sides, native runtime inputs,
direct bindings and versioned library source trees. A direct extraction pass
over all 13 previously linked projects succeeded. Two linked kernel probes
passed and the full four-mode local matrix is running. Remaining work includes
the helper and collection laws, foreign-site protocols, worker completion,
mutation tests, inventory and ordinary shell verification.

### Stage 14 model checkpoint

Lean checked ThorInterfaces, ThorHelpers, ThorCollections, ThorForeign and
ThorWorkers locally with warnings treated as errors. The collection work uses
the actual exported fmap, sum, and/or and shortest-lane zip conventions.
The structural report recognizes a limited straight-line window protocol
and retains the foreign implementation obligation. The worker model checks
per-worker histories and result placement under explicit scheduler and
capture assumptions. Complete regression and corpus runs are still pending.

### Stage 14 final review

- Both closed-program and linked replay require interface evidence. A kernel
  check compares trusted groups and imports in order on each side. The
  earlier classifier path omitted its assumptions from the JSON manifest.
  The linked path missed imports introduced by generated support and the
  native packages behind them. Unknown helpers, missing libraries and
  unreviewed calls cannot silently acquire a proof. A partial directory
  hash cannot identify a package that includes a linked source member.
- Added five Lean modules and [positive and negative tests](../../tests/test_translation_interfaces.py).
  The models cover helpers, collections, ordered interface accounting,
  foreign arguments and worker completion. The [review](translation-model.md#libraries-and-external-interfaces)
  states which laws the CLI checks and which model results have separate
  evidence. Raylib remains a foreign obligation even with a matched window
  lifecycle. Native library implementations and synchronization remain
  trusted. No language change, search-limit increase or Windows run.
- The local test runs passed 112 distinct tests. The composition, paired
  resolution, classifier, library and parallel suites passed 76. The
  structural, interface and assertion suites passed 26. The semantics and
  assertion rerun passed 16, including six overlapping assertion tests.
  New native cases ran with checks, assertions disabled and unchecked
  release flags. The inventory covers 85 rules and 326 linked tests.
  The Lean audit covered 12,877 declarations including 5,170 theorems.
  The generated Rust tables and Odin guards matched. The proof audit
  and all 405 compiler comparisons also passed under Lean 4.37.0 after
  the local launcher updated. The full corpus used the earlier toolchain.
- The final [corpus](translation-corpus.json) covers 30 examples and
  22 local projects. Structure took 17.626 seconds. Each of four policies
  ran twice, totaling 416 results. All 104 verified results had complete
  interface evidence. All 312 unsupported results retained their previous
  verdicts. No mismatches, errors or timeouts. Every repeated interface
  record matched. There were 117 checked scripts and 195 in-session reuses.
  The linked matrix exits 2 because unsupported projects remain.
- Kernel setup took 65.464 seconds. A first normal pass took 97.312 seconds
  and its repeat took 22.320 seconds. Five ordinary `comptime_modes` build
  pairs had medians of 1.209 seconds cold and 0.323 seconds warm during
  other tests. Timings are descriptive. The ordinary compiler binary is
  unchanged. Its managed verifier snapshot was refreshed, preserving PATH
  and local edits. The shell resolved `~/Thor/thor` and verified both
  `examples/comptime_modes` and the closed `sign.thor` program.
- Local evidence is under `dist/validation/translation-resume/current/14`
  and `dist/validation/translation-resume/15/stage14closure.jsonl`. Use the
  latter for the full runtime import traversal. The first matrix,
  `stage14final.jsonl`, predates that extension. Continue with the staged
  project composition obligations when requested.

## Stage 15 local review

**Scope.** All commands ran locally on macOS ARM64. The Windows PC was
left offline. Search limits and ordinary build behavior are unchanged.
No language decision was needed.

- **15.1–15.2.** The linked checker now matches members to bundles,
  including inactive files in the inventory, and checks consistent package
  identities across files. The mixed [diamond](../../tests/fixtures/composition/deep_diamond)
  exercises imported packages with the same leaf directory, distinct ABI
  names, parent-relative imports, explicit and implicit aliases, and a
  shared provider. Inherited native declarations remain byte-exact in a
  strict proof. The separate artifact check can account for inserted
  native wrappers. It cannot prove wrapper behavior.
- **Corrections.** Aggressive and override mode can evaluate calls to
  ordinary single-return procedures through several packages. The old
  reader expected the original call. Route replay now follows the source
  declarations and checks the target witness and arithmetic result.
  Tests reject a different witness, a wrong value and a new provider with
  a stale caller. Emission and candidates must retain active files, even
  if only a header changed. A raw relative target import cannot silently
  disappear. Indexed Lean interval blocks prevent unification from
  dropping a duplicate prefix when adjacent blocks are joined.
- **15.3.** Each of 52 projects passed local artifact checks with the
  default profile, then four paired profiles (debug/normal,
  release/required, no-assert/aggressive and unchecked/override). These
  are selected pairs. The generated selection fixture separately checks
  all 30 target/profile combinations. Of 312 local target selections,
  227 passed both graph and interval replay. The other 85 each required
  native compile-time execution. The same 17 projects are listed in the
  report for all five non-host targets. No native non-host executables
  were tested. The native diamond ran under all five profiles on this Mac.
- **15.4.** 64 active host files, 517,445 source bytes and 68,043
  frontend nodes. Lean checked the local import graphs and 38,891
  intervals covering 8,609,393 output bytes. 58,481 source nodes lie
  inside an exact copy, 6,658 inside another single mapping, 2,521 have
  no single covering segment and 383 are zero-width. These are span
  counts. A copy or mapping by itself proves no behavior.
- The 30 bundled and 22 local projects ran in four modes, twice. All 416
  verdicts agree with stage 14. 13 linked proofs per pass (12 bundled
  and the empty local project), 39 unsupported, no mismatches, timeouts
  or errors. The 14 files in the linked projects contain 16,414 source
  bytes and 2,172 nodes. Their source hashes and normal output hashes
  match the independent inventories. Buffer and vet projection proofs
  remain separate and pending for these projects.
- **15.5.** A bounded session retains successful scripts and independent
  closed resolution goals. Re-extract both sides each time. Changes to a
  dependency must replay affected checks, failed batches are never
  cached and a new session starts empty. The matrix checked
  117 Lean batches and 153 distinct resolution goals. It reused
  104 scripts and 2,336 goals. The repeat required no new Lean batches.
  Setup took 59.842 s. The first normal pass took 81.555 s and the
  repeat 22.195 s. Ordinary builds of `comptime_modes` measured
  1.365 s cold and 0.381 s warm (five-pair medians during validation).
  Timings describe these runs only. The Rust executable is unchanged.
- **Validation.** 98 distinct targeted tests passed across the suite and
  reruns (79 translation tests, nine semantic inventory and execution
  tests, seven assertion hygiene tests and three README structure tests).
  An accidental fixture collision was undone by restoring the original
  `nested/main.thor` byte for byte. The new fixture has a distinct name.
  Two existing large equality checks use kernel decision procedures to
  avoid a Lean 4.37 reduction timeout without increasing limits. Reran
  the affected tests after recovery and after work-in-progress Lean edits.
  The audit checked 14,540 declarations including 6,574 theorems, the
  generated tables, 405 comparisons and the structured buffer proofs.
  The inventory covers 85 rules and 336 linked tests. The interactive
  shell found `~/Thor/thor`. Its refreshed verifier checked the nested
  project in normal, aggressive and override modes and reported
  `accounted` for artifact checks. PATH and user source edits are intact.
- **Resume.** The [report](translation-corpus.json) lists the first
  outstanding obligation for every unsupported project. Extend typed
  declaration and expression extraction before modeling additional
  library calls. A large group needs typed global constants, composite
  initializers, selectors or indexed projections. Independent rule
  theorems still need to be connected to real source and emitted tokens.
  Keep stage 15.3 and 15.4 open until the corresponding native runs and
  remaining linked proofs exist.
- Local raw results are in `dist/validation/translation-resume/15/stage15checked.jsonl`
  and `dist/validation/translation-resume/current/15`. Use
  `targets-checked.jsonl`, `profiles.jsonl`, `graphs.json`,
  `workspace-final.log`, `generated-final.log`, `audit-linked.log`,
  `document-tests.log` and the regression and repeat reports. See
  [reproduction](translation-model.md#reuse-and-reproduction) for the
  maintained commands.

## Stage 15 local continuation

December 14, 2026. Stages 15.1, 15.2 and 15.5 retain their earlier
scope. Two obligations stay open. The Windows PC was left offline.

### 15.3 Native evidence

- The Ubuntu 24.04.5 ARM64 VM on this Mac built the current compiler in
  a fresh temporary directory. Its installed tools and project sources
  were left in place. The VM ran the five-file diamond under all five
  profiles, printing `4 7` each time. It emitted 52 projects in each
  profile. The 260 import graphs and byte partitions passed kernel
  replay. The VM produced the scripts and checked the returned digests
  and results from the Mac's Lean kernel. Linux execution used the Linux
  compiler and SDK. The earlier non-host emission limits still apply
  when cross-compiling on macOS.
- The first Linux semantic run found a real verifier error in `publish`.
  It expected the macOS SDK's 14-probe helper and one `__reserved` field.
  The reviewed Linux helper has 23 probes and seven external field
  spellings. The scanner now pins the exact helper for each system,
  recognizing generated identifiers separately from strings and comments.
  All seven field edits, a changed recursion step and a wrong host failed
  on Linux. The corrected four-mode run and repeat passed for `publish`.
- All 30 bundled examples and `local/empty` ran under checked, debug,
  assertions disabled, optimized and unchecked release builds on both
  ARM64 systems. All 310 runs exited successfully with empty stderr.
  The 155 paired outputs agreed. Only `or-else-lists` prints the machine's
  logical core count. After checking that it was positive, the comparison
  normalized that field (10 on the Mac and 1 in Ubuntu). A further 93 Mac
  runs of the same programs in required, aggressive and override modes
  matched their normal checked output exactly.
- Intel macOS binaries ran under Rosetta on this Mac. 18 programs matched
  the ARM64 outputs in all five profiles (90 runs). The other 13 require
  compile-time execution on the selected target. See the [corpus
  report](translation-corpus.json) for names. Native Intel and Windows
  testing remains open. Profiles and compile-time modes were tested in
  separate matrices. No claim covers their full Cartesian product.

### 15.4 Semantic evidence

- The strict verdict increased from 13 to 15 of 52 in every mode. Both
  hosts ran normal, required, aggressive and override modes twice (832
  project results). Per host there were 120 verified results and 296
  unsupported, with no mismatches, errors or timeouts after the fix.
  The 15 cover 16 application files, 22,277 source bytes and 2,812 tree
  nodes. Buffer safety and vet projection remain separate obligations.
- `big_runtime` now checks direct calls, caller locations, imported
  number types and expected error tags. `deepclone` checks selected graph
  operations, qualification, effective location, root arguments and
  inherited graph construction. The [model review](translation-model.md#selected-library-calls-and-typed-constants)
  states what is trusted. Neither result proves the native big-number
  implementation or the allocator and graph library.
- Typed constant tables now get past the initial declaration in
  `double_bet`, `poker` and `poker_pmap`. These still stop at local
  constants or collection loops. The [report](translation-corpus.json)
  records each first outstanding obligation. 37 projects have no linked
  translation proof. A successful native run or complete map does not
  close these obligations.
- [Matrix comparison](../../tools/translation_compare.py) checks complete
  membership, repetition, input hashes, output inventories, interface
  evidence, selected contracts and verdicts. It distinguishes a changed
  output within a host from legitimate SDK differences across hosts.
  Unsupported pairs agree only on status.
- Both hosts checked 135 Lean batches and 204 distinct closed resolution
  goals. The repeat needed no new batches. The Mac normal pass took
  97.772 s and the repeat took 24.933 s after 69.891 s of initial module
  setup. Other tests ran concurrently. Linux times include file exchange
  with the host. These are verifier observations, not ordinary compiler
  timings. No compiler or search limit changed.

### Validation and restart

All 112 distinct targeted tests passed, including the 43 composition
fixtures across 70 fixture and mode combinations and their deliberately
incorrect translations. Two stale Lean examples now pass explicit empty
provider and alias lists to `Body.linked`. The complete composition test
passed on rerun with unchanged expected verdicts. These runs reused
compiled Lean modules and rechecked each generated script. The inventory
check found 85 rules linked to 343 tests.

The audit checked 14,564 declarations including 6,592 theorems, generated
Rust tables and Odin guards, 405 model comparisons and structured buffer
proofs. The ordinary `~/Thor/thor` command verified `big_runtime` and
`deepclone` from their own directories after the verifier snapshot update.
The local staging directory in Ubuntu was removed and the VM was shut
down. The raw reports remain under the ignored validation tree,
`dist/validation/translation-resume/15/stage15native.jsonl` and
`dist/validation/translation-resume/current/15-local/linux-final.jsonl`.
The [reproduction instructions](translation-model.md#reuse-and-reproduction)
cover fresh runs and comparison.

Next, extend local constant binding and array iteration with paired
element and index types, including early exits. Keep the negative tests
for changed declarations, selection, locations and roots. For additional
targets, review each native SDK validator before accepting its digest.
Keep 15.3 and 15.4 open. Do not start stage 16 automatically.

## Stage 15 local constants and iteration

December 14, 2026. Mac only. Local constants now cover simple literals,
aliases, enum members and table selections. The paired reader checks
the identity of each binding under shadowing, including unused loop
variables. The collection rules cover element values and references,
indices, record fields, literal subviews, simple intervals and the
final failed test of a fields iterator.

A bare jump inside a named loop previously targeted the empty label in
the formal model. The nearest enclosing loop is now tracked separately.
Lean checked continue, break and propagation of an outer jump. The tests
also exercise early returns and nested scopes. Two overlaps appeared in
the first run. A general acquisition rule intercepted the more specific
heap proof for a slice clone, and a local struct was read as a constant
value. Requiring a known text result and keeping record definitions
separate restored the owners buffer proof and all 54 groups in deepclone.

Two projects gained linked translation proofs.

- `examples/switch_comparisons` checks 40 destination groups. The proof
  relates ordered first-match search to lowered decisions. The readers
  check the selector capture, comparisons and half-open ranges, constant
  text results, inferred array witness, formatting, promotion and cleanup.
  Different switch arms and names in a separate fixture exercise both
  reviewed forms of the pure validation helper.
- `local/big_num_demo` checks 22 groups. This required snapshots before
  parallel writes to Integer values and scoped cleanup around formatted
  output. The independent native oracle generated all 1,000 Fibonacci
  values, including grouping and both newlines. Both projects matched
  the expected bytes in checked, debug, assertions-disabled, release and
  unchecked builds. The ordinary shell command verified both from their
  project directories.

The first outstanding operation changed in nine other projects.
`hilo` and `hilo_test` now need named results of type Board. Both poker
trees reach indexed switch logic, and `double_bet` reaches exponentiation
before the dynamic formatting in its output. File directives now pass
in Dijkstra, sudoku and triangle_solver. The next obligations there are
Raylib imports and a library-dependent constant. In `big_operators` the
more specific Integer rule stops earlier at the product of two large
literals. That project still needs an exact arithmetic derivation.
No previously verified project lost its proof.

### Current replay and regression evidence

The final Mac matrix used all 30 bundled examples and 22 local projects.
Across four compile-time modes, twice each, 136 of 416 rows verified and
280 reported unsupported operations. There were no errors, mismatches or
timeouts. Every mode and repeat verified the same 17 projects, including
the previous 15. Paired resolution checked all 17. These cover 18 source
files, 23,204 bytes and 2,968 syntax nodes. Buffer safety and its optional
vet projection remain separate obligations. All 52 passed application
graph and interval checks over 64 source files. The earlier Ubuntu
comparison and target-selection data are marked separately in the
[corpus report](translation-corpus.json).

Lean checked 153 batches and 211 distinct closed resolution goals. The
repeat needed no new batches or goals. With other tests running, setup
took 69.374 s and normal mode took 117.642 s on the first pass and
26.974 s on repeat. These timings measure verification. No compiler
search limits changed. The local matrix is under
`dist/validation/translation-resume/15/stage15members.jsonl`.
Discard the earlier stage15loops results for comparisons.

All 153 distinct tests in the translation, assertion hygiene and
semantics suites passed across the runs. One old negative test expected
`a % 2` to be unsupported. The revised tests accept a positive literal
divisor, reject an unresolved divisor or compound dividend and check
that changing the operator fails replay. Lean rejected 54 deliberately
altered translations in the new group. The proof audit covered 14,956
declarations including 6,730 theorems, the generated tables and guards,
405 comparisons and the structured buffer proofs. The inventory now
links 85 rules to 353 tests.

### Obligations at the iteration checkpoint

The [report](translation-corpus.json) gives individual locations. This
grouping counts each project once, at the first unsupported operation.
A project can require several further rules after this one.

| First obligation | Count | Projects |
| --- | ---: | --- |
| Library selection and import contracts | 10 | `15_puzzle`, `Dijkstra`, `circles_on_dots`, `life`, `othello`, `sketch`, `sudoku`, `tetris`, `react_time`, `sandbox` |
| Function signatures, named results and declarations | 7 | `ascending_primes`, `bin_tree`, `hilo`, `hilo_test`, `pythagorean_tripples`, `pure_calls`, `rust_migration` |
| Constant expressions and package bindings | 7 | `big_comptime`, `comprehensions`, `native_run`, `parameter_contracts`, `struct_arithmetic`, `triangle_solver`, `md5` |
| Collection expressions, pointer access and switches | 8 | `basic`, `big_integration`, `extrema`, `parallel`, `poker`, `poker_pmap`, `big_numbers`, `switch-results` |
| Numeric expressions and interpolation | 3 | `big_operators`, `double_bet`, `demo` |

Start with named aggregate results shared by both hilo projects. Check
the implicit return slot, writes through indices, shadowing and multiple
returns before extending the result rule to dynamic arrays and pointer
graphs. For indexed switch selectors, prove single evaluation before
allowing calls or computed indices. For library imports, establish each
signature and observable effect independently. A package whitelist
cannot justify a translation verdict. Keep the Linux baseline distinct
until the updated reader runs there. Do not connect to the Windows PC.

## Stage 15 named value results

December 15, 2026. macOS ARM64 only. No application edits, emitted
code changes, search limit increases or Windows connections. The update
affects the optional translation verifier.

### Both hilo applications

Both applications previously stopped at the named array returned by
`new_board`. Checked the extracted prefix through `simulate_game` in
`hilo` (124 Odin groups) and through `simulate_batch` in `hilo_test` (102
groups). Including the latter's trial-count comprehension and consuming
its result in a shortened main checked 113 groups. These runs have
paired resolution, with the application's dependencies and a reduced
entry point. The six procedures in each extracted prefix match the
corresponding full source declarations. The Odin declarations also
match after substituting the generated private name prefix and the
source filename in diagnostics. The surrounding bodies, imports and
helper behavior remain subject to the [model](translation-model.md#named-aggregate-returns).

| Full application | First remaining obligation | What the proof still needs |
| --- | --- | --- |
| `hilo` | `hilo.thor:117`, `(^Batch)(task.data)` | Establish the task payload type, alignment, lifetime and disjoint worker writes through completion. |
| `hilo_test` | `hilo_test.thor:121`, `wins_per_batch ~:> pmap(trial_counts, simulate_batch)` | Establish each worker input, indexed output, join and cleanup, including early failure. Then check reduction and formatted output. |

### Full-corpus exit inventory

All 52 source and ordinary output file inventories matched the hashes
from the graph and interval checks. The [per-procedure
report](translation-corpus.json) contains byte locations relative to
each file. The result inventory covers 47 named-result declarations
across 16 projects in normal checked mode.

| Evidence | Procedures | Scope |
| --- | ---: | --- |
| Fixed copy | 13 | `no_alloc`, `15_puzzle`, `Dijkstra`, `bin_tree`, `hilo`, `hilo_test`, `othello`, `tetris` |
| Inline copy | 12 | Six each in `poker` and `poker_pmap`, including nested fixed-capacity hands |
| Layout only | 15 | 12 have no bare return. Two in `ascending_primes` return dynamic storage. One in `bin_tree` returns a pointer. |
| Unsupported | 7 | A generic parameter in `parallel`, an SDK error in `md5`, a foreign color in `sketch`, a `Maybe` type and an inferred field in each poker project |

The first two rows cover 34 bare exits plus the positions and arities
of three explicit returns. They assume equal incoming result slots.
They do not prove control flow through the containing procedures or
change a project verdict. The 35 open projects include `ascending_primes`
and `bin_tree`, which now first stop at a nested function declaration
and an anonymous enum parameter respectively. The individual locations
are in `first_obligation` in the report.

### Regression evidence

The body check now covers zero-initialized scalar leaves, aliased
arrays, records, enums, grouped outputs, early returns, indices and
deferred writes. An explicit generic tuple return with no use of the
result names stays on the explicit path. An inner variable with the
same name as a result must have its own identity. Native execution
returns the outer value even inside that block. A spelling-only model
cannot justify that, so the body checker now stops at the shadowing
declaration. This is a verification limitation, not a compiler error.

All 159 distinct tests in translation, semantics and assertion hygiene
passed across the runs. Ten native programs passed in five profiles
each, including assertions disabled and unchecked release. Lean rejected
41 intentionally altered whole translations. Separate tests change
result names, types, array lengths, capacities, procedure names, copied
positions and return arities. Invalid nested lengths, missing slots,
spare capacity and a failing cleanup are exercised independently.
The proof audit covered 15,233 declarations including 6,843 theorems,
the generated tables and guards, 405 comparisons and structured buffer
proofs. The inventory links 85 rules to 359 tests. The ordinary shell
command resolves to `~/Thor/thor` and verified `named_selection` with
paired resolution. Running that same shell command inside each full
hilo project reproduced the two remaining locations above. A fresh
standalone result-checker run matched the full inventory for both hilo
and both poker projects.

All 16 projects with named results were rechecked in all four modes
after adding the shadowing guard. Their verdicts and obligations were
unchanged. Both complete replay passes
agreed across all 416 rows. Each mode had 17 linked proofs, 35
unsupported projects and zero mismatches, errors or timeouts. In
normal, required, aggressive and override order the first replay
took 113.2 / 102.8 / 94.0 / 101.5 seconds, then 26.3 / 26.7 / 25.5 / 26.0 seconds
with the same proof session. These are verification timings during
other tests. They do not measure ordinary build overhead.
Keep 15.3 and 15.4 open. Next handle declaration identities for shadowed
slots and the worker obligations above. Keep the previous Linux and
native fixture evidence separate. Stay off the Windows PC.

## First saved certificate milestone

On 2026-12-15 the release compiler emitted opt-in `thor-control-v1`
evidence. The ordinary `~/Thor/thor` command built `quad`, emitted a
three-step certificate and verified the saved Odin from its project
directory. Requesting a different compile-time mode rejected the same
evidence with exit 1. For commands and assumptions see
[saved control certificates](translation-certificates.md#saved-control-certificates).

The producer records committed fragments at their final byte offsets.
Regression cases cover repeated switch rendering, synthetic comprehension
returns, grouped parameters and CRLF source with Unicode. Altered operands,
bindings, return sites, early exits, deferred writes and dependency inputs
must fail even when the new output digest matches. Direct Lean tests also
exercise altered witnesses independently of Python's format checks.
The named-array test returned `[4, 0, 0]` and `[4, 1, 2]` under five build
profiles, with a deferred assignment of 99 to the first local element.

The Lean audit passed, including `ThorCertificate.preserve`, `tail_once`
and `named_cleanup`. The first uses the existing linked workspace proof.
The last assumes the slots have been initialized and cleanup succeeds.
Parsing, binding extraction and shared primitive contracts remain assumptions.
The checker does not establish general ownership or native correctness.
All 159 Rust library tests and 40 focused Python tests passed, including
11 new certificate tests. The rule inventory links 85 rules to 370 tests.

The two saved runs on 30 examples and 22 local projects agreed on verdicts,
file accounting, digests, interfaces and resolution. Ten examples verified
with 76 control steps in 10,876 bytes. All ten agreed with fresh replay on
source and Odin digests and the paired checks. The remaining 42 were
unsupported. Neither pass had a mismatch, timeout or checker error. The
repeat pass reused 319 checks with no new Lean batches. File inputs are
still read again on every pass.

Ten alternating pairs of ordinary builds of `examples/comptime_modes` gave
cold medians of 1.0874 s before and 1.0877 s after, and warm medians of
0.3036 s before and 0.3022 s after. Separate measurements of
`examples/implicit_returns` with and without evidence produced identical
Odin. These timings exclude independent replay.

The next pass took up the comparator and six runtime differences.
The [first report](translation-certificate-results.json) preserves the
earlier ten projects and build benchmarks.

## Saved callback and runtime evidence

On this Mac the normal, checked corpus now has **15/30 bundled examples
and 2/22 local projects verified** through either path. The two saved
passes agreed on the same 17 and repeated the same 35 unsupported
verdicts. For every verified project, fresh and saved checks agreed on
input and output hashes, file accounting, workspace, interfaces, resolution
and the buffer projection. The second saved pass reused closed goals and
scripts while reading the files again. See the [individual results and
timings](translation-runtime-results.json).

- Recording now starts before preparing defaults. Replay follows an inline
  default to its lifted comparator while leaving explicit overrides in
  their enclosing procedure. This recovers 13 sites in `default_callbacks`.
- The support package checks added `deepclone`, `imports`, `no_alloc_io`,
  `switch_comparisons`, `big_num_demo` and `empty`. Across the 17 verified
  projects there were 104 application steps and 810 runtime steps,
  counting repeated packages in each project.
- The [runtime checker](../../tools/translation_runtime.py) uses actual
  declaration inputs, including SDK inputs discovered by no-allocation
  analysis. It checks selected byte regions and reconstructs field-specific
  code. The [Lean model](../../proofs/ThorCertificate.lean) checks operand
  order and identity under the stated assumptions. The implementation of
  the primitive library is still trusted.
- Regressions include distinct defaults of the same type, altered operands
  and control positions, padded records, raw unions, changed library
  signatures and modified field writes with recomputed digests.

All 18 certificate tests, 15 related resolution, library, inventory and
assertion checks, 159 Rust library tests and the Lean audit passed. The
ordinary shell compiler verified both `default_callbacks` and `imports`.
For each, native output agreed across checked, assertion-disabled and
unchecked optimized runs. In ten alternating pairs on `comptime_modes`,
ordinary build medians moved from 1.1002 to 1.1141 seconds cold and
0.3112 to 0.3150 seconds warm. Generating evidence for the two examples
left their Odin bytes unchanged. These comparisons exclude replay.

Resume with distinct identities for repeated generic instantiations and
the allocation, delivery and release of a promoted result. Keep stages
15.3 and 15.4 open. Saved replay has only been tested on macOS ARM64.
