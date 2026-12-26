# Step 2 verification coverage

2026-12-26 UTC · `darwin_arm64` · [Reproduce and query](README.md) · [Machine evidence](baseline.json) · [Roadmap](../phase3/practical-roadmap.md)

## How much is exercised?

* **94/94 rules** have at least one passing linked test. 41 families, 911 distinct linked methods. A method may test rejection or the model alone.
* **Native selection** — 1462/1462 passed, 0 failed, 0 skipped, 0 expected-failure, 0 not-run. This includes the release selection (1123/1123 passed, 0 failed, 0 skipped, 0 expected-failure, 0 not-run). 0 historical Python tests excluded. 551 methods have no direct rule mapping in this measurement.
* **Scoped proofs** — 437/626 model obligations proved, 189 open. Of 94 rules, 0 have every listed obligation proved, 90 have some proved and 4 have none. The Lean audit checked 4,283 theorem entries. The [conditional handoff](../phase3/conditional-step-b.md) still has its observer and 28 production proof slots open.
* **Translation checks** — 294/294 obligation-to-replay links passed through 142 distinct methods. Links by mode — 125 odin, 7 program, 134 project, 28 source. Typed output replay has a restricted domain for 17 rules. The other 77 are unsupported by that checker. A particular file needs its own successful replay.
* **Projects** — 17/52 verified in the linked project model (15 bundled, 2 local), 35 unsupported. Fresh and saved replays agree. These are separate from vet safety and typed file replay.

## Where coverage is thin

* Rules without a proved model obligation — `attr-ignore`, `program-migration`, `tool-errors`, `vet-edit`.
* Rules without a reviewed joint exercise — `attr-no-alloc`, `attr-unused`, `basic-reduce`, `binding-slice`, `collection-set`, `contract-consume`, `contract-drain`, `contract-exclusive`, `contract-read`, `contract-return-owned`, `contract-write`, `emit-conversion`, `emit-private`, `emit-readonly`, `emit-resources`, `emit-sdk`, `emit-tracing`, `eval-trap`, `expr-concat`, `expr-constraint`, `expr-extrema`, `expr-interval`, `expr-membership`, `expr-power`, `expr-repeat`, `expr-struct`, `vet-verdict`.
* Families without an obligation linked to replay — `analysis`, `graph-copy`, `library`, `migration`, `parallel-map`, `scoped-arenas`, `zip`.
* Families outside the dedicated command matrix — `application`, `compile-choice`, `concurrent-contracts`, `container-contracts`, `contracts`, `delivery`, `dependent-type`, `effects`, `expressions`, `failures`, `format-library`, `graph-copy`, `inline-default`, `iteration`, `library`, `library-openings`, `migration`, `native`, `optional`, `parallel-map`, `places`, `promotion`, `requests`, `result-query`, `scoped-arenas`, `shared-tickets`, `slice-services`, `specialization`, `zip`.

## Rule families

Each ratio uses its own denominator. Tests count distinct methods in the family. Joint counts only the reviewed interactions below. Replay counts obligations with a linked test. Typed counts rules with some typed replay support. Proofs cover the scopes in the [rule table](../../docs/validation/translation-status.md). A dash means no assigned sample.

| Family | Rules tested | Tests passed | Joint passed | Replay passed | Typed | Model proofs | Open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| analysis | 2/2 | 8/8 | 2/2 | — | 0/2 | 1/5 | 4 |
| application | 1/1 | 9/9 | 1/1 | 2/2 | 0/1 | 2/4 | 2 |
| arithmetic | 8/8 | 56/56 | 2/2 | 19/19 | 0/8 | 28/44 | 16 |
| bindings | 3/3 | 33/33 | 3/3 | 12/12 | 1/3 | 14/20 | 6 |
| cache | 1/1 | 25/25 | 6/6 | 3/3 | 1/1 | 7/9 | 2 |
| callback | 1/1 | 25/25 | 6/6 | 5/5 | 0/1 | 5/7 | 2 |
| choice | 5/5 | 75/75 | 18/18 | 22/22 | 3/5 | 42/52 | 10 |
| compile-choice | 1/1 | 21/21 | 1/1 | 4/4 | 0/1 | 4/6 | 2 |
| concurrent-contracts | 1/1 | 15/15 | 2/2 | 1/1 | 0/1 | 5/7 | 2 |
| container-contracts | 2/2 | 11/11 | 1/1 | 2/2 | 0/2 | 3/7 | 4 |
| containers | 2/2 | 27/27 | 3/3 | 6/6 | 0/2 | 9/13 | 4 |
| contracts | 9/9 | 34/34 | 2/2 | 14/14 | 0/9 | 20/38 | 18 |
| delivery | 8/8 | 60/60 | 3/3 | 15/15 | 2/8 | 18/34 | 16 |
| dependent-type | 1/1 | 151/151 | 1/1 | 13/13 | 0/1 | 25/27 | 2 |
| effects | 3/3 | 17/17 | 1/1 | 3/3 | 0/3 | 3/9 | 6 |
| expressions | 1/1 | 9/9 | 1/1 | 2/2 | 0/1 | 3/5 | 2 |
| failures | 2/2 | 17/17 | 2/2 | 2/2 | 1/2 | 4/8 | 4 |
| format | 2/2 | 27/27 | 5/5 | 7/7 | 0/2 | 8/12 | 4 |
| format-library | 1/1 | 4/4 | 1/1 | 1/1 | 0/1 | 1/3 | 2 |
| graph-copy | 1/1 | 6/6 | 1/1 | — | 0/1 | 1/3 | 2 |
| inline-default | 1/1 | 24/24 | 2/2 | 8/8 | 0/1 | 8/10 | 2 |
| iteration | 1/1 | 21/21 | 1/1 | 3/3 | 0/1 | 4/6 | 2 |
| library | 1/1 | 6/6 | 1/1 | — | 0/1 | 1/3 | 2 |
| library-openings | 1/1 | 14/14 | 2/2 | 1/1 | 0/1 | 2/4 | 2 |
| migration | 1/1 | 2/2 | 1/1 | — | 0/1 | 0/2 | 2 |
| native | 1/1 | 45/45 | 2/2 | 9/9 | 1/1 | 10/12 | 2 |
| optional | 3/3 | 23/23 | 4/4 | 5/5 | 0/3 | 10/16 | 6 |
| ownership | 5/5 | 72/72 | 19/19 | 18/18 | 2/5 | 24/34 | 10 |
| parallel-map | 1/1 | 14/14 | 1/1 | — | 0/1 | 3/5 | 2 |
| places | 1/1 | 13/13 | 1/1 | 3/3 | 1/1 | 3/5 | 2 |
| promotion | 1/1 | 8/8 | 1/1 | 3/3 | 0/1 | 3/5 | 2 |
| requests | 3/3 | 202/202 | 4/4 | 32/32 | 1/3 | 49/55 | 6 |
| result-query | 1/1 | 14/14 | 2/2 | 4/4 | 0/1 | 4/6 | 2 |
| scoped-arenas | 1/1 | 6/6 | 1/1 | — | 0/1 | 1/3 | 2 |
| selection | 5/5 | 55/55 | 4/4 | 15/15 | 0/5 | 18/28 | 10 |
| shared-tickets | 1/1 | 7/7 | 1/1 | 1/1 | 0/1 | 2/4 | 2 |
| slice-services | 3/3 | 16/16 | 2/2 | 1/1 | 0/3 | 6/12 | 6 |
| slices | 4/4 | 89/89 | 13/13 | 43/43 | 2/4 | 63/72 | 9 |
| specialization | 1/1 | 15/15 | 1/1 | 3/3 | 0/1 | 5/7 | 2 |
| staging | 2/2 | 49/49 | 10/10 | 12/12 | 2/2 | 17/21 | 4 |
| zip | 1/1 | 7/7 | 1/1 | — | 0/1 | 1/3 | 2 |

## Interactions

The register maps 83 grammar forms and 31 operators to reviewed contexts. It records 741 form occurrences and 614 context-to-rule links. These are inventory counts only.

Of 332 reviewed contexts, 29 carry restrictions. 35 have explicit joint samples here. 297 have no explicit sample assigned. An assigned sample can address just part of a context. Across 137 multi-rule language contexts the formal reader has 14 shared citations, 120 separate sets and 3 with missing citations. Citations alone earn no joint test credit.

The 51 selected exercises include 17 bounded generators and touch 67/94 rules. Each status counts one test method. Sample sizes describe the inputs and must not be summed as tests. All seven full composition obligations remain open.

| Area | Joint exercise | Context | Sample | Result |
| --- | --- | --- | --- | --- |
| project / helper | [Inline runtime traces](../../tests/test_evaluation_order.py) | `syntax/format` | 48 ordered shape pairs × 9 inputs | passed |
| project / helper | [Discarded switch slots](../../tests/test_evaluation_order.py) | `syntax/results` | Regression | passed |
| project / helper | [Typed and array iteration](../../tests/test_evaluation_order.py) | `syntax/iteration` | Regression | passed |
| project / helper | [Computed tuple callbacks](../../tests/test_evaluation_order.py) | `syntax/optional` | Regression | passed |
| project / helper | [Query in a dependent default](../../tests/test_pmap.py) | `syntax/poly` | Regression | passed |
| project / helper | [Custom formatter calls](../../tests/test_formatting.py) | `syntax/format` | Regression | passed |
| project / helper | [Imported callback defaults](../../tests/test_defaults.py) | `syntax/arguments` | Regression | passed |
| project / helper | [Query skips execution](../../tests/test_evaluation_order.py) | `syntax/call` | Regression | passed |
| project / helper | [Generic mapped results](../../tests/test_basic_extensions.py) | `basic/transform` | Regression | passed |
| project / helper | [Replacing a comparator](../../tests/test_defaults.py) | `basic/sort` | Regression | passed |
| project / host | [Host traces with pure callbacks](../../tests/test_evaluation_order.py) | `syntax/call` | 48 ordered shape pairs × 9 inputs | passed |
| project / host | [Aliases in #run](../../tests/test_fn_safety_generated.py) | `module/pure` | 2 holders × 2 cleanups | passed |
| project / host | [Result after cleanup](../../tests/test_deferred_exits.py) | `syntax/scope` | Regression | passed |
| project / host | [Host value reconstruction](../../tests/test_extension_contracts.py) | `syntax/run` | Regression | passed |
| project / host | [Inactive constant arms](../../tests/test_switch_results.py) | `syntax/static-switch` | Regression | passed |
| project / permissions | [Conditional transfer](../../tests/test_project_ownership_transfers.py) | `effect/guard` | 36 outcome/alias cases | passed |
| project / permissions | [Generic callback loans](../../tests/test_project_contract_composition.py) | `syntax/attributes` | Regression | passed |
| project / permissions | [Edits across defines](../../tests/test_extension_contracts.py) | `effect/editing` | Regression | passed |
| project / permissions | [Ignored declarations](../../tests/test_vet_ignore_sets.py) | `syntax/attributes` | Regression | passed |
| project / permissions | [Specialized callback sets](../../tests/test_fn_composition.py) | `render/checked-call` | Regression | passed |
| project / storage | [Dead argument diagnostics](../../tests/test_fn_safety_generated.py) | `module/pure` | 3 alias paths × 4 calls × 2 cleanups | passed |
| project / storage | [Live aliases and callbacks](../../tests/test_fn_safety_generated.py) | `module/pure` | 3 alias paths × 4 calls × 2 cleanups | passed |
| project / storage | [Checked callback reads](../../tests/test_fn_safety_generated.py) | `module/pure` | 3 alias paths × 4 calls × 2 cleanups × live/dead | passed |
| project / storage | [Branch-sensitive reads](../../tests/test_fn_safety_branches.py) | `syntax/scope` | 8,675 paths × 2 aliases × 3 read sites | passed |
| project / storage | [Relocated views](../../tests/test_fn_safety_branches.py) | `effect/generation` | Regression | passed |
| project / storage | [Returned owners](../../tests/test_fn_owner_transfers.py) | `effect/named` | 256 exit/cleanup cases | passed |
| project / storage | [Slot replacement](../../tests/test_fn_owner_transfers.py) | `effect/named` | 488 ownership cases | passed |
| project / storage | [Whole arrays](../../tests/test_fn_owner_transfers.py) | `effect/named` | 390 array cases | passed |
| project / storage | [Deferred transfers](../../tests/test_deferred_exits.py) | `syntax/scope` | 468 static exits | passed |
| project / storage | [Early propagation](../../tests/test_deferred_exits.py) | `effect/propagation` | Regression | passed |
| project / storage | [Early formatted return](../../tests/test_fn_named_owners.py) | `effect/named` | 4 arm pairs × 2 exits | passed |
| project / storage | [Discarded large values](../../tests/test_big_language.py) | `module/big` | Regression | passed |
| project / storage | [Graph storage in native library](../../tests/test_deepclone.py) | `basic/graph` | Regression | passed |
| project / storage | [Cycles and shared backing](../../tests/test_hash.py) | `basic/hash` | Regression | passed |
| project / storage | [Saved arena parent](../../tests/test_scoped_arena.py) | `basic/arena` | Regression | passed |
| project / storage | [Zip imports and aliasing](../../tests/test_basic.py) | `basic/zip` | Regression | passed |
| scalar / project | [Scalar composition](../../tests/test_translation_composition.py) | `render/fold` | 4 outer/mode pairs × 4 inner forms | passed |
| scalar / project | [Cache eviction](../../tests/test_rust_disk_cache.py) | `policy/cache` | Regression | passed |
| scalar / project | [Concurrent builds](../../tests/test_rust_disk_cache.py) | `syntax/run` | Regression | passed |
| scalar / project | [Interrupted build](../../tests/test_rust_disk_cache.py) | `syntax/run` | Regression | passed |
| scalar / project | [Promotion after edits](../../tests/test_using_default.py) | `options/feature` | Regression | passed |
| source / target | [Nested destinations](../../tests/test_translation_evaluation.py) | `syntax/location` | indices, aliases, offsets and bounds policies | passed |
| source / target | [Typed delivery](../../tests/test_translation_production.py) | `syntax/storage` | Regression | passed |
| source / target | [Stale typed output](../../tests/test_translation_production.py) | `syntax/run` | Regression | passed |
| source / target | [Runtime signatures](../../tests/test_translation_certificate.py) | `fragment/witness` | Regression | passed |
| source / target | [Caller expressions and locations](../../tests/test_parameter_contracts.py) | `syntax/arguments` | Regression | passed |
| source / target | [Migrated slice bounds](../../tests/test_extension_contracts.py) | `policy/language` | Regression | passed |
| source / target | [Assignment targets before operands](../../tests/test_native_policy_projection.py) | `role/write` | Regression | passed |
| worker / shared state | [Worker overlap](../../tests/test_worker_composition.py) | `effect/worker` | 100 interval pairs | passed |
| worker / shared state | [Outstanding jobs](../../tests/test_worker_composition.py) | `effect/worker` | 60 operation prefixes | passed |
| worker / shared state | [Shared tickets](../../tests/test_project_contract_composition.py) | `effect/ticket` | Regression | passed |

## Operating modes

The dedicated matrix crosses five profiles, four compile-time policies and two cache histories on this Mac. It targets 20 rules in 12 families. All other families lack a dedicated matrix sample. No configuration credit is inferred from the general suite.

* **Run** — 40/40 passed, 0 unsupported, 0 failed. 17,280/17,280 ordered value and trace observations matched. 360 additional inputs excluded because directly nesting a comprehension in a comprehension is outside the generator domain.
* **Build** — 40/40 passed, 0 unsupported, 0 failed. The compiled binary must print 42 after callback evaluation in `#run`.
* **Vet** — 32/40 passed, 8 unsupported, 0 failed. 24 safe and 8 undetermined verdicts matched the owner fixture. Unchecked vet omits the optimizer flag. The release request tests its explicit rejection. An expected undetermined response earns CLI test credit only.

| Profile | Policy | Run traces | Build | Vet |
| --- | --- | ---: | --- | --- |
| checked | normal | 864/864 | passed / passed | safe / safe |
| checked | required | 864/864 | passed / passed | safe / safe |
| checked | aggressive | 864/864 | passed / passed | safe / safe |
| checked | override | 864/864 | passed / passed | safe / safe |
| debug | normal | 864/864 | passed / passed | safe / safe |
| debug | required | 864/864 | passed / passed | safe / safe |
| debug | aggressive | 864/864 | passed / passed | safe / safe |
| debug | override | 864/864 | passed / passed | safe / safe |
| no-assert | normal | 864/864 | passed / passed | safe / safe |
| no-assert | required | 864/864 | passed / passed | safe / safe |
| no-assert | aggressive | 864/864 | passed / passed | safe / safe |
| no-assert | override | 864/864 | passed / passed | safe / safe |
| release | normal | 864/864 | passed / passed | unsupported / unsupported |
| release | required | 864/864 | passed / passed | unsupported / unsupported |
| release | aggressive | 864/864 | passed / passed | unsupported / unsupported |
| release | override | 864/864 | passed / passed | unsupported / unsupported |
| unchecked | normal | 864/864 | passed / passed | undetermined / undetermined |
| unchecked | required | 864/864 | passed / passed | undetermined / undetermined |
| unchecked | aggressive | 864/864 | passed / passed | undetermined / undetermined |
| unchecked | override | 864/864 | passed / passed | undetermined / undetermined |

Each row includes cold then warm. Cold starts with a fresh Thor cache directory. Warm repeats the request there. Warm invocations recorded more syntax hits in 56/56 successful pairs. A cold command can reuse syntax internally. The histories do not imply all caches missed or hit. The unsupported vet requests stop before compilation.

Profile flags in addition to the policy and history settings

* `checked` — defaults
* `debug` — `-debug`
* `no-assert` — `-disable-assert`
* `release` — `-o:speed`
* `unchecked` — `-o:speed` `-disable-assert` `-no-bounds-check` `-no-type-assert`

Unrun target configurations — darwin_amd64, linux_amd64, linux_arm64, windows_amd64, windows_arm64.

## Lean model comparisons

* All 80 three-way verdicts agree with Lean. {'unsafe': 16, 'safe': 56, 'undetermined': 8}
* All 48 ownership samples agree with Lean. {'true': 34, 'false': 14}
* All 36 cleanup samples agree with Lean. {'false': 30, 'true': 6}
* All 77 composition cases agree with Lean. {'false': 23, 'true': 54}
* All 164 worker cases agree with Lean. {'true': 96, 'false': 68}

## Project replays

Each project counts once. Both checks must agree on its status. An unsupported result identifies the first limit encountered in project replay. It says nothing about whether the application builds or passes vet.

* **examples** — 15/30 verified. `big_runtime`, `comptime_modes`, `deepclone`, `default_callbacks`, `implicit_returns`, `imports`, `no_alloc`, `no_alloc_io`, `or-else-lists`, `publish`, `pure_callbacks`, `scoped_owners`, `slice_access`, `string-repetition`, `switch_comparisons`.
* **local** — 2/22 verified. `big_num_demo`, `empty`.

| Unsupported project | First limit |
| --- | --- |
| `examples/basic` | demo.thor(21:15) unmodeled operator '[' |
| `examples/big_comptime` | demo.thor(10:9) unsupported declaration for 'NEXT' after '::' |
| `examples/big_integration` | demo.thor(23:5) unmodeled operator '[' |
| `examples/big_numbers` | demo.thor(86:5) unsupported shared expression 'switch' |
| `examples/big_operators` | demo.thor(18:5) expected distinct Integer slots and simple parallel values |
| `examples/comprehensions` | demo.thor(13:17) unsupported declaration for 'EVEN_SQUARES' after '::' |
| `examples/demo` | demo.thor(647:16) unsupported interpolation |
| `examples/extrema` | demo.thor(17:5) unmodeled operator '[' |
| `examples/native_run` | demo.thor(25:9) expected a closed constant |
| `examples/parallel` | demo.thor(14:40) unmodeled operator '^' |
| `examples/parameter_contracts` | demo.thor(16:12) expected a closed constant |
| `examples/pure_calls` | demo.thor(16:1) expected procedure name, found '#' |
| `examples/rust_migration` | demo.thor(21:44) expected value, found 'pure' |
| `examples/struct_arithmetic` | demo.thor(11:9) unsupported declaration for 'BASE' after '::' |
| `examples/switch-results` | demo.thor(37:25) expected portable decimal integer, found '{' |
| `local/15_puzzle` | 15_puzzle.thor(2:1) import outside the supported package model: vendor:raylib |
| `local/Dijkstra` | Dijkstra.thor(5:1) import outside the supported package model: vendor:raylib |
| `local/ascending_primes` | ascending_primes.thor(14:5) expected a literal, binding, field or table constant |
| `local/bin_tree` | bin_tree.thor(12:16) unmodeled operator '{' |
| `local/circles_on_dots` | cricles_on_dots.thor(2:1) import outside the supported package model: vendor:raylib |
| `local/double_bet` | double_bet.thor(34:24) unmodeled operator '**' |
| `local/hilo` | hilo.thor(117:14) unmodeled operator '^' |
| `local/hilo_test` | hilo_test.thor(122:5) scoped immutable binding needs a cleanup witness |
| `local/life` | life.thor(4:1) import outside the supported package model: vendor:raylib |
| `local/md5` | md5.thor(7:3) expected ::, found ':>' |
| `local/othello` | othello.thor(2:1) import outside the supported package model: vendor:raylib |
| `local/poker` | judge_test.thor(190:21) expected {, found '[' |
| `local/poker_pmap` | judge_test.thor(189:22) unsupported shared expression 'switch' |
| `local/pythagorean_tripples` | pythagorean_tripples.thor(5:9) unsupported pure signature |
| `local/react_time` | react_time.thor(3:1) unsupported library selection from core:time |
| `local/sandbox` | sandbox.thor(4:1) unsupported library selection from thor:basic |
| `local/sketch` | sketch.thor(5:1) import outside the supported package model: vendor:raylib |
| `local/sudoku` | sudoku.thor(3:1) import outside the supported package model: vendor:raylib |
| `local/tetris` | tetris.thor(2:1) import outside the supported package model: vendor:raylib |
| `local/triangle_solver` | triangle_solver.thor(6:16) unsupported declaration for 'RAD_PER_DEG' after '::' |

## Repeated checks

Repeated 19 methods across the affected modules on the same compiler. Counts above use the latest outcome once per method. Changed or initially unsuccessful results follow.

* `tests.test_translation_scope.Scope.test_surface` — failed → passed
