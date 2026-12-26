# Transpiler conformance inventory

Start with the [language rules](language-rules.md). Each stable rule ID in
[semantics.json](semantics.json) names individual executable tests, with optional
finite domains and scoped Lean claims. Run `python3 tools/check_semantics.py`
to check coverage and document consistency, or add `--run` to execute the cases.

This inventory follows a program from Thor source to its observable behavior. The [feature index](../README.md#thor-extensions) also has executable examples. A passing example establishes its particular result. The table identifies stronger checks where available and the dimensions those checks leave open.

[ThorLower](../proofs/ThorLower.lean) proves that lowering a model of
short-circuit expressions, branches, returns and defers preserves the full
event sequence and captured return value. The [translation checks](../tests/test_translation_validation.py)
compare real executions with both a separate reference and the Lean model.
They cover four expression shapes and all 32 Boolean inputs per shape, with
a comparison switch, optional fallback and nested cleanup. The general
theorem covers the model. The link to emitted Odin is tested on these cases.

The [translation validator](language-rules.md#checking-an-expression-translation)
checks actual Odin for integer intervals, subscripts, slices and comparison
switches, plus selected [additional passes](language-rules.md#checking-additional-passes)
through compile-time execution. The [initial tests](../tests/test_translation_sites.py)
and [cross-feature tests](../tests/test_translation_passes.py) exercise
deliberately incorrect translations. The proofs apply to the normalized
operations. Replaying a file does not imply that every statement in it has
a formal model. Consult each rule's evidence for the exact scope.

For a [closed single-file program](language-rules.md#checking-a-complete-program),
`--program` checks the complete normalized source and Odin streams against a
common typed derivation. The [program tests](../tests/test_translation_program.py)
include a reordered comparison that still compiles and prints a different
answer. The [model review](validation/translation-model.md) records which
assumptions remain at the boundary.

[Project verification](language-rules.md#checking-a-project) extends replay
to exact file sets and imports. The [composition suite](../tests/test_translation_composition.py)
checks actual compiler output, independent runtime observations and negative
kernel propositions. The [workflow](../.github/workflows/translation.yml)
rechecks both the proofs and their executable examples.

| Language or compiler surface | What supplies the verdict | Limit of that evidence |
| --- | --- | --- |
| Source discovery, build tags, mixed Odin/Thor, migration, reflection | [File selection](../tests/test_source_discovery.py), [migration](../tests/test_migrate.py) and [executable contracts](../tests/test_extension_contracts.py) exercise selected files, migrated native bounds and reflected names. | Native comparisons cover fixtures drawn from Odin. Arbitrary Odin projects and target combinations remain open. |
| Lexing, parsing, lexical scope, package imports, selected and wildcard imports, aliases and `using` | [Compiler acceptance](../tests/test_rust_compiler.py), [import resolution](../tests/test_imports.py), [bindings](../tests/test_rust_lexical_bindings.py) and [using](../tests/test_rust_using_parity.py) check shadowing, file scope and failures. | These are hand-selected scope shapes and token boundaries. |
| Immutability, copies, slice parameters, `#ro` and `#mut` | [Slice access](../tests/test_slice_access.py), [copy rules](../tests/test_slice_copy_hardening.py) and [parameter contracts](../tests/test_parameter_contracts.py) distinguish legal reads/copies from rejected writes and escapes. | Rejection is checked on selected programs and call graphs. |
| Inferred arrays, membership, interval endpoints and generic constraints, spread min/max | [Array and membership execution](../tests/test_rust_compiler.py), [range tests](../tests/test_ranges.py), [type contexts](../tests/test_membership_typing.py) and [extrema](../tests/test_extrema.py) check results, empty inputs, side effects and invalid operands. | A logical result alone cannot detect eager evaluation. Only cases with a counter or trace establish frequency. |
| String repetition, sequence concatenation, exponentiation, struct arithmetic/bitwise/shift/power and compound assignment | [Repetition](../tests/test_string_repetition.py), [concatenation](../tests/test_concatenation.py), [power](../tests/test_power.py), [struct operations](../tests/test_struct_bitwise_power.py) and [padding](../tests/test_struct_padding.py) compare values, types and errors. | Scalar widths, generic field layouts and lvalue shapes are sampled. |
| Negative indices/slices, sets, typed ranges and loop indices | [Index and set execution](../tests/test_t13_t17.py), [temporary ownership](../tests/test_rust_temporary_parity.py) and [typed loops](../tests/test_typed_loops.py) exercise values, bounds, invalid types and cleanup. | Map and set traversal order is unspecified. Test membership or contents unless the source has a defined order. |
| Multiline ternaries, native `when`, runtime switch statements/values, comparisons, multiple results and `#switch` | [Core expressions](../tests/test_thor.py), [conditional selection](../tests/test_when.py), [switch assignment/return](../tests/test_switch_results.py), [comparisons](../tests/test_switch_comparisons.py) and [diverging arms](../tests/test_switch_diverging.py) check selected values, skipped arms and legal exits. | Native selection, Thor helper generation and constant selection are distinct execution paths. |
| Optional results, `or_panic`, singleton and list `or_else`, positional discards | [Panic status and source location](../tests/test_or_panic.py) and [fallback lists](../tests/test_or_else_lists.py) check success, failure, arity, positional errors and lazy defaults. | Fatal-path tests observe exit and diagnostics. Successful value comparisons alone cannot detect extra evaluations. |
| Formatted strings, formatting helpers, multi-result fields, dynamic width, temporary ownership | [Tuple fields](../tests/test_rust_fstring_tuples.py), [dynamic widths](../tests/test_dynamic_width.py), [buffer formatting](../tests/test_formatting_buffers.py) and [lifetimes](../tests/test_fstring_lifetimes.py) exercise bytes, field/width order and cleanup. | Supported format combinations are sampled. A field can have the right text even when evaluated twice. |
| Comprehensions over sequences, ranges, maps and sets, filters, flattening and merging | [Comprehension tests](../tests/test_comprehensions.py) check source/bound frequency, filter before output, key before value, duplicate keys, allocation failure and compile-time results. | One loop clause is supported. Syntactically nested comprehensions have an explicit rejection test. |
| Generic and dependent type defaults, `result_type_of`, callback defaults, overloads, aliases and caller metadata | [Generic defaults](../tests/test_defaults.py), [pmap result shapes](../tests/test_pmap.py), [README examples](../tests/test_readme_examples.py) and [metadata](../tests/test_parameter_contracts.py) check inference, value layouts, diagnostics and original call text. | A correct inferred signature or return value alone says nothing about how often a runtime argument ran. |
| Pure functions, implicit returns, pure callback types, ownership and SoA | [Returns](../tests/test_implicit_returns.py), [callback contracts](../tests/test_pure_callbacks.py), [ownership](../tests/test_fn_result_ownership.py) and [safety checks](../tests/test_fn_safety_guarantee.py) exercise acceptance, rejection and runtime behavior. The [branch-alias model](../tests/test_fn_safety_branches.py) independently checks bounded reads. | See the [valid-input contract](fn-memory-safety.md). The alias enumeration covers one branch and two backing owners. |
| Scoped owners, allocation-free code, arbitrary-precision Integer and Rational | [Scoped cleanup](../tests/test_scoped_owners.py), [allocation-free checks](../tests/test_no_alloc_edges.py), [panic paths](../tests/test_no_alloc_failure.py) and [big-number execution](../tests/test_rust_big_execution.py) check rejection, values and ownership at runtime. | SDK calls, allocation failures and ownership graphs have selected witnesses. |
| Explicit and automatic compile time, `#runtime`, four evaluation modes, generics, serialization and cache reuse | [Mode comparisons](../tests/test_comptime_modes.py), [execution and cache contracts](../tests/test_extension_contracts.py), [edited builds](../tests/test_edited_builds.py) and [native numeric round trips](../tests/test_transpiler_boundaries.py) compare cold/warm values, runtime materialization and failures after edits. | Runtime I/O cannot serve as a compile-time oracle. Compile-time traces must be returned as data. |
| Basic and runtime libraries, printing, conversion, reductions, map/filter, pmap specialization, sorted copies, arenas, deepclone, hash and named zip views | [Basic extensions](../tests/test_basic_extensions.py), [specialization](../tests/test_pmap_specialization.py), [arenas](../tests/test_scoped_arena.py), [deepclone](../tests/test_deepclone.py), [hash](../tests/test_hash.py) and the [executable tour](../tests/test_readme_examples.py) cover results and ownership. | Parallel map preserves result order. Callback execution order across workers has no such guarantee. |
| Attributes, directives, vet, suppressions and edits | The [directive reference](attributes-and-directives.md), [native vet](../tests/test_native_vet_features.py), [unused](../tests/test_unused_attributes.py), [suppressions](../tests/test_vet_ignore_sets.py), [lifetime analysis](../tests/test_lifetime_vet_hardening.py) and [immutability oracle](../tests/test_vet_immutable_oracle.py) cover diagnostics and edits. The [configuration contract](../tests/test_extension_contracts.py) rebuilds after apply. | Vet can report an unverified finding. A clean result is meaningful within the tested configuration and the particular analysis. |
| Native emission, helper hygiene, source locations, diagnostics, build modes and publishing | [Parallel vs serial lowering](../tests/test_rust_parallel.py), [diagnostic ranges](../tests/test_diagnostic_hardening.py), [branch locations](../tests/test_branch_locations.py), [native policy projection](../tests/test_native_policy_projection.py) and [publishing](../tests/test_publish.py) check artifacts, source identity and behavior. | Generated-text checks establish structure. Execution establishes semantics only for the exercised inputs and target. |
| Compiler diagnostics as delivered to the editor | [General TLS diagnostic regressions](../tests/test_diagnostic_hardening_tls.py) cover native errors, generated expressions, generic selection and unsaved edits. The [bounded cleanup diagnostics](../tests/test_deferred_exits_tls.py) also check the file and UTF-16 span of every related note, definite versus unverified errors and whether the suggested repair clears the finding. | These tests exercise the language-server protocol. Editor rendering and diagnostic wording elsewhere have separate coverage. |

The installed editor, debugger UI and setup scripts have their own integration suites. They cannot independently determine whether a lowering preserved evaluation order.

## Bounded evaluation-order checks

The [evaluation-order suite](../tests/test_evaluation_order.py) records a site identifier on each visit. An independent Python model predicts both the ordered trace and the final value. An empty trace is the expected result for an unevaluated type query. A wrong value, extra visit, missing visit or reorder fails the check.

| Bound | What it checks |
| --- | --- |
| 48 ordered pairs drawn from runtime switches, optional fallbacks, interpolated strings, filtered comprehensions, computed callbacks, ternaries and inferred arrays with negative indices | Each pair runs with all nine combinations of two three-valued inputs, giving 432 runtime cases. The same 432 combinations run inside explicit `#run`, returning the trace as data. Runtime callbacks record entry into the chosen procedure. Compile-time callbacks use a pure `fn` and distinguish the selected target by its return value. Direct comprehension-in-comprehension is excluded by the syntax. |
| All eight positional discard masks over three results | Each mask runs on success, failure, and a skipped switch arm. The test distinguishes evaluating a discarded default from evaluating a kept default, including the all-discarded case. |
| All eight subsets of a three-element source | A map records key and value visits separately, including overwrites of one key. A flattening comprehension records each creation of a spread array. |
| Six container expressions, two operators, hit and miss | The suite compares the order of the needle, container, array elements and interval endpoints for `in` and `not_in`. |
| Addressable and temporary arrays | A plain Odin loop supplies a second reference for observing writes to later elements during iteration. Ordinary Thor loops, typed-index loops and comprehensions run over six sources, including a generic array, a row stored in a map, an effectful index and an array returned by value. |
| Four valid signed indices and three branch inputs | Indexed struct compound assignment, scalar power, inferred arrays, negative slice bounds and short-circuit membership share one trace. |
| Computed callbacks returning one or multiple results | Formatting and `or_panic` inside switch arms check call and argument order. `result_type_of` separately checks that a factory, index and arguments execute zero times while invalid argument types still produce a diagnostic. |

Run `python3 tools/test_compiler.py --match 'tests\.test_evaluation_order\.'` to reproduce the suite. Runtime checks include checked, assertion-disabled and unchecked release builds. The compile-time matrix uses required mode and unchecked override mode. The oracle lives outside the generated program and still checks the trace when assertions are disabled.

Two deliberately faulty changes in a disposable compiler verified that the trace distinguishes programs with identical final values. Reversing the arguments to set membership changed `needle, container` to `container, needle`. Duplicating every successful filter evaluation added one visit before the corresponding map key.

These bounds cover two inline constructs at a time and up to three loop iterations in the generated matrix. Greater nesting, unbounded loops, target-specific code generation and concurrent schedules remain outside that enumeration.

## Bounded cleanup and return checks

The [cleanup suite](../tests/test_deferred_exits.py) gives two slice allocations distinct identities. Its Python oracle keeps a stack of the actions registered on each path, resolves the current named result when a deferred action runs, and records the owner that reaches the caller.

| Bound | Observable verdict |
| --- | --- |
| 468 generated functions with two possible exits. Each cleanup position can do nothing, rebind the result to either owner, or delete either owner or the current result. | Compiler checking accepts all 134 safe functions and rejects the other 334. Each rejection must point to the predicted return or duplicate cleanup. Safe functions also pass the native backend in separate batches. |
| All 16 pairs of owner selection and deferred release across two branches followed by a shared return. | All four safe functions compile with the shared return and deliver the expected slice on both paths. All 12 unsafe functions report the shared return and a matching release and allocation from a failing arm. The TLS edit test checks those source ranges as the fault moves between arms. |
| Nine combinations of inner and outer slot replacement across seven routes. The routes use bare return, explicit return, labeled break, labeled continue, failed `or_return`, explicit switch `fallthrough` and ordinary loop completion. | All 63 runtime traces and surviving owner tags must match both the Python oracle and explicit `#run`. A tracking allocator checks that exactly one whole payload reaches the caller and that releasing it balances allocations. Four additional routes check the live allocations between scoped and explicit defers. |
| Twelve generated functions in a live TLS document, followed by an unsaved edit that changes the failing exits and a repair. | The [editor suite](../tests/test_deferred_exits_tls.py) checks severity, result name, URI and complete UTF-16 ranges for the exit, release and allocation. A second edit test checks that two deferred cleanups of the same owner point to the one that executes second, even when it appears first in the source. |

Run `python3 tools/test_compiler.py --match 'tests\.test_deferred_exits(_tls)?\.'`. The static matrix uses two owners, one branch and up to two executed registrations per exit. The execution matrix uses nested scopes and at most two outer iterations.

Two deliberate changes to disposable copies of the execution fixture each failed seven comparisons. Dropping one deferred trace write changed `4321` to `321` while preserving the owner. Replacing the returned owner changed its tag from `23` to `17` while preserving the trace.

## Composition across passes

- **Signed slicing.** The [sequence oracle](../tests/test_signed_slice_interactions.py) enumerates all 46 valid combinations of omitted and signed endpoints on a three-element sequence. Each receiver and explicit endpoint must run once in source order. The result must match the independently computed length and endpoints in checked, assertion-disabled and unchecked optimized builds.
- **Configuration and cache changes.** The [extension contracts](../tests/test_extension_contracts.py) change a generic helper and a configuration value independently, then restore the original inputs. Each of five builds with a shared cache must agree with an uncached build and arithmetic expectations for two instantiations.
- **Odin compatibility after migration.** A generic procedure with colliding identifiers applies a callback to every half-open subview of a four-element array. Both native Odin and migrated Thor must agree with an independent count of how many views include each element. The [upstream corpus](upstream-integration.md) supplies broader examples.
- **Memory verdicts.** The [selection tests](../tests/test_project_selection_proofs.py) check the reachable allocation across eight switch patterns, three integer inputs and two switch forms. Other cases cover views through cyclic records, saved callbacks, replaced fields and per-file bounds. Negative programs are checked statically.
- **Caller and storage invariants.** The [fixed storage checks](../tests/test_project_fixed_storage.py) vary literal forms, array copies and replacement, element bindings, named returns and deferred cleanup. For calls with a side effect in one argument, the tests independently vary argument order, aliasing and the callee's contract. A checked function's input proof starts after argument evaluation.
- **Backend recovery.** On Unix, if an Odin `build` or `check` process exits on SIGSEGV without output, Thor can retry compilation once with one worker. The [process tests](../rust/src/evaluationexec.rs) simulate both recovery and repeated failure. Explicit thread counts, raw diagnostic forwarding, timeouts and actual program execution stay outside this retry. A compile-time helper retains its original compilation deadline.

These are bounded comparisons. Larger alias graphs, arbitrary sequences of edits, other targets and unmodeled library effects still require independent evidence.
