# Fast fn safety prototype

The checker described here began as an optional prototype. The current normative
rules are in the [fn memory-safety contract](fn-memory-safety.md): normal checked
builds enforce strict checking, assuming valid inputs. The benchmark narratives
later in this file are historical measurements of the prototype, not the current
performance gate.

```sh
thor build .                         # strict checked contract
thor build . -no-bounds-check         # explicitly drops the full guarantee
```

The legacy `--fn-safety` option accepts `strict`, `prototype`, and `off`, with
either `=` or a separate argument. `strict` is the default. Checked builds also
enforce strict when the other values are supplied. Only an explicitly unchecked
build (`-no-bounds-check`) can use `prototype` to report gaps as information or
`off` to suppress the additional lifetime diagnostics. Purity, result ownership,
and cleanup of named allocations remain build requirements.

TLS uses the same default and preserves original diagnostic locations, severity
and unsaved recovery. Proof gaps have code `thor/fn-safety-unverified` and cannot
be suppressed using `vet_ignore` or vet's unverified-summary policy.

## Historical prototype coverage

The following sections describe the opt-in builds used for the original experiments.

The checker follows allocated owners and borrowed aliases through local
bindings, value-record fields, slice views, multi-value declarations and
assignments. It diagnoses access after release, repeated release, release of
stack/static storage or rebased views, and tracked nil callback calls. It checks
returned storage after deferred actions, models late-bound cleanup expressions,
and follows scoped cleanup at block exit. Literal zero-length default slice
construction has no backing owner to release.

```thor
bad :: fn() -> int {
    values := make([]int, 2)
    alias := values[:]
    delete(values)
    alias[0] // fn safety error
}
```

Branches, switches and conditional expressions merge finite ownership states. Simple
loop break/continue transfers are tracked, and a range source's effects are
evaluated once. Known compile-time selections and
unreachable nil-guard branches are skipped. Read-only scalar copies and header
queries such as `len(values)` retain their distinction from backing-store reads.
The checker respects source/command bounds-check settings and assertion elision;
it does not turn disabled checks back on.

Switch subjects and tested matches run once in source order. Statement switches,
expression and multiple-result switches, relational/range cases, selected
`#switch` branches, finite tagged union narrowing, default, break and fallthrough
edges are modeled. Selected declaration-form `#switch` statements retain their
enclosing cleanup scope. Unselected branches do not contribute effects.

Heap facts distinguish inline record/array copies from copied slice/pointer
headers. Constant element locations and record fields receive precise updates;
unknown indices merge all possible overlapping writes. Negative tail indices
normalize against known fixed lengths or overlap unknown element locations. Slice offsets preserve
the backing owner. Nil guards refine stable callback/pointer cells. Helper
summaries preserve field/element reads, releases, stores, pre-call aliases and
the liveness of references stored into caller-owned containers. Release-before-
read conflicts are checked when arguments alias, including nested fields.
Variadic packs preserve their element owners. Borrowed compound literals keep
their backing scope. Required non-null pointer/callback facts propagate from
helpers to their callers instead of being silently assumed for local nil values.
Forwarding a nil callback as a value remains distinct from invoking it.

Direct, mutual, generic and callback recursion use bounded fixed-point summary
iteration. Provisional summaries are never treated as the final proof: every
round rechecks bodies and diagnostics, and acceptance requires stable summaries.
Source and concrete binding keys remain part of each summary. Exhaustion or
growing heap/path shapes produce explicit incomplete checks.

Procedure summaries record input reads, input release effects and returned
ownership. A helper is analyzed once per resolved procedure/type substitution
within a command. Multiple call sites reuse its summary. Runtime callback
alternatives are bounded; opaque `fn` inputs use the valid-input callback
contract. Constant aliases, generic call sites, callback specializations, named
arguments, independent owned results and explicit `#run` share this analysis.
A named actual expression is evaluated once in the abstract flow.

The existing purity, type/schema, borrowed-result and native compiler checks
continue to apply. The prototype neither replaces those passes nor introduces
implicit cloning or runtime lifetime tracking. A regression compares emitted
native source with the feature enabled and disabled.

## Execution and cache ordering

The original-source pass runs before scheduling automatic compile-time work or
`#run`. Evaluation helpers inherit the mode and concrete specialization facts.
Known bad bodies therefore fail before native helper execution. A warm `#run`
cache cannot bypass validation of a changed source body.

Summaries are kept only within their resolved analysis command. There is no new
persistent proof cache. Existing parser, metadata and evaluation caches retain
their dependency/configuration validation, while the new pass runs again on
warm builds. Disabled builds skip it entirely.

## Explicit limitations

The prototype assumes borrowed inputs are valid and live throughout the call.
Callback inputs must identify valid non-null implementations with the required
contract. Unrestricted `proc` callers are outside this pass; those entry
preconditions are not checked throughout arbitrary caller code. The compiler,
reviewed primitives, native SDK and generated scratch/result promotion remain
trusted implementation boundaries.

The current flow domain is deliberately limited. Reported gaps include:

* Unstructured/labeled transfers, unsupported value expressions and switch
  conditions whose required compile-time selection cannot yet be established.
* Branch-dependent replacement of owners whose selected-reference/liveness
  correlation is lost at a join.
* Nonconvergent recursive summaries, uninstantiated generics and unselected
  type-dependent branches.
* Unreviewed native/indirect callees, unresolved result types, and unknown
  callback initialization. Arbitrary backend big-number APIs still need their
  own contracts; language numeric operators and the reviewed clone are covered.
* Unbounded escaping graphs, unresolved variant shapes, projected address
  expressions and calls whose input alias ordering cannot be proved. Existing
  public `fn` schema restrictions still reject recursive reference types.
* Nullable entry graphs that require cyclic or over-budget nullability expansion,
  and more than sixteen entry contexts for one procedure specialization.
* Repeated stack/heap generations with outstanding aliases, dynamic-array
  spread appends of reference-bearing elements, nonstandard container growth,
  bulk reference-element copies, compound arithmetic on non-numeric
  reference-containing values, complex deferred cleanup and custom allocator
  effects. Potential relocation
  invalidates old aliases unless unchanged capacity is proved; it never assumes
  that an allocator will happen to grow in place.
* Cleanup of an opaque result through an unstable element index. Independent
  constant-index elements have distinct owners; unknown indices must not invent
  independence.
* Bounds checks disabled without a corresponding static bounds proof.
* Analysis beyond the fixed budgets. Limits never establish safety.

The budgets are four loop-state passes, sixteen recursive-summary rounds,
eight callback alternatives, 64 AST nesting levels and 64 active procedure
specializations, sixteen nullable entry contexts per concrete procedure,
512 storage/liveness facts per frame and 32,768 frame steps.
Type/aggregate traversal was limited to 24 levels in the prototype.
Its strict mode rejected the gaps the prototype could identify. The original
experiment left heap invalidation, allocator and initialization contracts,
native helpers, control flow and runtime lowering as obligations for the
subsequent implementation. The current rules are in the
[fn memory-safety contract](fn-memory-safety.md).

## Managed storage and entry contracts

Language `Integer`/`Rational` constructors, operators, scalar value copies,
Rational component getters, assignments and cleanup follow the compiler's
managed numeric lowering. Direct numeric copies own independent storage;
whole record/array copies remain shallow. Cleanup resets the selected numeric
slot to zero, while aliases in a copied aggregate still refer to the old payload.
Known zero/default numeric storage has no allocation to release. Multi-assignment
owns all numeric right-hand values before any target is released, including swaps. The existing
rule requiring an owned `fn` result remains in force; for example, a generic
helper can explicitly return `big.clone(value)` rather than forward a borrowed
input. Native backend operations are not implicitly trusted by this contract.

For ordinary dynamic arrays, `append`, `reserve` and zeroing `resize` update the
tracked header and preserve shallow element references. Known length/capacity
bounds prove in-capacity operations; otherwise relocation is possible and old
headers/views cannot be used as if retargeted. Shrink/regrowth zeros newly exposed
cells. Negative reserve/resize requests follow the runtime's no-op/clamping
behavior. A nil header pointer follows the runtime's no-op branch, including
through a helper's nullable entry. Unknown sizes retain conservative initialization
facts. These are
analysis facts: no checks, copies or allocator wrappers are added at runtime.

Opaque pure callbacks share the existing independent owned-result contract,
including nested records, arrays, unions, slices, strings and managed numbers.
The pass materializes typed result members on demand and gives distinct constant
indices distinct owners. Result-shape metadata lives in each state and cached
specialization, so generic instantiations cannot overwrite one another's types. Copies of a header still share the same owner. Returned
callback values may be nil; a guard establishes callability. Ordinary unknown
procedure calls receive no such pure-function contract.

Finite local graphs preserve pointer identity and cycle backedges during
snapshots. Helper summaries export reachable heap cells separately, so a cycle
is not infinitely unfolded or replaced with an invented independent owner.
Deep return checks include materialized lazy children and grandchildren. Replacing
a freed child repairs that cell without erasing other aliases' release history.
Array slice views preserve their element identities.
Dangling payloads remain errors when accessed; freeing a live outer allocation
is shallow and does not read already-freed children. Public recursive input/result
schemas retain their existing language restriction. This supports local cycles
without introducing arbitrary recursive external graph contracts.

Helpers with nil-dependent control flow receive cached entry summaries keyed by
concrete type substitutions and bounded pointer/callback nullability facts.
Nil-entry stores, releases and returns are analyzed in their actual branches;
a non-null-only summary cannot stand in for them. Guarded nullable callbacks
are distinct from unguarded calls. The ordinary non-null summary remains shared
when no additional entry facts are needed. Cyclic nullability expansion and
excessive entry specialization fail closed.

The executable contracts are in [compiler tests](../tests/test_fn_safety_contracts.py)
and [TLS tests](../tests/test_fn_safety_tls.py). They include checked runtime,
assertion-disabled and unchecked-release oracles, aliases, generic callbacks,
nested results, `#run` cache revalidation, and unchanged generated-source checks.
This round kept the extra analysis opt-in.

## Historical performance experiment

The experiment compares the same release compiler with the pass disabled and
enabled. Paired build order alternates to reduce first/second-run bias. Cold
runs get empty disposable compiler data caches; the installed frontend and OS
page caches remain available. Warm runs reuse separate, prewarmed caches for
each mode. One Odin worker is used throughout. Output programs, object files
and temporary caches are removed automatically.

The synthetic workload contains 200 `fn` declarations using borrowed slice
aliases and scalar results. A second synthetic workload has 40 functions using
owned slice results, generic clones and callbacks. A plain program measures the
no-fn control. Real workloads include `hilo_test`, `poker_pmap` and
`examples/parallel`. The report
records every timing pair, median overhead, a bootstrap interval, analysis
phase time, summary counters and informational proof gaps. Analysis profiles
are taken separately from the wall-clock comparison.

The acceptance target is at most 5% overhead. Coverage and diagnostic accuracy
are additional requirements before making any safety checking mandatory. A
small sample meeting the timing target alone is insufficient.

The original six-workload prototype was measured on November 28, 2026 with the
optimized native compiler on this ARM64
Mac (Darwin 24.6.0), using seven pairs per workload and temperature:

| Workload | Cold overhead | Warm overhead | Safety phase, profiled separately |
| --- | ---: | ---: | ---: |
| `hilo_test` | +0.52% | -0.02% | 0.67 ms |
| `poker_pmap` | +0.02% | +0.43% | 1.85 ms |
| `examples/parallel` | +0.45% | -0.39% | 0.06 ms |
| Plain no-fn control | +0.33% | -0.42% | 0.001 ms |
| 200 borrowed-slice functions | -0.93% | +0.06% | 1.72 ms |
| 40 owned-result/callback callers | +0.26% | +0.22% | 1.80 ms |

Overheads are medians of paired percentage differences, rather than ratios of
the independent medians. Negative measurements reflect timing noise, not an
optimization. Every median and every upper endpoint of the exploratory 95%
bootstrap intervals was below 5%; the largest upper endpoint was 2.96%.
This sample meets the timing target on this host. It does not establish a bound
on other projects or platforms. Wall-clock measurements include resolver
preparation and all downstream compiler work; the safety phase column records
only its own inclusive span.

The synthetic slice workload analyzed all 200 summaries without a reported gap.
The owned/callback workload analyzed 42 summaries, reused 40 cached summaries
and reported no gaps. `hilo_test` analyzed one summary without gaps.
`poker_pmap` analyzed eight summaries, five without a reported gap; its four
informational findings concern two switch operations and two stores through
indexed/indirect aliases. `examples/parallel` currently uses `proc` callbacks
and has no user `fn` roots, so it measures the quick skip path. None of these
coverage counters constitutes a safety certificate.

The checker remained disabled by default in that revision. The next round
addressed switch control flow and heap effects.

[Raw timing pairs, intervals, counters, gaps and validation inventory](benchmarks/fn-safety-prototype-2026-11-28.json)
are retained with the compiler binary hash. All temporary benchmark caches and
generated outputs were removed after measurement; project sources were unchanged.

### Switch, heap and recursion round

The expanded experiment also includes 32 recursive slice readers and 32
heap/switch functions using shared records and callback fields. All workloads
compare the same optimized compiler with the pass disabled and enabled.

The final optimized compiler was measured on the same ARM64 Mac, using seven
alternating pairs per temperature and workload:

| Workload | Cold overhead | Warm overhead | Safety phase, profiled separately |
| --- | ---: | ---: | ---: |
| `hilo_test` | -0.02% | +0.38% | 0.90 ms |
| `poker_pmap` | -0.60% | +0.37% | 3.35 ms |
| `examples/parallel` | -0.14% | -0.21% | 0.06 ms |
| Plain no-fn control | +0.22% | -0.75% | 0.002 ms |
| 200 borrowed-slice functions | +0.09% | +0.58% | 2.94 ms |
| 40 owned-result/callback callers | +0.17% | +0.47% | 2.56 ms |
| 32 recursive slice readers | +0.64% | +0.62% | 2.14 ms |
| 32 heap/switch functions | +0.57% | +1.39% | 4.98 ms |

Every median and every reported interval upper endpoint is below the 5% target.
The largest positive median is 1.39%, and the largest exploratory 95% bootstrap
upper endpoint is 2.10%. As before, negative values represent timing noise.
This is a host/workload sample, not a universal bound.

All eight workloads reported zero prototype gaps. `poker_pmap` now has eight
complete summaries out of eight, replacing the original four switch/store
findings. The recursion workload has 32 complete summaries after fixed-point
rechecking. The heap/switch workload has 33 complete summaries, including its
shared callback, with 32 summary reuses. These counters measure the prototype's
reported coverage and do not establish the full safety guarantee.

The final source passed 76 focused compiler/TLS tests on both development and
release builds. Across the selected surrounding suites, 230 distinct
compiler/editor tests passed, together with 136 Rust unit tests and seven
assertion-hygiene checks. Checked and assertion-disabled/unchecked runtime
oracles use explicit comparisons and conditional panics. Native source equality
tests cover switches, recursive calls, aliases and heap operations.

[Raw measurements and validation inventory](benchmarks/fn-safety-flow-2026-11-28.json)
include the final binary hash, all paired timings, intervals, counters and
selected test names. Temporary programs and caches were cleaned automatically.

This experiment met the performance target. The checker remained opt-in at
that revision because several memory operations still lacked proof rules. The [mandatory-checking gate](fn-memory-safety-plan.md#gate-for-mandatory-checking)
records the remaining requirements. A completed mandatory checker must reject
unproved cases instead of introducing an unsafe `fn` form.

Reproduce the experiment after building the release compiler:

```sh
fn_baseline_dir=$(mktemp -d)
git worktree add --detach "$fn_baseline_dir/upstream" 86a359a
python3 "$fn_baseline_dir/upstream/tools/build_compiler.py"
python3 tools/build_compiler.py
python3 tools/benchmark_fn_safety.py \
  --baseline-revision 86a359a --baseline-compiler "$fn_baseline_dir/upstream/rust/target/release/thor-rust" \
  --project hilo_test=~/Code/Thor/hilo_test \
  --project poker_pmap=~/Code/Thor/poker_pmap \
  --repeats 7 --output /tmp/fn-safety-benchmark.json
git worktree remove --force "$fn_baseline_dir/upstream"
rmdir "$fn_baseline_dir"
```

The focused tests are `tests.test_fn_safety` and `tests.test_fn_safety_tls`.
They include checked/unchecked runtime oracles, assertion elision, original
source ranges, aliases, callbacks, generic specializations, cache invalidation
and rejection before compile-time helper execution.

`tests.test_fn_safety_flow` extends that coverage to switches, heap cells,
ordered aliased effects and recursive summaries. Tests include stored dangling
locals, stale aliases after element replacement, weak element/field updates,
tagged variants, callback cells and warm recursive `#run` cache invalidation.

The initial round passed 37 focused compiler/editor tests against both development and
optimized compilers, 172 distinct compiler/editor regressions across the selected
suites, 136 Rust unit tests and seven assertion-hygiene checks. The focused 37
are included in the 172. The broader suites cover result ownership, pure callback
types, lifetime vetting, compile-time modes, CLI controls and extension contracts.

Run the focused regressions with:

```sh
python3 tools/test_compiler.py --match 'tests.test_fn_safety' \
  --output /tmp/fn-safety-tests.json
```


### Managed storage, relocation, graph and entry round

The third experiment extends the same protocol to thirteen workloads, including
five new contract workloads with 24 callers each. All cold and warm paired
medians meet the 5% target on this ARM64 Mac. The largest cold overhead is
3.08%, the largest warm overhead is 2.01%, and the largest exploratory
interval upper endpoint is 3.86%. All thirteen workloads report zero
prototype gaps. The nullable-entry workload explicitly exercises a cached nil
specialization and repeated summary reuse.

The final release compiler passes 106 focused compiler/TLS test methods, with
278 distinct regression methods in the wider validation inventory, 136 Rust
unit tests and seven assertion-hygiene checks. Checked, assertion-disabled and
unchecked runtime tests cover the new managed/growth/graph/entry contracts.

The [benchmark report](benchmarks/fn-safety-contracts-2026-11-28.md) includes
build times and analysis-phase costs, with links to every timing pair, the
compiler/source hashes and the validation inventory. The strengthened nullable
benchmark retains its earlier callback-only measurements for comparison.
Temporary caches and generated programs were removed automatically.

This prototype revision shipped with checking disabled by default. Its results
cover the prototype only. The mandatory checker requires its own correctness
and performance measurements.
