# Core 8.12d · Semantic decisions from parsed source

[Roadmap](translation-core.md#812--production-correspondence) ·
[Production requirements](translation-correspondence.md) ·
[Lean examples](../../tests/translation_semantic.lean) ·
[Regression tests](../../tests/test_translation_semantic.py)

## What a successful derivation establishes

Start with a source image, project root, build definitions and resource
bounds. [`ThorSemanticBoundary.derive`](../../proofs/ThorSemanticBoundary.lean)
computes the active files, typed call graph and ordered physical result
signatures. It takes no observer report or list of expected declarations.
The two layout algorithms give the same answer, including when a layout
cannot be computed. The `native` argument selects the incremental layout
algorithm modeled in Lean. Neither branch calls Rust.

* `exact` identifies the keys with the reachable specializations of the
  modeled project, without duplicates. `result` follows a declared output
  by position through substitution, preserving its label and deriving
  its size and alignment. The physical result table is computed separately
  from the resolver report.
* `comparison` characterizes the existing two-run observer check. Given
  successful derivation, acceptance is equivalent to the first observation
  being the canonical one and the second being identical. An observer that
  repeats the same wrong answer still fails.
* [`ThorSemanticProgram.scan`](../../proofs/ThorSemanticProgram.lean)
  computes its own local check list. It checks direct binding writes,
  each recognized `fn`, each explicit contract even if unused, and each
  resolved use of a contracted declaration. `reviewed` recovers every
  required decision from a successful scan. `sameFile` connects an
  independently successful scan of an active source to the same packet
  and source marks in the project index.
* A check has three outcomes. A successful check establishes just the
  property it checked. A mandatory diagnostic records the phase, reason
  and original source ranges. A missing derivation means unsupported.
  `mandatory` and `outside` show that neither of the latter two outcomes
  can produce an artifact through the modeled query gate.

The two entry points have different domains. A project may have a typed
call graph even when its effects require cross-file analysis. A flat
slice ownership check may apply to a body beyond the typed graph reader.
A successful scan alone says nothing about the validity of unrelated
expressions in an ordinary procedure.

## Evidence by requirement

The rows below follow the eleven entries assigned to 8.12d in the
[production inventory](translation-correspondence.md). The last column
records what the subsequent implementation and composition proofs still owe.

| Requirement | Derived evidence | Remaining boundary |
| --- | --- | --- |
| `selection.guards` | [Scope](../../proofs/ThorSemanticScope.lean) uses selected headers and one configuration for both the active index and the positional record. Disabled files retain their slot without an index. Modeled packet reuse with fitting keys and valid actions gives the same results. | Physical discovery, native flags, all guards and actual cache histories. |
| `binding.names` | The restored packet reconstructs the lexical frames, ordered links and active bindings. [Calls](../../proofs/ThorSemanticCalls.lean) connects typed references to declaration witnesses. Promotion excludes unrelated lexical frames. | Every native lookup path, including all capture and promotion forms. |
| `binding.calls` | A selected use links to an analyzed child, admitted substitution, defining-scope defaults, a permutation of the actual arguments and a substituted result. | Completeness of the modeled candidates and matching the full compiler's ranking rules. |
| `binding.callbacks` | Every node must have a flow summary. `reachable` constructs a successful traversal for each finite modeled call path and covers its concrete origins. The summary may contain extra origins. | Every execution must induce such a path. Full extraction of higher order effects and arbitrary native recursion is open. |
| `types.values` | Canonical observation compares type facts, reference identities, arguments, defaults and indirect plans for the reachable keys. | All implicit conversions, inferred constraints and Odin contextual typing. |
| `types.layout` | [Layout](../../proofs/ThorSemanticLayout.lean) recovers record members and specialized results. It keeps logical cells separate from physical offsets and includes blank fields in both. Standard 64-bit arm64 and amd64 layouts are modeled. | Other ABIs, custom layouts, full reflection and calling conventions. Descriptor widths still depend on target ABI assumptions. |
| `types.storage` | [Effects](../../proofs/ThorSemanticEffects.lean) follows a local initializer to its allocation slot and composes checked subview offsets. A view remains borrowed even when it covers the entire slice. | Source derivation of arbitrary recursive aggregates, relocation, reused generations and byte-level storage. |
| `static.local` | [Sites](../../proofs/ThorSemanticSites.lean) resolves direct identifier assignments using both declaration and binder slot. It preserves the precise origin of a grouped immutable binding. | Path writes through fields, indexes and pointers require their own permission evidence. |
| `static.effects` | Both modeled branches are expanded, including early returns, block cleanup and nonreturning prefixes. `allExits` gives a valid lowered owner state and closure on every normal path. | Loops, arbitrary expressions and interprocedural extraction of these paths. |
| `static.contracts` | [Contract](../../proofs/ThorSemanticContract.lean) reads guarded `.take` and `.consume` separately from the scheduled releases in the body. The caller checks all actuals against one pre-call state and every continuation. `dischargedOnReturn` rules out a surviving transferred input. | Additional contract forms, arbitrary control flow and deriving ambient loans and worker states from concurrent source. |
| `static.diagnostics` | The query gate rejects mandatory errors at the relevant UTF-8 byte range. Regressions compare source locations and messages at ordinary build settings and with assertions disabled. | Complete native diagnostic ordering, renderer, advice, suppression and actual artifact delivery. |

## Why a guarded transfer needs two proofs

Consider a procedure with `@(contract={.take(data) if ok})`. The body
must release the input exactly once on a successful return and retain it
on failure in the supported release-only model. The caller then has two
different continuations.

```thor
x := make([]int, 2)
if !sink(x, true) { delete(x) }
```

Changing the procedure to skip a promised release points to the contract.
Inverting the branch makes the caller release an already transferred
owner and points to the argument of `delete`. Removing the caller's
release leaves the retained input outstanding and points to the call.
Aliases keep the original slot. A separate allocation in an ordinary
procedure does not become a contract obligation just because it is live.

The local reader handles a single independent file, direct calls as
statements or immediate branch conditions, flat `[]int` allocations with
small literal lengths, aliases, constant views, literal indexes, explicit
returns and simple cleanup. It bounds the materialized owner witness by
the source length. The body check enumerates branches and can conservatively
reject infeasible paths. A nested use outside the supported caller block
or a stored contracted procedure makes the automatic scan unsupported.
The call checker accepts an explicit ambient frame for worker and loan
proofs. The local caller starts with an empty frame. The project result
does not imply that this local assumption holds for other callers.

## Reproducing the checks

Run the following from the repo root with the pinned Lean toolchain and
local compiler prerequisites.

```sh
python3 tools/test_compiler.py --match '^tests\.test_translation_(semantic|syntax|unified)\.'
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/translation_gate.py check
```

The paired matrices compare 18 cleanup combinations and 16 guarded
transfer combinations. They vary aliasing, branch cleanup, immediate
versus deferred release, the contract mode, the success bit, the
caller's branch sense and the supplied Boolean. Each negative case
checks the compiler's first diagnostic and the model's source range.

These proofs extend the shared model. Native comparisons exercise
particular inputs. All eleven production requirements stay visible
until the corresponding implementation paths and their composition are
proved. No release obligation changes status based on test counts.
