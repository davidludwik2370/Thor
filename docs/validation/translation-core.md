# Typed translation verification roadmap

Adopted December 17, 2026. Use **Core 1–8** for current milestones. The
[original release plan](translation-release.md) still defines the universal
goal. Core 8 reuses its frontend work, including the
[grammar audit](grammar-audit/README.md).
See the [checkpoint log](translation-progress.md) for the current stage.

## Two milestones

**Core 7.** Given well-formed, resolved and typed Thor in the supported
domain, every covered translation must produce well-formed typed Odin that
preserves its specified behavior. Publish exactly which restrictions, native
implementation links and external contracts remain. A compiler release
must distinguish a model theorem, a checked translation and an unverified
path. Review whether the additional assurance of Core 8 is worth its cost.

**Core 8.** For every valid Thor program, transpiling it into Odin preserves
its specified behavior. Cover actual source, all supported configurations
and histories, and the output passed to Odin. Every valid input receives a
translation under the stated resource and termination conditions. No opt-in
switch, successful certificate or correct Thor frontend as a premise.

## Stages and exit criteria

1. **Define the boundary.** Give the typed theorem a precise statement,
   separate translation availability from behavior preservation, state
   observations and exclusions, and identify every trust assumption and
   its retirement test. Map all existing rules, obligations, cases and
   implementation groups to this boundary. Check the inventory for drift.
   Require a worked connection to existing proofs and negative examples.
   See [the contract](translation-boundary.md) and [inventory](translation-boundary.json).
2. **Share a typed representation.** Define independent source and target
   syntax, well-formedness and execution in Lean. Carry declaration and
   specialization IDs, effects, places, layout, modes, permitted inputs and
   storage through the interfaces. Represent normal and abrupt exits,
   external events and infinite executions. Start with the existing indexing
   and expression pilots, then instantiate the Core 1 contract for both
   sides, including independently constructed ill-typed examples.
   See [typed expressions and their proof domain](translation-typed.md).
3. **Prove operations and composition.** Cover evaluation order, exactly-once
   capture, loads, simultaneous stores, aliasing, branches, loops, calls,
   allocation, transfer and unwinding. Require replacement in arbitrary
   supported contexts, including nested rewrites, early exits and divergence.
   Show that the fragments agree on state and visible effects at each join.
   See [operations, contexts and their proof domain](translation-flow.md).
4. **Cover extensions.** Map each applicable [language rule](../language-rules.md)
   and [case](translation-cases.json) to these operations. Include identity
   translations, static checks, generics, callbacks, compile-time evaluation,
   runtime helpers and workers. Prove rule selection, composition and
   coverage on the declared domain. List any domain restriction explicitly.
   See [extension selection, composition and scope](translation-extensions.md).
5. **Connect production.** Prefer small generated plans. Account for actual
   dispatch, preconditions, names, temporaries, unchanged spans, helper
   bodies, emitted bytes and cache hits. Reuse the [certificate checker](translation-certificates.md)
   where a direct proof is expensive. Report verified, unsupported and
   incorrect separately. Prove soundness for the checker before attributing
   its verdict to a theorem. Keep ordinary builds free of Lean and replay.
   See [the typed production checker and exact grammar](translation-production.md).
6. **Challenge the boundary.** Generate small programs across binding,
   control, call, storage and phase combinations. Compare independent
   observations. Deliberately change operands, scope, output, cleanup and
   cache history. Retain minimized witnesses as regressions. Record bounds
   for exhaustive checks separately from universal results.
   See [the challenge bounds, oracles and witnesses](translation-challenge.md).
7. **Gate releases.** Reject unclassified changes, lost proofs, incorrect
   translations and reduced supported coverage. Publish remaining assumptions
   and unsupported cases by rule. Run kernel, native and generated checks,
   corpus regressions and interleaved cold and warm benchmarks against the
   5% ordinary-build target. The 52 projects exercise integrations and do
   not define the language or a percentage proved.
   See [the release check](translation-gate.md) and [limits by rule](translation-status.md).
8. **Remove temporary assumptions.** Revisit the original release steps,
   including 1.6g–j, the complete Odin reader and printer, native refinement,
   libraries, and build histories. Discharge each temporary assumption with
   a proof over the same inputs, observations and domain. Combine the proofs
   without assuming per-program success. Retain only the stated external
   boundary and independent review of the language specification.

## 8.1 Local variables

Start with one family of rules that crosses the entire compiler. Advance each
claim independently. The [grammar audit](grammar-audit/README.md) records
the exact forms and remaining assumptions.

| Step | Exit criterion |
| --- | --- |
| 8.1a · Complete | Use the same grammar for explicit, inferred and immutable variable declarations. Prove that the Lean readers consume each derivation in the supported contexts. |
| [8.1b](grammar-audit/README.md#core-81b--from-source-to-a-local-variable) · Complete for the listed grammar | Derive the tree from source, with the correct identifiers, initializers, byte locations and declaration boundaries. Prove the reader has sufficient input and depth. |
| [8.1c](grammar-audit/README.md#core-81c--lexical-binding-and-local-types) · Complete for the local binding rule | Prove that scope, shadowing, explicit types and inference select the intended symbols and types. |
| [8.1d](grammar-audit/README.md#core-81d--immutable-locals-and-borrowed-views) · Complete for the local access rule | Prove that immutability is enforced on direct writes, aliases and projections. |
| [8.1e](grammar-audit/README.md#core-81e--emitted-odin-locals) · Complete for the local declaration rule | Prove that the emitted Odin preserves initialization, types and observable behavior. |
| [8.1f](grammar-audit/README.md#core-81f--native-local-declarations) · Complete for the local plan and checked native observations | Connect the proofs to the production parser and Rust transpiler. Generate the shared decisions and check bindings, allocator captures and delivered bytes. The surrounding handwritten implementation remains a refinement obligation. |
| [8.1g](grammar-audit/README.md#core-81g--local-declarations-across-builds) · Complete for the modeled local declaration histories | Compose the results across configurations and permitted build and cache histories. Prove that every selected declaration agrees with a fresh translation for its current inputs, including rejection and observed native output. |

## Core 8.2–8.13 · Cumulative verification

Adopted December 17, 2026. Each family must compose with the earlier
families as it lands. Track the exact fragment proved, the additional
assumptions it needs and the later stage that will remove each assumption.
Keep the existing source and target semantics independent. If a new feature
requires a stronger interface, recheck every previous client of that interface.

| Stage | Work and exit criterion |
| --- | --- |
| [8.2](translation-composition-local.md) · Complete for the shared interface and pilot | Shared composition contracts. Connect typed expressions to the 8.1 initializer interface. Derive arity, bindings, access, target agreement and execution, including stops and divergence. Demonstrate nested calls and indexing, grouped results, scoped cleanup, replacement and histories without changing the declaration proof. |
| [8.3](translation-expressions.md) · Complete for the resolved expression algebra and local adapter | Expressions, operators and conversions. Cover the remaining expression forms, widths, result shapes, implicit conversions, evaluation order and short-circuit effects through the same interface. |
| [8.4](translation-places.md) · Complete for resolved places and assignment schedules | Assignments, indexing, slices and destructuring. Compose computed places, machine representations, captured bounds, aliases, overlapping writes and partial failure with earlier expressions. |
| [8.5](translation-regions.md) · Complete for nested resolved control regions | Branches, switches, loops, returns and defer. Prove continuation, abrupt exit and divergence behavior for nested regions, including result snapshots and unwind order. |
| [8.6](translation-invocations.md) · Complete for resolved procedure programs | Procedures, callbacks, defaults and multiple returns. Replace assumed call behavior with body proofs, including recursion, dispatch, named arguments, forwarding and cross-call storage. |
| [8.7](translation-elaboration.md) · Complete for the typed declaration and specialization model | Types, aggregates, generics, overloads and specialization. Derive scope and type decisions, layout, reflected names and identities for every earlier operation. |
| [8.8](translation-permissions.md) · Complete for resolved ownership paths and interfaces | Ownership, immutability, pure functions and contracts. Discharge permission and lifetime assumptions, derive mandatory diagnostics and preserve all allowed uses through lowering. |
| [8.9](translation-staging.md) · Complete for resolved compile-time requests and typed snapshots | Compile-time evaluation and reconstruction. Cover demand, materialization, failures, resources, fresh ownership and cache equivalence for all earlier forms. |
| [8.10](translation-helpers.md) · Complete for resolved helper instructions and supported worker schedules | Formatting, comprehensions, big numbers and runtime helpers. Prove helper contracts and generated code, including effects, storage and supported worker behavior. |
| [8.11](translation-projects.md) · Complete for normalized snapshots and typed project interfaces | Packages, imports, conditional compilation and project resolution. Derive selection, dependencies, bindings and interfaces for every permitted project configuration. |
| [8.12](#812--production-correspondence) | Production correspondence for the implementation invoked by ordinary builds. |
| [8.13](#813--whole-language-composition) | Whole-language composition, availability and final independent audit. |

## 8.12 · Production correspondence

Revised after 8.11. Keep one cumulative proof through the actual build.
An optional checker can supply a useful lemma. The production proof must
also show that ordinary builds satisfy its premises on every relevant path.

| Stage | Work and exit criterion |
| --- | --- |
| [8.12a](translation-correspondence.md) · Inventory complete | Connect model inputs, open obligations and implementation sites to explicit discharge criteria. Track external contracts and evidence separately. Fail review on drift. |
| [8.12b](translation-scalar.md) · Complete for the closed scalar pilot | Architectural checkpoint. Prove one useful family from source bytes and configuration through an ordinary build to the Odin consumed, including availability and behavior. Start with a pure integer procedure using an immutable local, arithmetic and a return. Generalize over inputs, identifiers and permitted histories. Reassess where to generate verified components or prove native code directly before widening. |
| [8.12c](translation-syntax.md) · Shared syntax model and native comparisons complete, full native equivalence open | Extend the input proof to tokenization, parsing, source edits, spans, ordered children and decoding across the remaining grammar. Connect cold and reused packets. |
| [8.12d](translation-semantic.md) · Project derivations and local checks complete for the modeled forms, full native correspondence open | Establish actual binding, scope, inference, layout, overloads, specialization, ownership, effects and mandatory diagnostics from the parsed input. Justify each supplied fact and phase. |
| [8.12e](translation-render.md) · Generated dispatch and modeled execution complete, native handler equivalence open | Prove transformation choice and execution in Rust, including evaluation, cleanup, compile-time requests, generated and bundled helpers, and fallback paths. Carry prior results through nested transformations. |
| [8.12f](translation-serialization.md) · Modeled serialization and native comparisons complete, general emitter correspondence open | Prove serialization. Read emitted Odin independently and recover intended precedence, bindings, types, layout, retained text, private names and source maps. |
| [8.12g](translation-delivery.md) · Modeled delivery and native comparisons complete, general native correspondence open | Connect request and target selection, physical discovery, resource and SDK snapshots, driver, cache identity, invalidation and delivery. Include fresh, interrupted and reused histories through actual handoff. |
| [8.12h](translation-driver.md) · Modeled driver composition and closed pilot complete, general native correspondence open | Compose the implementation proofs. Account for every ordinary entry point, shortcut, error and fallback. Recheck the pilot without special flags or assumptions of frontend or emitter correctness. |

**Decision after 8.12b.** Keep the closed route as a reference while
proving the shared frontend and dispatcher. Generate repetitive code from
interpreted instructions and prove reusable algorithms directly. Replace
the special route once the common path meets the same contract. Track
the gap between reviewed native operations and their Lean interpretations
through 8.12h. See the [pilot boundary](translation-scalar.md#how-the-result-is-obtained).

## Checkpoint after 8.12h

The [general scalar directory proof](translation-shared.md#general-proof)
covers every admitted integer chain using the shared scanner and a
specialized projection. [The full frontend proof](../../proofs/ThorFamilyFull.lean)
now establishes the same result with the general syntax and semantic
reader. Both routes produce exactly the same modeled command, Odin
bytes and final disk for each admitted input and cache history.
The [general parser proof](translation-shared.md#general-parser-and-syntax-tree)
now supplies the syntax packet, declaration payloads and validated file
for every chain. [The binding proof](translation-shared.md#general-name-resolution-and-binding-selection)
derives the file and project lookups, arithmetic plan and renderer sites.
[Signature and graph construction](translation-shared.md#general-scalar-signatures-and-reachability)
now yields the exact typed bodies and keys, empty callback summaries
and scalar result layout for both shapes.
[Graph and project agreement](translation-shared.md#graph-and-project-agreement)
now gives the exact ordered links and unique combined observation for
every admitted chain. [Mandatory review](translation-shared.md#mandatory-review)
derives the exact requests and their successful results. This removes
the last frontend assumption for the two scalar file shapes. [Issue 5](translation-shared.md#native-directory-handoff)
now connects the unique modeled result to a mandatory comparison at
the native launch boundary. Equivalence of arbitrary Rust operations and
availability before the comparison remain open.
Keep the direct route. Track these obligations alongside 8.13a–c and
retain them for the independent audit in 8.13d.

## 8.13 · Whole-language composition

Follow the [B0–D5 work plan](translation-813.md) in order. Its smaller
steps retain the exit criteria below.

| Stage | Work and exit criterion |
| --- | --- |
| 8.13a | Prove exhaustive classification of valid Thor and inherited Odin syntax, all language rules, dialects and supported configurations against the specification. |
| 8.13b | Prove arbitrary supported combinations by composition. Establish every earlier interface premise, including storage, control, observations and nontermination. |
| 8.13c | Prove every valid request produces an admissible translation under the stated resource and compile-time termination conditions, for every admitted build history. Check required rejections separately. |
| 8.13d | Derive the universal Core 8 theorem for delivered Odin. Independently audit proof dependencies, implementation coverage and retained external assumptions. Publish the exact statement and limits. |

[8.13a coverage](translation-language.md) now assigns every reviewed
syntax form, contextual use and rule to its required proof work. The
file and packet theorems preserve the original occurrences.

[8.13b composition](translation-resolved.md) now proves the behavior
contract for resolved files and arbitrary nesting in the modeled
execution engine. A second theorem executes required Odin fragments
from marked file intervals under an explicit admission check. The full
criterion still requires deriving the uses, bodies, access facts and
required intervals from the same program and connecting those results
to the actual emitted files. Keep these obligations open when reviewing
availability in 8.13c.

For each stage check independent native observations, deliberate incorrect
translations and the accumulated release inventory. A stage can establish
a reusable interface while later stages still owe its concrete instances.
Closing 8.13 requires discharging those debts, including the 8.1 boundaries.
Neither the stage numbers nor the example count establishes completeness.

## Reuse and maintenance

Extend [the prior proofs](translation-model.md), [generated plans](translation-index.md)
and [coverage review](translation-review.md). Use the earlier stage numbers
only for references to that evidence. For each change update the affected
assumptions and obligations, run the relevant checks, and record the result
and the next open gate in the progress log. If a step changes, update its
exit criterion here and record why. No test count closes a proof obligation.
