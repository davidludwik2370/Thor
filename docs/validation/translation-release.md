# Eight steps to verified Thor translation

**Goal.** For every valid Thor program, transpiling that program into Odin preserves its specified behavior. A valid program must receive a translation under the stated resource and termination conditions. Ordinary builds must receive this guarantee without a verification switch.

The [Core 1–8 roadmap](translation-core.md) now drives implementation. This plan records the full release criteria for Core 8. The [earlier roadmap](translation-completion.md) records the reusable proofs, including the indexing pilot. Maintain the [checkpoint log](translation-progress.md) and [obligation inventory](translation-coverage.md) as evidence accumulates. A finite replay checks examples. A theorem with an input restriction covers that domain. Neither establishes coverage outside its domain.

## 1. Shared frontend verification

Derive source spans, tokens, grammar, node identities and child roles from source bytes. Account for active configuration, source selection, imports, lexical frames, declaration order, shadowing, symbol identity, types, overload choices, generic bindings and captures. Relate the actual Odin parser, Rust reader, caches and resolver to that derivation.

**Exit criterion.** For every valid input, all production frontend paths yield the specified typed program with the same use-to-declaration links, places and selected specializations. Every lookup used downstream must be covered. A premise supplying the correct parse tree, inferred types or resolution answers leaves that part open.

### Closing step 1

Step 1.6 is the integration of the earlier frontend results. The first
six parts below have scoped proofs. The remaining parts are necessary
for the universal exit criterion. See the [combined proof and its
assumptions](translation-model.md#what-the-combined-frontend-proof-establishes).

| Part | Evidence or required result |
| --- | --- |
| 1.6a | Derive the reachable graph without evidence, and characterize successful traversal. See `ThorFrontClosure.terminates`. |
| 1.6b | Combine selected files, packets, frames and the namespace. See `ThorFrontProject.activeFile`, `siteOfRow` and `answered`. |
| 1.6c | Join typed bodies and lifted defaults to lexical uses across reloads. See `ThorFrontUnified.bindings`. |
| 1.6d | Preserve modeled results over histories from an empty cache. See `ThorFrontHistory.complete` and `names`. |
| 1.6e | Characterize all accepted observations as the unique report that Lean computes independently. See `ThorFrontCanonical.equivalence`. |
| 1.6f | Trace each modeled typed reference to a registered declaration and name slot. See `ThorFrontOrigin.typedOrigin`. |
| 1.6g | In progress. [Source derivations](translation-model.md#from-a-file-partition-to-a-packet) cover aggregates, procedure signatures, default arguments, file bindings, contextual forms and source positions. `fileCommon` reduces the shared dialect check to per-declaration syntax. `ThorFrontGrammar.fileFromPieces` derives declaration count and nesting budgets from a partition with finite grammar witnesses. `selectionExact` still uses the local declaration reader. Derive the remaining inner depth, syntax, partition and metadata witnesses for every valid file. |
| 1.6h | Prove typed coverage. Derive declarations, places, actual substitutions and selected calls for every valid form, including SDK and generated sources. Establish analysis success and closure conditions from validity and the stated resource assumptions. Handle packages without executable roots. |
| 1.6i | Relate native execution to these results. Provide a checked refinement or a verified implementation for each production parser and resolver entry, including incremental imports, event extraction, invalidation and stable input snapshots. Ensure every downstream consumer uses the covered identities. |
| 1.6j | Discharge the exit theorem for all valid inputs. Check that its assumptions do not supply a correct parse, name table, type answers, native report, successful check or coverage of all consumers. |

A successful observation establishes agreement on that projection.
A universal proof must also show that every valid input produces such
an observation. A checker that rejects unsupported programs cannot
supply the missing existence argument.


## 2. Shared expression verification

Prove source order, exactly-once evaluation, temporary lifetime, place selection, aliasing and simultaneous stores. Account for traps and divergence. Require preservation in arbitrary expression contexts using the typed inputs of step 1.

## 3. Shared Odin verification

Give the generated Odin subset an independent syntax and semantics. Prove that emitted bytes parse to the intended program, including generated names, runtime helpers, types, locations and evaluation conventions. Require a derivation for every output form.

## 4. Control-flow verification

Compose the expression results across branches, switches, loops, early exits, deferred cleanup and implicit returns. Include nesting, partial effects and every finite observation of a nonterminating computation.

## 5. Procedure verification

Cover calls, argument evaluation, defaults, specialization, overloads, callbacks and recursion. Prove call and return identities across modules, generated procedures and repeated instantiations.

## 6. Storage and ownership verification

Relate allocated and borrowed storage, representation, permissions, relocation, transfer, lifetimes and cleanup. Prove preservation of observable behavior and stated ownership contracts through calls and exits.

## 7. Feature-specific completion

Discharge each remaining language-specific obligation including indexing, compile-time execution, generated libraries, supported worker operations and interactions. Require an exhaustive correspondence from the syntax and production inventories to proofs. Review every assumption and every still-open row.

## 8. Whole-transpiler composition and release

Connect the previous proofs to the shipped compiler, including dispatch, cache invalidation, delivery, build modes and configuration. Require both coverage and preservation. Eliminate any premise that a per-program verifier succeeds. Audit proof dependencies and establish release checks that reject regressions or unclassified changes.

**Finish line.** The release theorem quantifies over all valid programs and supported configurations. No language feature or translation path within scope remains unaccounted for. The stated external assumptions include Lean's kernel, correct execution of the Rust and Odin toolchains, the platform and the specified behavior of external libraries. These assumptions do not grant correctness to Thor's own parser, resolver, generated helpers or transpiler. Maintain this theorem as the language evolves.
