# 8.13 · From parsed Thor to delivered Odin

[Core roadmap](translation-core.md#813--whole-language-composition) ·
[Progress](translation-progress.md) · [Current model](translation-resolved.md)

For every valid Thor program, transpilation into Odin preserves specified
behavior. Keep the stated host resource and compile-time termination
conditions. Treat the Rust and Odin toolchains as external dependencies.
Correctness of Thor's Rust code, including its fast paths, is part of the goal.

## B0 · Completion accounting

Work in B1–B12 order. A milestone may have several independently checked
parts. Record the actual proof domain, observations, new dependencies,
negative cases and remaining assumptions in the progress log at each boundary.
Split a step if necessary and keep its original exit criterion.

For B, start at parsed source. The exact parser and the implementation of
each transformation in the shipped compiler are C work. B must construct
the data that the earlier theorems take as inputs. A new field containing
that same data, a witness supplied by a caller, an equality assumed between
two interpreters or a predicate that assumes the desired output is correct
leaves the obligation open. A proof restricted to a fragment is evidence
for that fragment only. Retain unsupported and invalid outcomes separately.

Run `python3 tools/translation_steps.py B1` for one step, or omit the
argument to inspect all of them. Add `--json` for the exact mappings from
premises to structures, production functions and open rule obligations.
The ledger reuses the reviewed correspondence inventory. Each B requirement
has one primary owner. Related requirements may be shared by several steps.
An open rule can need several steps and stages. Preserve the other routes.
The ledger never infers completion from a count, a test or a theorem name.

Before closing a step, inspect the Lean statements and their transitive
dependencies, including all higher order and structure fields. Exercise
both correct programs and mutations that preserve the easy checks. Verify
the cumulative proof and previous release floor. Document a remaining
external dependency with its scope and justification. Keep unresolved
implementation work assigned to a specific later step. The final B12 proof
must have no unresolved model premises within the supported domain.

## Reading the B12 result

[`ThorParsedTotal.composition`](../../proofs/ThorParsedTotal.lean) takes
a single task. It has three cases. The following table describes exactly
what each case establishes.

| Input | What success guarantees | Other outcomes |
| --- | --- | --- |
| A project image, settings, cache history and a parameterless entry name | One prepared session accounts for base graph selection, mandatory checks, host jobs and the emitted catalog. Its ordered keys, signatures and selected call agree. Every initial world has a target observation, and the full history at all call and loop depths agrees, including exits, suspension and divergence. | A mandatory rejection carries the source diagnostic. A failed session, failed assembly or unsuccessful readback has a distinct unsupported result. |
| A normalized scalar file request | The flags determine the effective executable or object mode. Selection gives a source in the closed scalar grammar and a refining output for every modeled word width of at least 32 bits. | A miss falls outside that grammar and request domain. The driver delegates to whatever fallback was supplied. The theorem makes no claim about that fallback's result. |
| A closed helper expression and its occurrence | The operand reader uniquely recovers an exact integer or rational operation, text fields, range rows or mapped rows. Both machines agree on the result and trace. Successful materialization preserves allocation validity. For a recovered map, every legal completed schedule collects the results in input order. | An unsupported expression or a failed operand round trip has no publication. Resource failures during execution remain observable. |

The project theorem uses [independent load paths](../../proofs/ThorParsedBehavior.lean).
The source meaning starts with the input image. The target meaning starts
with only the delivered files and configuration. It rediscovers and parses
them, constructs an entry and instructions, and runs a separate target
machine. Admission compares first-order static data before execution.
Agreement of the interpreters follows from the instruction and history
proofs. The source validity judgment does not call the target interpreter.
The package theorem quantifies over the same external runtime and arithmetic
interpretation on both sides.

### What can enter the project path

The checked fragment includes the common grammar handled by the body and
call readers. Examples include scalar locals, fixed arrays with literal
indices, branches, loops, deferred updates, simultaneous assignments,
named results, direct and indirect calls, default arguments, selected
generic instances and recursion. Combinations must still pass discovery,
mandatory review, typed lowering, ordered publication and fresh readback.
The `:>` marker can disappear after review. Erasing it cannot change a
literal or change the selected declaration. The model rejects a write to
an immutable array but permits a write to a mutable copy.

Runtime-relative indices, residual Thor operators, unlowered pure functions,
nonliteral host results at a use site, unknown callback origins and library
calls without a modeled body can stop this path. A helper operand packet
is a separate model endpoint. The proof does not turn an arbitrary package
that uses the helper into a verified translation. The scalar theorem uses
its own closed grammar and its own call interface. None of these cases
establishes that a given native compiler invocation will select a covered
route.

### Scope of the audit

The B stages below provide both intermediate results and supporting lemmas.
Only actual dependencies count toward the composition proof. For example,
the model has independent tests of stage results and resolved names that
are useful diagnostics without becoming premises of the final theorem.
The root, its named dependencies and the constructors that cross the
boundary are checked by the [assumption audit](../../tools/translation_assumptions.py).
The [release checks](../../tests/test_translation_composite.py) remove each
required proof dependency in turn. The [end-to-end cases](../../tests/translation_parsed_total.lean)
exercise all three routes. The [native comparisons](../../tests/test_translation_parsed.py)
run the actual files emitted by the model under Odin. They sample behavior
and do not extend the theorem to additional language rules.

The remaining C obligations include matching the common parser and binding
rules to production, realizing the emitted image and helper operands in
the shipped compiler, preserving them through the native cache and
filesystem, and proving availability. D must audit those links and the
model against the specification. The 189 open release obligations remain
on the ledger until their own criteria are met.

## B13 · Post-composition audit

Read the [review by requirement and rule](translation-post.md) before
interpreting B12 as a language-wide result. The three cases of the
theorem answer three different questions. In particular, being able
to publish a helper packet for an expression says nothing about whether
the package containing that expression can be delivered. The
[regressions](../../tests/translation_post.lean) check this distinction
for formatting, a comprehension and a parallel map. They also distinguish
a rejected write from a valid runtime index outside the model.

The audit compares all 30 B0 requirements and 189 open obligations to
the conclusions of the three decisions. The requirement table records
the strongest result used for that part of the review and the extra
model work needed. One related result per rule obligation is highlighted
where available. Keep the other prerequisites, including the ones owned by
C and D. The C and D columns record necessary follow-up work. They do
not imply that B has proved everything else.

For a delivered request the same session now witnesses the following facts.

- The base graph before lifting contains exactly the reached keys.
  Recorded direct calls have a unique best choice and a reached child.
  Body recovery, result substitution and constant defaults use that graph.
- Active checks approve each listed destination and flat writable alias.
  Recognized pure bodies have legal projected paths. Marked procedures
  have the required guarded releases on their projected exits. Resolved
  references and observed callback origins pass their checks.
- File plans fix the demand order. The accepted host receipts have the
  same ordered sites, permit continuation and supply the ready snapshot.
  Selected literals have matching file, site and specialization.

These facts describe the model's recorded uses, paths and receipts.
They leave open extraction completeness, general dynamic ownership and
equivalence with the shipped compiler. The [remaining combinations](translation-post.md#missing-combinations)
need explicit proofs connecting the models. For example, a view's
generation must be traced through actual call and cleanup instructions in
the same project history. Importing a lemma about a separate heap cannot
establish that connection.

Run `python3 tools/check_semantics.py --rule index-sequence` to inspect
one rule or use `--json` for the whole review under `post_composition`.
Run `python3 tools/check_vet_proof.py --premises /tmp/thor-premises.json`
to reproduce the kernel evidence. The `assumptions.post` section records
the named theorem references of each decision, the intersection with the
citations of each previously scoped claim, and the public parsed and
occurrence lemmas outside the three paths. Private names use Lean's
kernel identities. This narrower check follows theorem references in
proof terms and complements the existing type and definition audit.
A reused lemma can be more general than its application. An absent
reference may mean the decision proves the same fact by another route.
Neither result alone establishes or removes coverage.

## C · Production correspondence and availability

| Step | Required result |
| --- | --- |
| C1 | Connect the production tokenizer, parser, normalized packets, source roles, project discovery, configuration and resolver to the same parsed input used in B. |
| C2 | Prove Rust dispatch and lowering implement the chosen translation for ordinary, optimized and fallback paths. Include skipped and unchanged source. |
| C3 | Connect generated Odin, helper bodies and runtime packages to the target meanings. Prove required output checks succeed for the actual emitter. |
| C4 | Prove cache and incremental results agree with fresh builds for every admitted history, including dependency and setting changes, misses, collisions, eviction and interrupted publication. |
| C5 | Connect files, overlays, package selection, SDK identity, build configuration and effective options to the model under explicit filesystem assumptions. |
| C6 | Prove translation availability for every valid request under the stated conditions. Prove required rejections, diagnostic origins and absence of successful fallback for invalid programs separately. |
| C7 | Prove that the actual ordered files and flags passed to Odin satisfy B12, including generated files and cached paths. No opt-in comparison as an assumption. |

### Phase 1 · Proof outline and handoff

The [development outline](../../verification/part_c/README.md) splits C
into 44 steps. Its [work list](../../verification/part_c/work.json)
records each starting module, production requirements, proof direction
and scope. The [review](../../verification/part_c/review.json) pins
the declaration signatures, required branches, case assignments, B13
routes and inputs. None of the draft declarations is a release theorem.

| Step | Work in order | Required connection |
| --- | --- | --- |
| C1.5a–j, C1.6 | Header, scanner, literals, expressions, recovery, packets, registration, names, reachable graph, mandatory checks, composition | Same physical bytes and positions, including excluded files and failures |
| C2.1–8 | Dispatch, evaluation, destinations, control flow, calls, storage, host jobs, composition | One activation and heap history across all paths |
| C3.1–6 | Emission, helpers, libraries, storage, workers, composition | Recovered Odin executions and actual host trace |
| C4.1–5 | Identity, invalidation, replay, publication, adaptive histories | Every lookup follows its actual previous answer |
| C5.1–4 | Read model, discovery, effective configuration, snapshot | Real driver observations under declared environmental assumptions |
| C6.1–5 | Domain, availability, termination, mandatory rejection, diagnostic provenance | Correct exit for each required input without a model bound |
| C7.1–5 | Files, invocation, retries, native composition, B13 audit | Effective launch and every scope still required by D |

The logical dependency order differs from the chapter order. The input
pass from C5 precedes C1, then C2, C3 and C7. C6 proves progress and
rejection throughout. C4 transfers the result to ordinary builds. D4
uses the same domain and meanings on the output of that execution.

A successful proof batch can discharge independent lemmas and close
conditional arguments. Full production credit requires the four
independently reviewed definitions, every corresponding native case,
and the D audit. Never interpret `require-proofs` as D5 approval.

### Composition requirements throughout C

Keep the [B13 register](translation-post.md#missing-combinations) live.
Each C step extends the model whenever the implementation needs more
expressiveness. An unsupported valid input stays open. Never narrow the
language or substitute a successful observation for a universal theorem.

| Combination | First work | Required before handoff |
| --- | --- | --- |
| Source and target | C1 establishes source discovery, configuration, parsing, roles and binding identity. | C2–C3 derive the actual emitted constructs and independently read Odin. C7 binds that reading to delivered files. |
| Project and permissions | C1 preserves the exact active declarations, aliases and call targets. | C2 derives the dynamic exits, guarded transfers and callback effects. C6 covers mandatory rejection. |
| Scalar and project | C1 establishes which source and settings are selected. | C2 covers native selection, delegation and ordinary lowering. C7 verifies the actual effective launch. |
| Project and storage | C2 derives the same execution locations at every call. | C3 preserves the same live store through relocation, return, cleanup and failure. |
| Project and helper | C2 derives each call and its operand sites. | C3 executes the recovered helper in that project's world, including returned owners and failure. |
| Project and host | C2 instantiates every demanded use and materialization. | C3 covers nonliteral graphs. C4 preserves them under reuse. |
| Worker and shared state | C3 derives creation, progress, pins, joins and last release. | C6 covers failures and availability under the stated worker assumptions. |

At every step compare the delivered decision, the actual proof terms and
the original scopes. Repeat the full B13 audit after C1, C3, C5 and C7.
Record concrete counterexamples, supported inputs, excluded cases and
production assumptions in the progress file. D1–D3 must independently
review and close each remaining gap. D4 must quantify over valid source
requests without assuming a model hit, a correct Thor frontend or a
successful comparison. D5 requires that statement in release checks.

### C1 · Frontend work and exit criteria

1. Derive the effective input from the request, target, definitions,
   overlays and roots. Check discovered files, ordinals and exclusions.
2. Connect tokenizer, parser, normalized packet and exact positions to
   the same per-file occurrence trees, including disabled subtrees.
3. Connect resolver sites, declaration and name slots, calls, generic
   substitutions and the reached graph to the delivered session.
4. Exercise the production implementation with cold and warm runs and
   deliberately altered reports. Verify exact inputs in Lean.
5. Prove the implementation produces that result for the entire required
   frontend domain, including required errors. Account for unresolved
   inputs separately. Check the B13 register before advancing.

Steps 1–4 can provide evidence for fragments. Only step 5 can close the
implementation gap. Physical filesystem semantics belong to C5 and the
totality of the whole translation belongs to C6.

### C1 · What the proof checks

[The entry theorem](../../proofs/ThorC1Driver.lean) starts with a request,
source roots, directory and file replies, settings and history. Its
conclusion distinguishes missing inputs, unsupported translation, a
required diagnostic and delivered output. The source and binding check
also runs independently of typed graph construction.

| Part | Evidence available | Boundary still to discharge |
| --- | --- | --- |
| C1.1 | [Selection](../../proofs/ThorC1Input.lean) accounts for each selected listing member, overlays, test mode, target and ordered Boolean definitions. | Cover native argument handling and selection beyond this option set. The directory replies and roots are inputs. |
| C1.2 | [File correspondence](../../proofs/ThorC1Files.lean) connects spelling, offsets, grammatical roles, normalized nodes, scope, guards and declaration slots. | Relate the Odin tokenizer and parser and the Rust packet reader to those operations on arbitrary source, including errors. |
| C1.3 | [Binding correspondence](../../proofs/ThorC1Bindings.lean) covers recorded lookups, misses, repeated queries and reachable specializations in the modeled project. | Prove the actual resolver and typed graph builder produce these facts, including the valid forms still outside the reader. |
| C1.4 | [Native comparisons](../../tests/test_translation_c1.py) check cold and warm reports, altered reports, diagnostic sites and one delivered project with exact output bytes. | These observations cover the executed inputs. The capture and conversion of native data into Lean literals remain external. |
| C1.5 | [Native decisions](../../proofs/ThorC15Driver.lean) cover selected production routines and connect lexical lookup to the C1 request. | **Open.** Derive the native result on every required input without assuming the result, a model hit or a successful comparison. |

### C1.5 · Implementation boundary

The input to each small reader is the checked-out source. The kernel checks
the decoded program against the reviewed instructions. Some statements
have a single recognized spelling. Changing a branch can either change the
decoded result or make the body unsupported. Neither outcome establishes
agreement with the old proof. This approach depends on the interpretation
of the recognized Odin and Rust fragments. It does not derive arbitrary
host-language execution, name binding or the absence of other writes
elsewhere in a file.

* [Cursor](../../proofs/ThorC15Cursor.lean) starts with bytes and a
  sequence of reads and advances. Under the modeled SDK UTF-8 contract,
  reading suffixes on demand agrees with decoding once and looking up
  runes. Every width is positive and the widths sum to the byte length.
  Committed decoding errors appear at strictly increasing byte offsets.
  For an invalid token after initial BOM handling, the decoding and
  fallback rules together report exactly one character error at its start.
  The decoder contract is tested against the local SDK. Its implementation
  and the driver's choice of operations remain outside this proof.
* [Scanner](../../proofs/ThorC15Scan.lean) and
  [precedence](../../proofs/ThorC15Parse.lean) recover the switches and
  continuation tests. [Escape handling](../../proofs/ThorC15Digits.lean)
  interprets the numeric loop, checks arithmetic, locates a bad or missing
  digit and counts units inside an already delimited body. The host must
  still supply the correct token boundaries, mode and parser state.
* [Scope indexing](../../proofs/ThorC15Index.lean) follows the two vector
  updates and the successor iterator. [Lexical lookup](../../proofs/ThorC15Lookup.lean)
  follows the visibility call, including argument order, over the model's
  normalized nodes and registered bindings. The current theorem covers
  lexical search within that representation. The other effects of
  indexing, pre-bound aliases, package and import fallback, the query
  cache and the computation of active symbols still require native proofs.
* [The combined result](../../proofs/ThorC15Driver.lean) keeps the
  scanner and operator laws separate from the conditional project result.
  A successful modeled frontend supplies the valid packet and the node
  bounds required for every lexical lookup. The proof preserves earlier
  rejection and unsupported outcomes. These outcomes cannot establish
  successful translation for all valid inputs.

### C1.5 · Change the scanner interface before extending the proof

The previous acceptance check required a native stream for every required
input. [The scanner boundary](../../proofs/ThorC1ScanBoundary.lean) shows
why extending the byte-only interface cannot achieve that goal.

* With semicolon insertion enabled, the same `++` followed by LF has
  different token streams in the two modes. At offset zero Thor produces
  `++`. Odin also produces a semicolon at offset two. The theorem
  `requiresMode` rules out **every** function of bytes alone for that
  observation. This is a statement about the scanner, independent of
  whether a whole program using that spelling is valid in both dialects.
* A minimal Thor package with a leading UTF-8 BOM or a `#!` line builds
  and runs. Both [discovery](../../proofs/ThorFrontDiscovery.lean) and
  [file parsing](../../proofs/ThorFrontParse.lean) reject these inputs in
  the older model. Both cases now reach discovery, parsing and binding
  in the same model. The prefix proof allows repeated line comments and
  retains absolute byte positions. `Physical.agreement` proves that the
  two existing model entry points are projections of the same input,
  including failure and exclusion. `Surface.increment` relates both
  dialects to the decoded native branch at arbitrary offsets and incoming
  semicolon states.
* **The old header summary cannot determine selection.** Put
  `// second` between `#+build darwin` and a second tag. Changing only
  `#+lazy` to `#+test` leaves the original reader's entire result
  unchanged, even at equal file length. Outside test mode the native
  frontend selects only the first file. `Prologue.requiresEvents` proves
  that no function of the old result can reproduce both decisions of
  the event reader. The [native comparisons](../../tests/test_translation_c1_scanner.py)
  confirm the distinction. The counterexample applies to recovering
  decisions from this summary alone. The original bytes still suffice.

**Revised acceptance checks, in order**

1. **Replace the header summary at its source.** Use one immutable byte
   input and separate cursors for selection and committed parsing, as in
   [the native frontend](../../frontend/main.odin). Selection looks for
   tags up to the package token. It can exclude a file without reporting
   lexical errors from its body. The committed parser owns diagnostics,
   file documentation and token positions. A shared input does not imply
   identical scanner state or that the native code scans just once.
   * Extend `Prologue.read` into a derivation of ordered tag, trivia and
     package occurrences with exact original slices. Prove target and test
     decisions, filename filtering and document attachment. The current
     pilot proves order of retained tag texts and bounds of their spans
     on successful reads. It still uses the modeled tag evaluator.
   * Replace the consecutive-line assumption in `ThorPackage.readTags`,
     `ThorFrontGrammar.Headers`, `ThorFrontDiscovery.tags` and
     `ThorFrontParse.fileStart` together. Feed discovery, packets, source
     details and binding from the derived occurrences. Prove agreement
     with the earlier reader where it was faithful. Keep a frozen legacy
     reader for the information-loss theorem when changing `readFileTags`.
   * Require the two interleaved headers above to differ through project
     selection and binding, and to agree with native behavior in test
     mode. Keep the BOM, hash-bang, quoted text, nested comment, invalid
     input and dialect regressions. Preserve all earlier request proofs.
2. Derive the full scanner transition loop, including literals and
   interpolation, using the same representation. Connect each advance
   and peek to the decoded bytes. Preserve the first error and the order
   of subsequent diagnostics. Derive the scan that the production code
   actually performs. Passing a supplied stream or replaying an observation
   cannot close this check.
3. Follow the recursive native parser through speculation, recovery,
   normalization, packet serialization and Rust decoding. Derive the
   exact nodes, roles, spans and diagnostics in file order.
4. Derive native selection and registration, including inactive files,
   conditional symbols, projections and promotions. Supply the packet
   and candidate invariants to lexical lookup and follow each remaining
   resolution route, including repeated queries and misses.
5. Derive overload choices, substitutions, reachable functions, mandatory
   errors and diagnostic order from the same session. Distinguish graph
   failures from later lowering stops. Recheck all C1 entries in B13
   before closing. C2 covers lowering and C5 covers physical reads.

## D · Final theorem and independent audit

| Step | Required result |
| --- | --- |
| D1 | Audit every outstanding rule obligation against the proof domain and required companion checks. Resolve gaps without dropping old coverage. |
| D2 | Independently compare the definitions of validity and observations with the language specification and native examples, including abrupt exits, divergence and unspecified behavior. |
| D3 | Audit proof dependencies, statement signatures, generated tables, release inputs and retained axioms. Justify the toolchain, platform and native trust boundary explicitly. |
| D4 | Derive the universal behavior, availability and rejection theorems for the delivered compiler. No assumed correct Thor frontend or successful certificate. |
| D5 | Require that exact theorem and its correspondence evidence for release. Reject missing evidence, weaker hypotheses, stale generated code and scope reductions. |

<!-- 8.13B requirements -->

## B · Composition work in order

Generated with `python3 tools/check_semantics.py --write` from the
[ownership ledger](../../tools/translation_steps.py) and [production sites](translation-correspondence.md).
Of 189 open obligations, 173 have at least one B input and 16 depend entirely
on work outside B. The counts below overlap. Each step must also
instantiate its previously proved interfaces in the common translation.

### B1 · Parsed occurrences and feature roles

Replace the supplied use list with the ordered declarations and feature occurrences of the parsed files. Preserve file identity, nesting, roles, origins, disabled alternatives and selection errors.

Owns `dispatch.all`. This touches 1 open obligations.

Reuse [`ThorGrammarClosure.packet`](../../proofs/ThorGrammarClosure.lean), [`ThorGrammarSource.reader`](../../proofs/ThorGrammarSource.lean), [`ThorCompositeSelection.covered`](../../proofs/ThorCompositeSelection.lean).

**Counterexamples.** Drop or duplicate a declaration, swap equal-span roles, change a disabled guard, confuse unpacking with power or silently accept an opaque node.

### B2 · Procedure and expression construction

Build procedures and expression trees from those occurrences. Recover the source syntax and operand order from the result. Preserve short-circuiting, effects and error sites.

Owns `dispatch.expressions`. This touches 20 open obligations.

Reuse [`ThorExpressionLink.link`](../../proofs/ThorExpressionLink.lean), [`ThorRegionProof.finalized`](../../proofs/ThorRegionProof.lean), [`ThorInvokeProgram.recursion`](../../proofs/ThorInvokeProgram.lean).

**Counterexamples.** Swap operands, erase an effect, evaluate a skipped operand, move an initializer into its own scope or substitute a different body.

### B3 · Resolution, type inference and overloads

Derive lexical, promoted and imported identities, candidate ordering, conversions, substitutions and result types. Show the graph agrees with the source environment.

Owns `binding.names`, `binding.calls`, `types.values`. This touches 38 open obligations.

Reuse [`ThorFrontUnified.bindings`](../../proofs/ThorFrontUnified.lean), [`ThorElabCall.selected`](../../proofs/ThorElabCall.lean), [`ThorProjectProgram.admission`](../../proofs/ThorProjectProgram.lean).

**Counterexamples.** Change visibility, bind through shadowing, reuse a stale type, change a tied overload or specialize a default in the caller scope.

### B4 · Mandatory checks and permission graphs

Generate permission facts, contract obligations and complete exit paths from each body and its callers. Prove the mandatory decisions, including required rejection.

Owns `static.local`, `static.effects`, `static.contracts`. This touches 39 open obligations.

Reuse [`ThorPermitProgram.composition`](../../proofs/ThorPermitProgram.lean), [`ThorCompositeProject.installed`](../../proofs/ThorCompositeProject.lean), [`ThorPermitOwners.preservation`](../../proofs/ThorPermitOwners.lean).

**Counterexamples.** Delete an exit, trust a missing callback target, invert a success guard, drop cleanup or mutate an immutable binding through an alias.

### B5 · Compile-time requests and materialization

Derive job order, settings, resource inputs, residual choices and complete keys from the selected bodies. Connect results and fresh backing ranges to every occurrence.

Owns `host.demand`, `host.execution`, `host.material`. This touches 9 open obligations.

Reuse [`ThorCompositeStage.replay`](../../proofs/ThorCompositeStage.lean), [`ThorCompositeEvidence.whole`](../../proofs/ThorCompositeEvidence.lean), [`ThorStageProgram.histories`](../../proofs/ThorStageProgram.lean).

**Counterexamples.** Omit a required branch, conflate equal sites, reuse a result across specializations, turn a failure into a residual or share fresh backing.

### B6 · Layouts, allocations and alias classes

Construct frame layouts and initial owner identities from types and values. Maintain the heap relation across allocation, relocation, writes, promotion, failure and destruction.

Owns `types.layout`, `types.storage`, `runtime.ownership`. This touches 76 open obligations.

Reuse [`ThorCompositeStorage.stores`](../../proofs/ThorCompositeStorage.lean), [`ThorPermitOwners.preservation`](../../proofs/ThorPermitOwners.lean), [`ThorPlaceComposition.canonical`](../../proofs/ThorPlaceComposition.lean).

**Counterexamples.** Change alignment, resurrect a retired generation, treat overlapping views as independent, move an allocation to a different owner or forget a relocation.

### B7 · Bindings, assignments and control flow

Instantiate local, expression and destination proofs at every use. Compose nested branches, jumps, loops, return snapshots and unwind stacks with the same live store.

Owns `dispatch.local`, `dispatch.places`, `dispatch.flow`. This touches 44 open obligations.

Reuse [`ThorCompositeClients.declaration`](../../proofs/ThorCompositeClients.lean), [`ThorRegionProof.finalized`](../../proofs/ThorRegionProof.lean), [`ThorPlaceComposition.canonical`](../../proofs/ThorPlaceComposition.lean).

**Counterexamples.** Write before capturing all destinations, reorder overlapping stores, lose a labeled exit, change a named result snapshot or unwind a suspended operation.

### B8 · Calls, callbacks, specialization and recursion

Construct every reachable invocation, default and callback from the bound graph. Relate captures, frames, results, traps, recursive edges and all execution prefixes.

Owns `binding.callbacks`, `dispatch.calls`. This touches 42 open obligations.

Reuse [`ThorCompositeMachine.allLevels`](../../proofs/ThorCompositeMachine.lean), [`ThorInvokeHistory.histories`](../../proofs/ThorInvokeHistory.lean), [`ThorElabProgram.faithful`](../../proofs/ThorElabProgram.lean).

**Counterexamples.** Read a reassigned callback too late, suppress a nil trap, alter caller metadata, swap a specialization or treat a divergent callee as returning.

### B9 · Generated helpers and libraries

Instantiate helper operations, representations, storage adapters, library behavior and worker preconditions for every selected invocation within the stated runtime boundary.

Owns `runtime.format`, `runtime.numeric`, `runtime.collections`, `runtime.libraries`, `workers.schedule`, `workers.shared`. This touches 32 open obligations.

Reuse [`ThorHelperCode.emitted`](../../proofs/ThorHelperCode.lean), [`ThorHelperWorkers.execution`](../../proofs/ThorHelperWorkers.lean), [`ThorHelperProgram.composition`](../../proofs/ThorHelperProgram.lean).

**Counterexamples.** Change rounding, lose temporary cleanup, reorder a collection, publish a short allocation, duplicate a worker result or drop a failed-start fallback.

### B10 · Required target regions

Construct the ordered required regions from the translated bodies. Account for every output byte, source origin and generated site, including dormant and retained code.

Owns `printing.origins`. This touches 8 open obligations.

Reuse [`ThorCompositeDelivery.admission`](../../proofs/ThorCompositeDelivery.lean), [`ThorCompositeDelivery.strict`](../../proofs/ThorCompositeDelivery.lean), [`ThorCompositePublication.located`](../../proofs/ThorCompositePublication.lean).

**Counterexamples.** Remove a region, reuse a matching expression at another site, supply a stale origin, overlap marks or insert an unaccounted declaration.

### B11 · Independent target interpretation

Decode every emitted construct, binding and helper from target bytes and prove execution agrees with the corresponding lowered operations in every context.

Owns `printing.text`, `printing.names`. This touches 11 open obligations.

Reuse [`ThorPrintExecution.execution`](../../proofs/ThorPrintExecution.lean), [`ThorCompositeDelivery.execution`](../../proofs/ThorCompositeDelivery.lean), [`ThorPrintBoundary.projectRead`](../../proofs/ThorPrintBoundary.lean).

**Counterexamples.** Change grouping, shadow a temporary, reorder a defer, alter a type, ignore trailing text or dispatch a missing region through an abstract fallback.

### B12 · Cumulative composition and premise audit

Derive one behavior theorem from independently defined parsed source and target meanings, including scalar paths. Discharge every internal B interface premise and list the precise production and external obligations left for C and D.

Owns `intent.behavior`, `dispatch.scalar`. This touches 0 open obligations.

Reuse [`ThorBoundary.compose`](../../proofs/ThorBoundary.lean), [`ThorCompositeBehavior.correct`](../../proofs/ThorCompositeBehavior.lean), [`ThorCompositeEvidence.whole`](../../proofs/ThorCompositeEvidence.lean), [`ThorScalarDriver.production`](../../proofs/ThorScalarDriver.lean).

**Counterexamples.** Require an already successful comparison, drop an unsupported form, equate programs with unequal prefixes, permit a wrong ABI or hide an unchecked handler in a function argument.
