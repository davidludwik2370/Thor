# Stage 11 — Prove the production Thor transpiler correct

**Goal adopted December 15, 2026.** This proposed roadmap expands [Stage 11](translation-completion.md#11-prove-coverage-and-connect-it-to-the-compiler-users-run)
into seven parts, 11A–11G. The first engineering deliverable is the
[indexing pilot](#first-milestone). The production theorem is still open.

> For every valid Thor program, transpiling that program into Odin preserves its specified behavior.

Prove this once per compiler revision. Users should be able to run ordinary
`thor transpile`, `thor build` and `thor run` without installing Lean, emitting
certificates or checking a proof on each build. Keep the independent checker
for development, regression tests and investigation of disagreements.

## What the theorem must say

Fix a compiler revision and build configuration. Let `I` contain the original
source bytes, package and resource snapshot, SDK and runtime, target, settings
and permitted compile-time inputs. Define `Valid(I)` by the language rules,
independently of whether the current compiler accepts the program. Derive
all of the following for **every** permitted execution of the shipping path.

1. **Availability.** With adequate resources, functioning tools and terminating
   required compile-time computations, every valid input produces an Odin
   project. A conservative rejection, unsupported fallback, compiler loop or
   internal error on such an input breaks this claim.
2. **Preservation.** Every output parses and type-checks under the specified
   Odin rules. For deterministic code its observable behavior equals Thor's.
   Where several executions are permitted, every Odin behavior must be
   permitted by Thor and required progress must survive. Include results,
   ordered effects, visible storage and aliases, exits, traps and divergence.
   Compare locations and private names through explicit correspondences.
3. **Delivery.** The emitted files are the ones written by `transpile` or
   handed to Odin by `build` and `run` for the corresponding options. Include
   generated packages, native siblings, paths and effective collection roots.
   Both cache hits and misses, and every permitted work order, must satisfy
   the same specification.
4. **Rejection.** Separately prove that required static errors cannot silently
   yield runnable output. Valid-program preservation alone would allow a
   compiler to accept invalid inputs.

Use a fixed interpretation of inherited Odin behavior and publish the
contracts for external implementations. A mode that disables a check must
preserve that mode's specified behavior. State the preconditions for operations
whose behavior the language leaves undefined. A runtime bounds trap in a
checked program is observable behavior, never grounds to discard the example.
Compiler rejection limits must be justified by the spec or removed from the
proof path. Do not redefine validity to mean “the analyzer succeeded.”

The intended boundary is Odin source. List the trusted Lean kernel, build
toolchains, relevant host operations, platform ABI and library contracts by
version. Native machine-code correctness and independent memory safety of
arbitrary application code are separate questions. Any trusted Thor-specific
parser, resolver, generator or emitter still limits the production claim.

## How much can be reused?

The table records the [inventory](translation-coverage.md) **before the pilot**.
The twenty-one additional obligations in the [pilot review](translation-index.md)
are scoped evidence. They leave the 189 general questions open.
Counts cannot predict how many engineering hours a proof will save. All 89 rules
assigned to Stages 2–10 have some scoped theorem evidence. None of those counts
establishes that the corresponding production implementation is correct for
all inputs. The five companion rules are tracked separately.

| Earlier stage | Rules | Scoped obligations with theorems | With output replay and composition | Open | Best reuse |
| --- | ---: | ---: | ---: | ---: | --- |
| 2. Files, scope and names | 12 | 52 | 8 | 24 | Binding identities, selection and import invariants |
| 3. Evaluation and destinations | 6 | 45 | 10 | 13 | Operand order, bounds arithmetic, place and alias relations |
| 4. Expressions and control | 20 | 85 | 17 | 40 | Expression compilation, exit and loop simulations |
| 5. Calls and specialization | 7 | 28 | 7 | 14 | Call selection, frames, default evaluation and recursion |
| 6. Storage | 8 | 41 | 13 | 16 | Allocation generations, ownership transfer and cleanup |
| 7. Static checks | 16 | 34 | 17 | 32 | Obligations at callers and callees, guard and erasure rules |
| 8. Compile time | 4 | 28 | 7 | 8 | Fresh computation, serialization and cache equivalence |
| 9. Helpers and libraries | 15 | 32 | 5 | 30 | Service contracts, iteration and worker scheduling |
| 10. Delivery | 1 | 7 | 6 | 2 | Package identity, shared providers and independent checking |
| **Translation work** | **89** | **352** | **90** | **179** | |
| Companion work | 5 | 1 | 0 | 10 | Migration, vet edits and verdicts, suppression and diagnostics |
| **All tracked work** | **94** | **353** | **90** | **189** | |

The 90 form a subset of the 353. Of the rest, 142 have output replay only,
32 have composition evidence only and 89 have neither link. “Output replay”
is a linked test on Odin, a program or a project. “Composition” means a
theorem about a surrounding context on that same obligation. Neither label
implies arbitrary nesting. The 189 open entries consist of one full-range
question and one interaction question per rule plus one indexing representation
question. Each can split into many proofs. New production obligations will
increase the denominator.

| Asset | Intended treatment | Condition for reuse |
| --- | --- | --- |
| Rule IDs, reviewed case inventory, tests, changed-output fixtures and kernel audit | Keep as the regression baseline | Extend the review to new production and generated paths. Tests remain separate from proof credit. |
| Local mathematical results | Import directly where possible | Match the types, ranges, state, evaluation order and failure assumptions exactly. Prove the premises from the real program. |
| Separate typed models and execution machines | Adapt with proved translations | Show that embedding an old fragment in the common model preserves its observations, including failures. Reprove only the cases where meanings differ. |
| Eight project readers and `ThorWhole.sound` | Keep as an independent cross-check | Their acceptance condition is too narrow to define valid Thor. Exact spelling can help find regressions even when several outputs are semantically legal. |
| Production frontend, pass selection, handwritten Rust, generated code bridge, printing and delivery | New end-to-end proof work | The existing audits and byte comparisons do not discharge this work. |

Inspect the current inventory with `python3 tools/check_semantics.py --json`.
For the pre-pilot counts omit the twenty-one `signed-*` entries listed in the
pilot review under `index-sequence`. Group
`rules` by `stage` and count each `obligations` entry once. Count both links
only when `composition` is nonempty and `replay.mode` is `odin`, `program` or
`project`. Inspect a row with `python3 tools/check_semantics.py --rule index-sequence`.

## How the hybrid implementation works

Use a small, typed language of **translation plans**. A plan records such
choices as capturing a base once, evaluating an index, checking bounds,
accessing the saved storage and unwinding on an early exit. Give the plan
an execution semantics independent of its printed Odin spelling.

| Route | First candidates | Proof required |
| --- | --- | --- |
| Generate from verified definitions | Finite policy choices, evaluation schedules, guard selection, construction of typed helper calls | Prove the plan constructor implements the rule. Prove that its generated production implementation realizes that constructor, or check the generated implementation once per compiler revision against a proved semantics. |
| Retain handwritten code | Interned names and types, storage layout, resolver indexes, work queues, caches and output buffers | For the actual code, prove a relation between concrete state and the abstract operation before and after every call. Cover failures, mutation, aliasing, overflow, ordering and termination. |
| Connect the two | Typed input facts, dispatch, shared data, layout, private names, output and runtime interfaces | Prove preconditions at each call, exhaustiveness of the dispatch and preservation of the shared state relation. A correct component called with the wrong arguments still fails. |

Prefer generated **data and small first-order plans** before attempting a
general Lean-to-Rust compiler. The existing [generated table checks](../../tools/check_vet_proof.py)
show how to detect drift. Add a proof of the table interpretation and its
use by production code. For handwritten kernels, try importing the actual
restricted code into a semantics with a justified connection to its source.
If that connection cannot be established, simplify the kernel or move its
semantic decisions to the generated route. A manually copied Lean algorithm,
matching hash or comparison on examples cannot close the implementation link.

Keep proof objects out of the hot path. Prototype the interface with the
existing node IDs, compact tables and shared buffers. There may still be
performance costs from changing data structures or algorithms. Measure them.

## First milestone

See the [indexing review](translation-index.md#general-indexing-results)
for the direct-return theorem, the general expression model, native
regressions and measurements. The results support
continued work on the production connection before expanding the scope.

Take **one checked signed read** through all seven parts before broadening
the implementation. Start with a saved, single-package, 64-bit host program.

```odin
package main
last :: proc(xs: []int) -> int { return xs[-1] }
main :: proc() {}
```

The existing compiler emitted a private helper, captured the slice, normalized
the bound with the captured length, supplied a source location and supplied
a result type using an unevaluated expression. This makes a useful pilot
because even this small rule crosses several implementation boundaries.

- Reuse [`ThorEvaluation.expression`](../../proofs/ThorEvaluation.lean),
  `address_order` and the [location and width proofs](../../proofs/ThorTranslation.lean).
  Their premises concern modeled terms, slots and actions.
- Prove the result for **all** valid slice arguments to `last`, including the
  empty-slice trap. An empty `main` would make an entry-only test vacuous.
  Add a calling entry, then arbitrary signed indices, a computed base and an
  index expression that changes the original slice binding.
- Connect the source derivation to [`Lower::access`](../../rust/src/access.rs),
  a generated normalization decision, one real handwritten routine, and
  [`Code::finish`](../../rust/src/emit.rs). Prove why the type query adds no
  evaluation. Check the actual sequence helper against its stated contract.
- Deliberately use the wrong length, evaluate a base twice, change the checked
  flag, swap two same-typed bindings, use a stale cache result and alter one
  printed token. Each must break the corresponding proof or implementation
  check. Also accept harmless identifier renaming and layout changes.
- **Decision point.** Require a source-to-bytes theorem for the pilot, a
  traceable link to both production routes, an explicit trust list and
  measured cost. If the Rust bridge fails, change that design here. Do not
  scale up by adding another special-case project reader.

## Seven work packages

Use these in order for the pilot. Then repeat the relevant parts for each
feature group below. Start the real parser, printer and Rust integration
during the pilot so problems surface before a large proof depends on them.

### 11A. Define one typed representation on each side

1. Give the source and target distinct syntax, with shared definitions of
   declaration identity, types, spans, layout, capabilities and target options.
   Distinguish expressions, writable places, types, unevaluated operands and
   compile-time actions. Make native Odin regions explicit.
2. State valid-input judgments from [the language rules](../language-rules.md).
   Include specialization keys, package visibility, ownership obligations and
   permitted modes. Record any rules that currently depend on an implementation
   limit or ambiguous evaluation order for design review.
3. Embed the first typed terms from [ThorInput](../../proofs/ThorInput.lean)
   and [ThorPackage](../../proofs/ThorPackage.lean). Connect each constructor
   to the [reviewed cases](translation-cases.json). Add a production mapping
   for each compiler branch and any path that bypasses it.

**Exit test.** Every valid pilot source has an elaboration. Renaming preserves
bindings and types. Changing a reference to another same-typed declaration
changes the derivation. Every accepted native region has a scope contract.

### 11B. Define what both programs do

1. Give Thor and Odin independent execution rules. Share mathematical values
   and primitive contracts only where their semantics agree. In particular,
   derive Thor negative indexing separately from the Odin sequence helper.
2. Define a relation on observable state. Permit additional private locals and
   intermediate steps while preserving storage identity, aliasing, typed widths,
   traps, locations where promised and ordered effects.
3. Adapt [ThorSemantics](../../proofs/ThorSemantics.lean),
   [ThorHeap](../../proofs/ThorHeap.lean) and [ThorSteps](../../proofs/ThorSteps.lean).
   Include infinite execution, partial effects before failure, allowed schedule
   differences and progress. Rule out a proof that succeeds because the target
   can get stuck or execute private steps forever.

**Exit test.** Prove the embedded old fragments agree with their new meanings.
Exhibit source and target traces that distinguish changed evaluation order,
a second callback, an early trap and a lost cleanup.

### 11C. Construct translations with proofs

1. Implement deterministic, executable plan constructors. Prove each is
   defined on every well-typed input in its domain, produces a well-typed
   target and simulates the source operation under its stated assumptions.
2. Start with [ThorEvaluation.lower](../../proofs/ThorEvaluation.lean) and
   [ThorTree.compile](../../proofs/ThorTree.lean). Reuse existing arithmetic
   and control results. Supply proofs for the real operands and contexts.
3. Make every helper, imported symbol, fresh name, duplication and erasure
   explicit. Distinguish duplicating syntax for a type witness from duplicating
   an effect. Record the justification for choosing a native operation.

**Exit test.** Construct the pilot plan from source alone, without being given
the expected output or assuming a successful checker verdict. Prove the same
statement for each new constructor before counting it as covered.

### 11D. Prove that the pieces compose

1. Define exactly what each child promises its parent about state, control
   exits, fresh names, captures, type information and cleanup. Prove that the
   parent supplies the child's preconditions and preserves its guarantees.
2. Prove composition by induction over typed derivations. Use call invariants
   and simulations for recursion, loops and shared declarations. Account for
   repeated specializations, mutual calls and nested generated helpers.
3. Join files using resolved providers and one global initialization order.
   Prove joint preservation when passes interact or share temporaries, including
   when evaluation stops halfway through the surrounding expression.

**Exit test.** Arbitrary legal nesting in the covered grammar follows from
one theorem. A new combination of covered forms requires no new recognizer.
Run changed-output tests at the boundaries where one pass consumes another.

### 11E. Establish the link to production code

1. Map [`Project::lower`](../../rust/src/project.rs), the
   [per-file emitter](../../rust/src/filelowering.rs), [`Lower::render_inner`](../../rust/src/lower.rs)
   and their fast paths to plan operations. Classify each as generated,
   handwritten with a refinement proof, or still open. Include early returns,
   caches, compiler parallelism and native pass-through.
2. Prove the generated route's serialization, decoding, interpreter and
   dispatch. Verify the actual generated artifact at compiler build time if
   the generator itself is outside the proof. Record the exact generated
   sources and configuration compiled into the release.
3. For retained Rust, prove that concrete executions implement the plan,
   including data representation and failure behavior. Bind that proof to
   the exact compiled definitions, dependencies, conditional compilation and
   build flags. Reject an uncovered implementation change in CI.
4. Prove both routes respect the same interface when called together. Test
   optimized and ordinary configurations. If a fast path remains uncovered,
   replace it with the proved route or leave the production claim open.

**Exit test.** A change in actual Rust that reverses operand order, changes
a guard or bypasses a constructor invalidates the implementation proof.
Rerunning a generator and refreshing fingerprints alone cannot restore it.

### 11F. Close the byte and environment boundaries

1. Follow [the Odin frontend](../../frontend/main.odin) through its
   [Rust adapter](../../rust/src/frontend.rs), packed nodes and resolver.
   Prove correct selection, tokenization, parse, scope, type inference,
   overload choice and conversion from original inputs. Include UTF-8,
   semicolon insertion, build tags and migrated files.
2. Prove the [fragment printer](../../rust/src/emit.rs) emits Odin that
   reparses and resolves to the intended target up to justified renaming.
   Cover precedence, quoting, token adjacency, copied text, helper placement,
   source paths, module aliases, compile-time reflection and location literals.
3. Prove project assembly and cache equivalence. Cover tool and SDK selection,
   changed and missing resources, serialized values, stale artifacts and
   restoration of independent storage. Use [ThorReuse](../../proofs/ThorReuse.lean)
   and [ThorDelivery](../../proofs/ThorDelivery.lean) as initial contracts.
   Check cold, warm, interrupted and parallel builds.

**Exit test.** Derive the pilot theorem from source bytes through actual
emitted bytes. No theorem premise assumes that the compiler parsed, resolved,
printed or cached the program correctly. Name the OS and external assumptions
that remain. Repeat for each supported target and configuration.

### 11G. Close and maintain the release theorem

1. Compose the actual paths from [the command driver](../../rust/src/main.rs).
   Show that optional instrumentation, cached work and saved evidence cannot
   change the specified semantics. Account for the options that intentionally
   change behavior. Require a total path for every valid case.
2. Check the theorem's dependencies in the existing Lean audit. Review the
   release source manifest, generated artifacts, toolchain and options.
   A change in the shipped implementation must require a corresponding proof
   rebuild. Keep `--whole` available for independent investigation.
3. Run the full compiler suite, linked rule tests, changed-transform tests,
   platform checks and performance comparisons. Report skipped cases and
   remaining assumptions separately.

**Exit test.** The release theorem quantifies over valid source projects,
without a premise that the eight readers recognize them or that an output
certificate exists. Publish the scope for each target. Only claim the
universal goal when every supported case is accounted for and the only
remaining assumptions are the agreed external ones.

## Rollout after the pilot

Repeat 11A–11G on progressively larger source domains. Each row must include
the interactions with all earlier rows. The order is a dependency plan,
not a requirement to finish a whole subsystem before testing the next one.

| Order | Extend the production theorem to | Existing starting points | Required boundary case |
| --- | --- | --- | --- |
| 1 | Scalar expressions, assignments, slices, indexed writes and loops | `ThorTranslation`, `ThorEvaluation`, `ThorTree`, `ThorSteps` | A later operand rebinds an earlier destination. A trap prevents subsequent effects. |
| 2 | Named results, switches, fallbacks, deferred exits, procedures, defaults, overloads, generics and recursion | `ThorControl`, `ThorUnwind`, `ThorCalls`, `ThorFrames` | A specialized callback returns early through nested defers and only the selected defaults execute. |
| 3 | Owned storage, relocation, scoped cleanup, pure functions and mandatory contracts | `ThorLive`, `ThorLifetime`, `ThorCheckedFn`, `ThorStatic` | Forward an owned result across a conditional transfer. Reject a possible borrowed escape and preserve accepted cleanup order. |
| 4 | Compile-time evaluation, generated helpers, collections, formatting and large numbers | `ThorFresh`, `ThorRunPackage`, `ThorServices`, `ThorPipeline` | Replay a generic imported computation after an input changes. Fresh and cached execution must give the same observable result. |
| 5 | Full package graph, inherited Odin, libraries, worker protocols, targets and modes | `ThorNames`, `ThorPackage`, `ThorSchedule`, `ThorMailbox`, `ThorWhole` | Distinguish shared providers, migration policy, helper initialization, partial worker startup and fallback without losing ordering or cleanup. |

For each rule in the [inventory](../semantics.json), maintain the source domain,
production paths, proof names, remaining assumptions and a counterexample that
would invalidate a faulty implementation. Record whether each old proof was
imported unchanged, adapted via a lemma, replaced or kept for regression only.
Track application coverage separately from proof completion. A gap in a
companion feature that affects normal compilation belongs on the critical path.

## Effort and decisions

These are planning judgments about the remaining work. “High reuse” means
substantial existing material is relevant. It still has to be shown to fit.

| Part | Expected reuse | Remaining effort | Main uncertainty |
| --- | --- | --- | --- |
| 11A. Typed representations | Medium | High | Whether the separate type, scope and storage models admit faithful embeddings |
| 11B. Execution semantics | Medium | Very high | Common observations across control flow, storage, divergence and native behavior |
| 11C. Verified translations | High for scalar expressions, uneven elsewhere | High | Constructing a total producer from proofs that currently assume a successful check |
| 11D. Composition | Medium | Very high | Whether every surrounding context establishes the child proof's premises |
| 11E. Production implementation | Low | Very high | Justifying the real Rust and generated paths without trusting their semantic decisions |
| 11F. Original and emitted bytes | Low to medium | Very high | Actual frontend behavior, name resolution, printing, options and cache reuse |
| 11G. Release guarantee | High for audit tooling, low for the final theorem | High | Showing that no supported build path escapes the proved implementation |

The highest uncertainty is the connection to actual code in 11E and the
frontend and printer in 11F. The evaluation pilot has the strongest existing
mathematical starting point. The proof that all those parts describe one
shipping implementation is predominantly new. Budget for a substantial
multi-month effort and reassess after the pilot. There is no defensible
percentage or completion date from theorem counts alone.

At the pilot review, publish the following before committing to a broad
rewrite.

- **Reuse.** Count pilot obligations closed by existing lemmas, those needing
  adaptations and those needing new proofs. Record engineering time separately
  for shared infrastructure and each additional rule. Use a second dissimilar
  rule, such as early return through `defer`, to check whether the approach scales.
- **Proof boundary.** Identify any remaining dependency on manual code
  transcription or trust in Thor-specific logic. If neither route can justify
  an implementation, mark it open and compare the cost of replacing it with
  a smaller verified component.
- **Cost.** Compare paired cold and warm builds of the same sources, targets
  and flags on the same host. Report median overhead separately for each,
  run-to-run spread, peak memory and compiler size. Keep the existing 5%
  build-time target and search limits. Report CI proof time independently.
- **Decisions for the user.** Escalate changes to language semantics, the
  definition of valid input, additional trusted components, platform coverage
  or the performance target. Keep the Windows PC offline until authorized.
  Pending platform results remain explicitly unverified.

The [progress log](translation-progress.md) records milestones and test
results. The 52-project corpus can expose regressions and measure build cost.
It cannot establish universal coverage.
