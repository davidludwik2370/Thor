# A five-step roadmap for certified Thor translations

Roadmap and implementation status as of 2026-12-15. This builds on [stages 9–15](translation-roadmap.md).
The [progress log](translation-progress.md) records actual runs. The [model review](translation-model.md)
lists the assumptions behind existing proofs.

See the [completion plan](translation-completion.md) for the rule assignments.
The [Stage 11 roadmap](translation-hybrid.md) uses this independent checker
for regression testing while targeting an ahead-of-time production proof.

## What success means

Prove each translation law once. When Rust emits Odin, have it also describe
which laws it used and where. An independent checker should either validate
that evidence against the actual source and output or identify the first
obligation it cannot discharge. Authors should never need to supply a Lean
proof for a new application built from covered constructs.

The target theorem, in plain language, is that **whenever the checker accepts
a source, an output, a configuration and a certificate, the output preserves
the source's specified behavior under the listed assumptions**. For
deterministic code, compare results, observable effects and exits. For
nondeterministic calls or workers, require each target observation to be
allowed by the source, including failure and progress requirements. Pin down
the observations before extending a rule to either case.

Two questions must be tracked separately.

- **Soundness.** Could a wrong translation be certified? Prove acceptance
  implies preservation, even for a certificate supplied by a faulty producer.
- **Coverage.** Can the compiler produce acceptable evidence for every
  translation in the supported language? Track uncovered cases explicitly.
  Even a sound checker can decline a correct program.

A changed translation still needs an automated check. Skipping that check
would require a separate proof about every execution of the Rust compiler.
The initial boundary ends at emitted Odin. The Odin compiler, native code,
OS and foreign implementations remain assumptions. A faithful translation
can preserve a source bug. A memory-safety claim requires separate source
evidence and a preservation theorem for the same code and configuration.

## Saved control certificates

**Tested on macOS ARM64.** The compiler can save
evidence for a new program containing implicit and explicit returns,
named results, early exits and deferred cleanup. A fresh replay does not
regenerate the translation. The format still relies on the existing
source-led planner for expressions, helpers, scopes, types and effects.

```sh
./thor transpile examples/implicit_returns --certificate --output-dir /tmp/thor-example
./thor verify-translation examples/implicit_returns --certificate /tmp/thor-example --json
```

Use a dedicated directory. Pass the same compile-time mode to both commands.
The producer writes `thor-certificate.json` alongside the project manifest.
Regenerating that directory without the switch retires the evidence.
Ordinary builds have no proof-tool dependency.

### What v1 checks

1. **Semantics.** A tail expression yields one evaluation. Its value,
   resulting state and effects, or its stop, cross the return boundary.
   Explicit returns keep their arguments in order. A bare named return
   copies initialized slots before ordinary deferred cleanup. In the
   [array fixture](../../tests/fixtures/composition/named_array/main.thor)
   the deferred write sets the local first element to 99. The two returned
   arrays are `[4, 0, 0]` and `[4, 1, 2]`.
2. **Local rules.** [Lean](../../proofs/ThorCertificate.lean) obtains the
   required sites from both renderings. It reads direct operands from
   the two observed streams. A direct tail must gain exactly one leading
   `return`. For a composed return, such as a switch, promoted scalar
   callback, clone, optional list or repeated string, it checks a control
   marker. The linked proof must also cover *every* token of the expansion.
   A marker alone establishes no operand or cleanup guarantee.
3. **Composition.** `ThorCertificate.preserve` takes workspace membership,
   the linked project judgment and successful control validation together.
   It gives complete ordered site agreement and equal modeled executions
   at every supplied loop fuel and call depth. `tail_once` uses an arbitrary
   shared integer evaluator. `named_cleanup` assumes the indicated snapshot
   and a successful cleanup. The latter says nothing about whether every
   execution initializes those slots.
4. **Evidence.** [Rust](../../rust/src/translation_certificate.rs) produces
   `thor-control-v1`. It records host, architecture, checked profile, mode,
   relative output identities, both SHA-256 digests and ordered steps.
   Each step identifies one frontend node, its rule, ordered input ranges,
   source and final output ranges, and the exclusive end of its subtree in
   preorder. Positions are half-open UTF-8 byte offsets. Rendering a
   speculative fragment alone emits nothing. Copied native files require
   byte equality and derive their identity sites during checking.
5. **Continuous checks.** [Tests](../../tests/test_translation_certificate.py)
   compare fresh and reused goals, alter dependencies, test generated variants
   with grouped and separate parameters, and check real execution under five
   profiles. Mutations replace an operator or same-typed binding, remove
   a return, change an early exit or deferred store, and forge digests and
   offsets. Additional Lean tests directly reject altered witness terms.
   The translation CI job includes this module by discovery.

[Replay](../../tools/translation_certificate.py) derives the project from
the entry, never from a certificate path list. It requests only `ast` from
the compiler, parses saved Odin separately and checks actual declaration
and reference pairs. The engine builds Lean terms from checked data.
The evidence contains no executable proof language. Typed input, host
selection, scanner and AST fidelity, decoding the ranges into token positions,
binding extraction, primitive contracts and the native backend remain
assumptions. No claim is made about the Rust compiler on unchecked inputs.

Use the batch driver to reproduce the portable portion in a checkout.
The second iteration re-reads all files and may reuse only identical Lean
scripts or closed goals within this process. Use a new report path each time.

```sh
python3 tools/translation_matrix.py --certificates --repeat 2 \
  --output /tmp/thor-control.jsonl examples/*
```

An unsupported project returns exit 2 even when the rest verified. See the
[current measurement](translation-runtime-results.json). The existing
fresh path remains available. Version 1 does not silently switch to it.

### Callbacks and generated packages

For a noncapturing generic slice comparator, Rust records the procedure
literal even when it renders the default before the enclosing body.
The checker places the lifted body after its owner in the output traversal.
An explicit inline override stays at the call. `comparator_sites` connects
the original and lifted signatures and return operands. The linked planner
and paired resolver check the generic parameter, selected declaration,
omissions and explicit overrides. This covers a particular callback shape.
It gives no general guarantee for closures or arbitrary specializations.

The [runtime checker](../../tools/translation_runtime.py) checks support
files selected by the imports. Each reported runtime step must match the
source node, its operands and its actual place in the saved output.

| Package | What replay checks |
| --- | --- |
| `intrinsics` | Exact source bytes and corresponding control positions. |
| `parallel/pmap` | The import rewrite, four dependent result defaults moved out of signatures, optional metadata import and unchanged remaining body. |
| `basic` | Pinned fixed regions for supported SDK inputs plus an independently reconstructed addition helper. This includes raw union, overlap, field count and padding guards and ordered field writes. |

For `basic`, the checker asks the frontend for declaration inputs via
`ast --record-inputs`, including SDK declarations loaded by no-allocation
analysis. This does not render another translation. `field_operands` and
`field_append` relate the observed guards, destinations and both operands
to ordered field operations. Reflection, the field operation and the fixed
library contracts are assumptions. Changing a fixed library region requires
review and new pins. A new SDK configuration may be unsupported. Checking
the generated package does not prove the native library or worker behavior.

### Remaining work after callback and runtime replay

The [initial run](translation-certificate-results.json) accepted ten
projects. The [new comparison](translation-runtime-results.json) accepted
the same 17 projects as fresh replay twice, covering 104 application steps
and 810 runtime steps across six imports of the support packages.
The other 35 projects encounter earlier model boundaries. Several distinct
specializations emitted from one node still need individual identities.

The planning ranges below remain broad. Reuse of the linked and paired
checks was effective, but control events carry no general storage proof.
The next ownership milestone should follow a promoted result through
allocation, aliases, caller delivery, early exit and release. Keep widening
the rule inventory and the primitive contracts alongside that work.

## Current coverage

The [obligation table](translation-coverage.md) is the primary measure.
It separates the model, theorem, reader and composition evidence for each
rule. The [review procedure](translation-review.md) explains each column.
The [application run](translation-runtime-results.json) checks for
regressions in interactions across real programs. It gives no estimate of
language completeness.

### Effort estimate

For planning, assume coverage of Thor's current extensions, their supported
combinations, and an explicit boundary for inherited Odin and external
operations. Include automatic emission, independent replay and regression
coverage. Exclude a proof of arbitrary Odin, the native backend and every
possible execution of the Rust compiler. These broad ranges reflect the
amount of existing work likely to be reusable. They are engineering estimates,
not measured proof coverage or calendar predictions.

| Step | Share of total effort | Estimated complete | Largest remaining cost |
| --- | ---: | ---: | --- |
| 1. Specify semantics | 15% | 50–70% | Exact behavior and trust boundaries for every rule |
| 2. Prove transformations | 25% | 40–60% | Generalizing restricted proofs and discharging side conditions |
| 3. Prove composition | 20% | 30–50% | Connecting identities, state and effects across nested rewrites |
| 4. Emit and check certificates | 30% | 10–20% | Rust emission and a checked connection to real input and output |
| 5. Establish continuous coverage | 10% | 60–80% | Independent generated tests, configuration coverage and ongoing checks |

Roughly one-third to one-half of this scoped effort appears reusable.
The first working certificate confirmed we can reuse the workspace checks.
The ranges above remain provisional until we can independently check a
full ownership transfer. A difficult open question is how
much of the scanner, type resolution and host extraction can be checked
independently without making verification impractically slow.

## 1. Complete the semantic contract

Reuse the [language rules](../language-rules.md) and [execution model](../../proofs/ThorSemantics.lean).

- [x] Give every existing rule named obligations, a category, scoped evidence
  where available and explicit open work. Index the known syntax tags,
  central dispatch, lowering modules and additional emitter boundaries.
- [ ] Replace remaining group-level associations with case-specific
  derivations. Demonstrate exhaustiveness of the grammar and helper paths.
- [ ] Cover the rules without a linked theorem. Start with
  `expr-constraint`, `format-helpers`, `contract-read`, `contract-write` and
  `contract-drain`. Give `program-migration`, `attr-unused`, `attr-ignore`,
  `vet-edit` and `tool-errors` their own appropriate obligations. A runtime
  equivalence proof cannot establish that invalid code gets a good diagnostic.
- [ ] Specify evaluation order, identity, widths and rounding, exits, traps,
  cleanup, allocation failure, assertions, bounds policy, compile-time
  dependencies and permitted worker schedules. Define precisely what an
  unchanged Odin operation may assume about its environment.
- [ ] Give each case an executable example that distinguishes it from a
  plausible wrong interpretation. Resolve ambiguous language rules before
  deriving the intended behavior from the current compiler.

**Exit condition.** Every in-scope case has independent source and target
interpretations or an explicit shared primitive contract, stated premises,
observable outcomes and an accountable test. Record remaining assumptions
separately from proved facts.

## 2. Prove reusable lowering rules

Reuse [control flow](../../proofs/ThorFlow.lean), [storage](../../proofs/ThorHeap.lean),
[compile-time evaluation](../../proofs/ThorEval.lean) and the other scoped lemmas.

- [ ] Give each rewrite a stable, versioned rule ID, typed parameters,
  checkable premises and a preservation theorem. State the required relation
  between source and destination state before and after the rewrite.
- [ ] Start with implicit returns, explicit early exits and value-producing
  switches. Then cover signed indexing, exactly-once captures, named result
  copies, shadowing and cleanup. Continue through ownership, generic
  specialization, compile-time evaluation, helpers and worker contracts.
- [ ] Replace template-specific proofs with laws over valid operands,
  continuations and environments. For inherited Odin, require the same
  bindings, types, control context and observable primitive effects.
- [ ] For each rule, alter a premise as well as an output. Require rejection
  for the intended reason, including when the two variants print the same
  value on the example input.

**Exit condition.** Each supported lowering has a checked general theorem.
Every missing premise yields a specific open obligation. A compiler-supplied
Boolean cannot discharge a premise by itself.

## 3. Prove the rules compose

- [x] Permit different private scalar slots under related operand actions
  for the six local site forms. Preserve saved spans and lift the simulation
  through guards, continuation, cleanup and finite loop observations.

Build on [ThorCompose](../../proofs/ThorCompose.lean), [ThorLink](../../proofs/ThorLink.lean)
and [ThorWorkspace](../../proofs/ThorWorkspace.lean).

- [ ] Carry declaration IDs, scope, generic substitutions, evaluation order,
  storage identities and outstanding cleanups through parent and child proofs.
  Begin with the current shadowed-result limitation.
- [ ] Check expression nesting, loops and recursion, call/return transitions,
  short circuits, traps and deferred cleanup. Explain finite execution-depth
  assumptions explicitly. Check that helper temporaries cannot capture a
  user binding or change a subsequent evaluation.
- [ ] Compose across packages, generated support and configuration selection.
  Require a complete accounting of meaningful source operations and emitted
  operations. Represent intentional erasure, sharing and one-to-many rewrites
  explicitly. Byte coverage alone is insufficient.
- [ ] Relate compile-time evaluation and reuse to the same input snapshot,
  target and dependency set. For parallel work, connect captures, result
  positions, partial creation failure, completion and cleanup.

**Exit condition.** One theorem derives the promised project observation
relation from valid child derivations and checked links. Altered binding IDs,
missing operations and incompatible state assumptions cannot compose.

## 4. Have Rust emit independently checkable certificates

The [Python project reader](../../tools/translation_project.py)
reconstructs a proposed proof from source and output. Lean already checks
parts of that proposal. Rust emits [source maps](../../rust/src/emit.rs)
and a [manifest](../../rust/src/project.rs). Neither records a complete
semantic derivation of the lowering. Retain the existing reader as a
comparison during the transition.

1. **Define the format.** Use plain versioned data. Include source and Odin
   file identities and digests, selected configuration, rule-set version,
   dependencies and pinned primitive contracts. Each node records its rule,
   source operation, ordered children, emitted ranges, binding and type
   references, and evidence for rule-specific premises. Use distinct IDs
   for two declarations that share a spelling.
2. **Prove the checker.** Construct a small deterministic checker in Lean.
   Prove that accepting its data entails the step 3 theorem. Derive the
   observations from the supplied files independently of the rule IDs.
   Recheck that ranges, tokens, lexical scopes, types and helper bodies
   actually instantiate each rule. Bind any remaining trusted parser or
   resolver inputs explicitly. Reject unknown rules, missing children,
   cycles in proof dependencies and unexplained generated work.
3. **Instrument real lowering.** Start with opt-in emission at the point
   Rust chooses a rewrite. Preserve the existing source-map format for TLS
   and the debugger. Record final output offsets after edits and helper
   insertion. Ensure enabling evidence leaves emitted Odin unchanged.
4. **Replay independently.** Check a saved certificate against separately
   supplied source, output and expected configuration without rerunning the
   producer. Treat hashes as identity checks only. A faulty compiler could
   change both the output and its digest. Never execute proof code supplied
   by the producer. Report the rule, source span, output span and unmet
   premise. Keep unsupported, mismatch, malformed evidence and resource
   exhaustion distinct.
5. **Scale and measure.** Reuse validated subproofs only when all semantic
   inputs and checker versions match. Check fresh and reused results agree,
   including after a dependency changes. Measure ordinary compilation,
   evidence generation, certificate size and independent checking separately.
   Keep ordinary builds unchanged by default. Use the existing 5% cold and
   warm build overhead target before considering default emission.

**Exit condition.** A clean independent replay validates new programs in
the covered language. Changing the compiler, output and certificate together
to implement a different operation still fails when checked against the
original source and expected policy. No silent fallback counts as verified.

## 5. Use real applications as regression tests

- [ ] Maintain a portable suite of small published fixtures plus the 30
  bundled examples and 22 local applications. A fresh checkout should run
  the portable portion without private files.
- [ ] Generate unseen combinations, including renamed declarations,
  nested early exits, generic callbacks and allocation lifetimes. Include
  valid programs, incorrect outputs, incorrect certificates and invalid
  source. Check the earliest failing obligation and location.
- [ ] Compare existing replay, emitted certificates and native observations
  on their common domain. Investigate disagreements before replacing the
  old path. Run debug, optimized, assertion-disabled and unchecked profiles
  as applicable. Record platform gaps separately.
- [ ] Track rule coverage, unhandled compiler branches, rejected mutations,
  trusted assumptions and end-to-end applications separately. Keep search
  limits unchanged. Use the 35 currently unsupported projects to choose
  representative tests for general rules.

**Exit condition.** Every in-scope emitter case has positive and negative
coverage, new combinations need no application-specific checker code, and
regressions are visible in CI. Retain the 52-project milestone from stage
15.4. Passing all 52 alone cannot establish universal correctness.

## First milestone acceptance criteria

- [x] Check `quad :: fn(x: int) -> int { 4 * x }`, its explicit return
  equivalent and a fresh variant with two inputs.
- [x] Reject a changed operator even after updating the digest and
  certificate to match the altered output. Reject a same-typed binding
  change, a missing return and a stale configuration.
- [x] Check an early exit and the ordinary exit of a named array result
  with a deferred write. Reject a change to the deferred assignment.
- [x] Compare saved and fresh replay on the same 52 projects. Check repeated
  results, dependency changes and ordinary build overhead separately.
- [x] Connect lifted slice comparators to their source defaults, check
  overrides and reject substituted comparator bodies.
- [x] Validate the three generated packages above and reject changes
  even when the producer updates the saved digests.

The [host report](translation-runtime-results.json) lists each outcome.
Next, address repeated generic instantiations and storage transfer across
procedure boundaries.
