# Reviewing translation coverage

Start with the [coverage table](translation-coverage.md). A feature can have
a proof of its arithmetic and still lack a proof of when the operands
execute. The unit of review is one obligation under stated assumptions.
Its stable name combines the rule ID and the local name, for example
`index-sequence/narrow`.

For the current [Core roadmap](translation-core.md), use the
[typed boundary](translation-boundary.md). The `boundary` section of a rule
query links its cases, implementation groups and review assumptions.
The [operation inventory](translation-extensions.md) gives each rule an
`extensions` section. Check the operation and its limit against the
specific case before citing a proof. For instance, `basic-hash` has a
separate byte-fold result. It does not certify the selection of the
fields that contribute those bytes.
The [production inventory](translation-correspondence.md) adds a
`correspondence` section. For each obligation, follow `inputs` to
`requirements` to find the relevant functions and what remains to prove.
Use the Lean audit's `--premises` report to inspect implicit arguments and
conditions carried by input records.
The [whole-language coverage proof](translation-language.md) connects
the reviewed syntax and settings to the full obligation inventory.
The earlier numeric stage assignments still locate the original evidence.

## Inspect one feature

```sh
python3 tools/check_semantics.py --rule index-sequence
python3 tools/check_semantics.py --json > /tmp/thor-coverage.json
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
```

The first command lists source files, syntax tags, dispatcher lines, rule
tests, scoped claims and gaps. The second also gives the reverse index from
each named theorem to its module, line and obligations. These commands
check references and review drift. Only the third checks the proofs and
compares generated decisions with the compiler. Use
`python3 tools/check_semantics.py --run` for the full set of linked tests.
It treats a skipped case as an incomplete run.

### Example of reading a row

For signed element access, follow these separate questions.

| Question | Existing evidence | What still needs checking |
| --- | --- | --- |
| Is the base evaluated once and before the index? | `ThorSemantics.snapshot` and `ThorTranslation.validated_sim` thread the state through operand actions. | Establish that the reader supplied the right actions for each computed place. |
| Does an index use the captured length and current storage? | `ThorTranslation.location` compares the guards and resulting location. `ThorHeap.view_sim` covers saved spans. | Prove the actual mapping of slots, permissions and reallocated buffers. |
| Can normalization overflow? | `widened_fits`, `unsigned` and `narrow_checked` state the input ranges and permitted conversion. | Establish those premises for every concrete operand width and target. |
| Can the result be used inside another operation? | `composed_sim` admits related guards, continuations and cleanup. `sim_loop` handles each observation depth. | Supply simulation proofs for the surrounding operations and their inputs. |
| Does this apply to generated code? | The site reader supplies concrete source and target terms to Lean. Its regression tests change operands, bounds and evaluation order. | The reader, binding identity and primitive semantics remain assumptions. The checked sequence rule does not cover arbitrary pointer access. |

A checked site is weaker than a checked program. A program with one
unmodeled declaration can have many verifiable sites. The project checker
must still decline the whole-program claim.

## Interpreting the evidence

- **Specified** means that the [rule inventory](../semantics.json) records
  a requirement. This includes open work, expressed as goals.
- **Modeled** identifies a Lean definition. **Theorem** requires a named
  kernel claim for that scope. Reusing the same theorem at two boundaries
  does not make it two independent proofs.
- **Connected evidence** records the exact replay mode and a test. Source
  replay checks only input. Odin replay checks selected translated sites.
  Program and project modes cover larger but restricted grammars. A replay
  link alone does not establish the adequacy of either reader.
- **Composition** names a result about a particular context, such as a
  continuation, loop, frame or pair of linked packages. The theorem can have
  premises about its children. Composition and replay are separate columns.
- **Open** identifies an obligation with no credited model for that full
  scope. The extent and interaction goals are review prompts for each rule,
  not equal units of effort. Split them further as specific cases emerge.
- **Complete** requires an exhaustive correspondence between the valid
  source forms, the actual implementation and the semantics of the output,
  including compositions. No current rule is marked complete by this
  procedure. A test count, a lack of counterexamples or a successful file
  hash comparison cannot close this final obligation.

The theorem index distinguishes directly linked claims, supporting model
lemmas, private helpers, source checks and vet-only results. It follows the
repository's explicit `namespace`, `theorem` and `lemma` declarations.
The kernel audit also reads elaborated private and generated declarations
and checks their dependencies. Neither step proves the formal definitions
faithful to every intended Thor behavior.

## Original stage 1 scope

The [case manifest](translation-cases.json) records what a translation
must preserve. Its 323 case IDs refine 94 [language rules](../language-rules.md).
The IDs describe alternatives and contexts. Several can apply to one expression.
For example, a power assignment to an indexed element needs the arithmetic
rule, the storage and indexing rules, and the rule for capturing a destination
exactly once.

For a case `C`, use the following obligation for **every occurrence** in
the selected program, including nested occurrences and generated helpers.

1. Establish the dialect, configuration, typed operands, location and
   applicable context. Select the matching forms of `C` and all other
   applicable cases. Resolve each overload before applying a specialized
   rule. The list of candidate rules for a family is a union over forms.
2. Satisfy the case's `meaning` and each applicable source judgment. Inherited
   syntax keeps Odin's own constraints. For a Thor extension, establish
   that its expansion has the behavior in the linked rule, including any
   required effects that remain after syntax is erased.
3. Reject a translation claim if a linked `reject` condition holds. Also
   decline evidence for missing premises, unresolved alternatives or
   unsupported syntax. That outcome alone says nothing about whether
   the source compiler should diagnose the program. A static error
   required by the language must still be reported at its source.
4. Discharge the named obligations in the actual enclosing context. The
   `obligations` on a case point to the remaining open goals for its rules,
   including interactions and representation where applicable. The
   `judgments` table records those goals and the full list of scoped
   obligations. Check which hypotheses apply before reusing any proved
   fragment. No stage 1 record discharges a theorem.

### Inspect one case

```sh
python3 tools/translation_scope.py --list-cases --rule expr-power
python3 tools/translation_scope.py --case operator/power
python3 tools/translation_scope.py --case render/indexed-store
python3 tools/translation_scope.py --show rust/src/access.rs --rule emit-assignment
python3 tools/translation_scope.py --json-lines --rule emit-assignment > /tmp/assignments.jsonl
```

For instance, `emit-assignment/extent` requires a correspondence between
the actual destinations. Its `interaction` goal also applies if a later
operand reassigns a captured base. Reading the same integer result once
does not establish either property. `--case` prints the rejection conditions,
open goals, stages and tests alongside the case. `--list-cases` without a
rule prints the entire index.

### What makes the check fail

| Surface | Independent checks against the reviewed cases |
| --- | --- |
| Native syntax | Compare the ordered SDK node, expression and statement unions, the inline-range alias, token enumeration and spellings. Give each of the 19 node variants outside the 71 direct frontend cases a disposition. |
| Thor reader | Cover all 83 forms, five flags, 31 infix or conditional operators and ten punctuation roles. Check precedence, dialect sites and all five kinds of parser edits, including the bytes removed. |
| Attributes and permissions | Match the language reference and SDK inventory in both directions. Check the nine ownership clauses against both the README and compiler. A guard changes the outcome on which the clause applies. |
| Lowering | Walk all 68 ordered statements in `render_inner`, including the seven outside the older dispatcher index. Track nested choices, generated fragment operations, the two import resolvers and the helper packages they select. |
| Library | Check all 57 top-level `thor:basic` declarations including aliases and private helpers. Record the applicable contract for generated runtime imports and their native operations. |
| Build context | Record profiles, targets, compile-time modes, declaration attributes, macro definitions and uses, derives, embedded files and dependency identities. Keep assertion, type-assertion and bounds policies separate. |

The 84 implementation kinds include the 83 concrete forms and `Other`.
The review records `Branch`, `Comment`, `SelectorCall` and `SwitchBreak`
alongside the other kinds. The reader still has to classify native fallback
rows. For example, a branch requires both the operation and its label slot.
An unclassified `Other` cannot justify a translation. The
[lexical scope check](translation-model.md#grammar-and-lexical-scope)
covers all 84 kinds, including the fallback.

### Inspect nested decisions

The Rust visitor reads syntax before macro expansion. It traverses expression
arguments of formatting and helper macros and tracks nested invocations in
token trees. The Odin and Thor visitor scans significant tokens. They record
control transfers, match arms, conditional paths and short circuits. The
file index commits to site coordinates, choices and linked rules. Separate
source pins cover changes outside the indexed decisions.

Each exported site gives a file, enclosing function, kind, coordinates,
review group, stages and candidate obligation names. `cases` supplies
specific case IDs when available. Other sites have the applicable function
or source-group links. The ancillary help and project scaffolding groups
are outside the translation claim. Rust coordinates use one-based lines
and zero-based columns. Native reader positions are byte offsets. Check
the command's exit status before using a stream since a mismatch rejects
the inventory after traversal.

### Reproduce the review

```sh
python3 tools/check_semantics.py
python3 tools/translation_scope.py
python3 tools/check_language_reference.py --odin-root "$(odin root)"
python3 tools/translation_scope.py --sdk "$(odin root)"
python3 -m unittest tests.test_translation_scope tests.test_translation_coverage tests.test_translation_boundary
```

The first scope check works without SDK sources. The second requires the
pinned Odin checkout used by CI. Supply its directory directly if the local
Odin installation lacks the source or Git history. The reviewed categories
live in [catalog.py](../../tools/scope_ast/catalog.py). After inspecting any
source pin changes, use `--sdk PATH --propose /tmp/new-cases.json` and diff
that new file against the manifest. A proposal must pass the structural
checks. It cannot overwrite the baseline.

### What remains trusted

| Assumption | What would remove or narrow it |
| --- | --- |
| The reviewed grammar and case assignments reflect the language design. | Prove coverage of the grammar and total case selection. Review intended language changes independently. |
| Odin declarations and inherited behavior match the selected SDK. | Formalize the native operations or retain explicit external contracts. Comparing syntax alone checks only the declared vocabulary. |
| Rust macros, derives and conditional compilation behave as specified. | Check expanded code per toolchain or independently validate all generated output, including helpers. |
| Host selection, frontend trees and projections are faithful outside the proved reader. | Derive choices, tokens, types, permissions and bindings independently from both sets of files in stage 2. |
| Library effects and worker progress meet the published contracts. | Prove the applicable library implementations or state the external premises at each use. |
| The Lean kernel, native compiler, OS and hardware satisfy their specifications. | Keep these boundaries explicit. The translation claim ends at emitted Odin. |

## Reviewing a compiler change

1. Run `python3 tools/check_semantics.py`. Review the diff for each
   changed file listed. For example, a new branch inside an existing
   function can change evaluation order without changing the list of
   functions. Identify the triggering syntax, operands, outputs, omitted
   paths, effects, exits, relevant profiles and trust assumptions.
2. In [semantics.json](../semantics.json) add or refine the named
   obligations, attach exact model claims and add tests that distinguish
   the intended behavior from incorrect alternatives. Keep static rejection,
   diagnostics, source editing and runtime preservation separate. Retain
   an open interaction goal when child proofs still need to be connected.
3. Update the [review manifest](translation-review.json). Keep the goal
   names stable or explicitly record a split. Review the syntax and
   `lower.rs` indexes and the source group for each changed module.
   For new Lean declarations, add a scoped link or a supporting role.
   Update the listed SHA-256 values after review. The check normalizes CRLF
   to LF. It never accepts changed source by regenerating the report.
   Review role, packet field and assumption changes in the
   [trust ledger](translation-boundary.json). The separate `audit` group
   includes the inventory and proof drivers, the scope visitor, the raw
   packet adapters and the machine-readable ledgers. It receives no
   implementation credit. When case contracts change, first review and pin
   their inputs, compare the proposed cases with the previous baseline,
   then replace the baseline and review its new pin.
4. Run `python3 tools/check_semantics.py --write`, inspect the resulting
   pages, and rerun the audit and relevant tests. The translation CI job
   checks the manifest and runs the translation regression modules.
   Compare application outcomes as a separate check for regressions.

File review covers Rust compiler sources and build data, the Odin frontend,
the bundled runtime, the translation readers and Lean modules. Renames,
additions, deletions and edits inside a template all require review. Even
a comment-only change can require refreshing a fingerprint. The function
and dispatch indexes follow the coding conventions in `lower.rs`. They
provide navigation to the outer branches. The nested index detects decision drift.
Reviewers still check the meanings of branches and generated templates. Changes to compiler dependencies, build
environments, external libraries, the checker itself and future source
roots require independent review. A reviewer could incorrectly approve a
fingerprint. This is a change detector, never a premise of a Lean theorem.
