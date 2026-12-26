# How much of 1.6g is left?

December 17, 2026 · Local Mac · [Release criterion](../translation-release.md#closing-step-1) · [Checkpoint log](../translation-progress.md)

The [Core 8.1 plan](../translation-core.md#81-local-variables) starts with a family of declarations. This audit records where the earlier frontend work stopped. Remaining gaps include syntax absent from the model reader and valid forms without a derivation in the independent grammar.

**December 18 update.** [Core 8.12c](../translation-syntax.md) rechecks
all 116 original dialect and input pairs and 16 new combinations against
both frontend paths. The original audit numbers below describe the earlier
checkout. Successful comparisons leave the grammar completeness question open.

## From a counterexample to a shared rule

The original audit found that the native parser and the Lean reader both accepted `x: int = 3;`, but the statement relation could only derive `:=` for local variables. Increasing the depth could never help. Core 8.1a replaces that impossibility result with a [constructive regression](Gap.lean). For this example the kernel checks the six scanned tokens and the exact declaration tree, leaving the semicolon and any following tokens intact in either implicit-return mode.

[Names](../../../proofs/ThorFrontGrammar.lean#L290) records the name list and each cleanup marker. [Variable](../../../proofs/ThorFrontGrammar.lean#L3176) describes the optional type, initializer list and operator. File variables take the same rule with an empty marker list. Procedure bodies, nested statements and control-flow headers use [LocalBinding](../../../proofs/ThorFrontGrammar.lean#L3232) with the expression grammar available in their context.

| Form | Syntactic effect |
| --- | --- |
| `x: T` | Keep the type and an empty initializer list. The reader requires a boundary. |
| `x := e`, `x: T = e` | Keep the initializer and optional type. Record the separator span. |
| `x :> e`, `x: T > e` | Keep the initializer and optional type. Record the edit from `>` to `=` and preserve its location for immutability checking. |
| `a, b: T > e, f`, `_, b := pair()` | Preserve both lists in source order. Checking the number of results belongs to typing. |
| `a~, b ~:> pair()` | Remove each `~` at its own byte position. Only named local owners with inferred initializers may carry a marker. A discard may appear unmarked. |

The 8.1a result takes type and expression derivations and depth bounds as inputs. Core 8.1b supplies them for the source forms below. Constants such as `x :: 3` have a separate rule. Scope and type checking belong to 8.1c, and the rules governing writes through aliases and projections belong to 8.1d.

## Core 8.1b · From source to a local variable

[ThorLocalSource](../../../proofs/ThorLocalSource.lean) gives two ways to use the result.

- For existence, [`Written`](../../../proofs/ThorLocalSource.lean#L847) describes source tokens. It takes no declaration tree, parser success or recursion budget. Given a derivation of the lexical rules on the raw bytes, [`total`](../../../proofs/ThorLocalSource.lean#L865) constructs the local item at the indicated token boundary. It works in either tail mode at any positive statement depth. [`completeFile`](../../../proofs/ThorLocalSource.lean#L890) derives a file containing a named, parameterless procedure, any nonempty list of such locals and independently derived file siblings. The final semicolon inside the block is optional.
- For exact output, [`record`](../../../proofs/ThorLocalSource.lean#L381) specifies the children, names, optional type, values, separator and edits independently of the reader's declaration builder. [`fromBytes`](../../../proofs/ThorLocalSource.lean#L524) proves the byte locations of the names, cleanup marks and operator, and ties the ends of the type, initializer and declaration spans to physical tokens. A newline can supply a semicolon without a literal semicolon byte. [`unique`](../../../proofs/ThorLocalSource.lean#L458) rules out a second tree or a different split at a semicolon or closing brace. The proofs also cover isolated initialized control headers, nested statement readers and composition with other rows.

The closed syntax covers all variable forms in the table above. Type operands include names, qualified names, pointers, slices, dynamic arrays, arrays with scalar lengths and maps. Value operands include scalars, grouping, unary minus, calls with zero or one ordinary argument, indexing on a scalar head and binary operators with a scalar left operand subject to precedence. These rules impose no fixed limit on recursive nesting or the number of names, values and statements.

The broader composition proofs accept additional children through [`TypeForm`](../../../proofs/ThorLocalSource.lean#L295) and [`Expression`](../../../proofs/ThorLocalSource.lean#L166). Each new operand must justify its own spans, permissible lookahead and depth. For [interpolations](../../../proofs/ThorLocalSource.lean#L663), a format trace and ordered physical field tokens establish that the embedded expressions fit within the string's bytes. The initializer list splits at a real comma and carries the remaining byte allowance through subsequent values. The former token-only bound gave the last expression in `x, y := 0, f"{((((x))))}"` three levels including its terminator. The reader requires six. The [kernel regression](../../../tests/translation_local_source.lean) checks both the insufficient and sufficient depths.

The source theorem is relative to the lexical, layout and operand rules listed here. It makes no claim that every Thor expression or type already has such a derivation. For example, a native comparison for a call with two arguments exercises the parser but does not extend `ValueText`. This is a Lean reader result. Connecting it to all native packets and the Rust transpiler remains 8.1f.

## Core 8.1c · Lexical binding and local types

Consider this pair of declarations.

```odin
x := true
{
    x, y :> 2, x
    // The inner x is an int. The initializer for y read the outer bool.
}
```

The [local typing proof](../../../proofs/ThorLocalTyping.lean) starts with the same source and grammar as 8.1b, plus the incoming lexical environment for the current file and specialization. It needs no supplied answer about the selected local, result slots or final frame.

1. `fromSource` derives the declaration and remainder from the raw file. `partition` proves the tree's name spans and type role separate the children into the exact names, optional type and initializers specified by the source rule. `recordExact` connects the resulting check to the declarative `Checks` judgment. `fullFile` and `runExact` compose it over a sequence of any length.
2. `nearest` and `uniqueSite` give each lexical use a unique target, including its file, specialization and byte offset. `previous` preserves every occurrence in order, including repeated names, and binds all of them in the original frame. That includes the type annotation. A local value can hide a type. In `lib.Point`, only `lib` is a lexical lookup. Its exports supply `Point`. An interpolation visits its expressions and skips its synthetic callee.
3. `annotatedType` proves a type denoted by a name, qualified name, pointer, slice, array, dynamic array or map reaches every slot unchanged, even for an uninitialized group. An incompatible initializer or an unresolvable annotation cannot silently trigger inference. `defaulted` proves exact arity, slot order and per-position defaulting without an annotation. Multiple results flatten in source order. A lone map lookup supplies a success flag in a two-name declaration. A blank consumes one checked result.
4. `installExact` checks the whole group before introducing bindings. At least one name must remain after removing blanks. The group cannot repeat names or redeclare a name in the same frame. `installed`, `shadow`, `unrelated`, `restore` and `persists` show what becomes visible, where the previous binding came from, and which bindings survive. `deterministic` and `rejected` cover unique success and rejection in this model.

**Boundary.** The local binding proofs are parametric in the type rules for non-binding expressions and assignment compatibility. Those rules see the operator and its ordered child types. They cannot choose a lexical target. The executable instance `rules raw` uses the original bytes for literal kinds and array dimensions, and takes canonical outer bindings, package exports and instantiated signatures as inputs. It computes type selection for well-formed operands. Value-dependent legality such as whether an integer literal fits in `u8`, full overload and type elaboration, and the validity of those incoming bindings remain separate obligations. A failed model check alone does not establish a compiler error.

The [kernel cases](../../../tests/translation_local_typing.lean) include deliberate wrong links, swapped slots, changed types and parsed but invalid declarations. [Native tests](../../../tests/test_translation_local_typing.py) compare the resolver with the same numeric expectations used by Lean and check runtime types in three build modes. The [package replay tests](../../../tests/test_translation_composed.py) also perturb bindings in an explicit immutable group. Checking writes and aliases belongs to 8.1d, preservation of emitted behavior to 8.1e and the general connection to Rust to 8.1f.

## Core 8.1d · Immutable locals and borrowed views

The [access proof](../../../proofs/ThorLocalAccess.lean) answers two questions.
Which writes are forbidden through the binding introduced by this declaration?
Which restrictions survive when a value is copied or a reference is passed on?

1. `marker` reads the declaration's own replacement edit and relates it to
   the separator. Cleanup marks do not change mutability. `fromSource`
   composes the scanner and declaration reader with 8.1c and the permission
   check. `packing` accounts for each result in order. A blank consumes one
   result without introducing an alias. An ordinary mutable slice binding
   already requires writable element access. Taking a read-only view leaves
   the original writable route intact.
2. `placeSource`, `selected` and `immutableSlot` connect the identifier to
   the site selected by the lexical rules. Initializers read the old frame.
   A missing or mistyped cell cannot fall back to an unrestricted value.
   `once` counts one introduction per named site in an admitted group and
   lifetime. `noReinit` rules out introducing it again and `staticReentry`
   reuses an initialized static group.
3. `exactPath` proves both directions between the executable test and
   inductive permission rules. Direct fields, fixed arrays and slice
   elements propagate protection. A map update also needs permission on
   the map header. An existing pointer's pointee and native dynamic-array
   elements keep their own permissions. `through` and `captured` follow a
   surviving origin through any finite chain of projections, views, copies,
   outer clones and joins. A copied record may change its inline fields.
   A slice in that record still references the original backing.
4. `storeExact`, `replacement` and `distinctField` distinguish replacing
   a specific writable header from writing through it. A summarized array
   element cannot clear a sibling's permission. A branch join retains
   restrictions from either arm. `sourceTrace` proves that every accepted
   action on a named immutable local respects its protected paths and that
   the binding stays frozen after any finite sequence. The actions include
   writes, mutable addresses, writable iteration, raw data access and
   passing a slice to a writer.

**Scope.** The declaration syntax is 8.1b's `Written`. The theorem assumes
the enclosing typed environment and consistent incoming storage. Field
layouts, expanded implicit projections, lifetime identities, non-place
result summaries and a complete account of uses and effects come from
the surrounding program. Indices summarize all possible elements. A
conservative refusal to grant write access does not prove an actual write
occurred. The lifetime log counts binding events in the model. Emission
and execution of initializers are 8.1e. Correspondence of the native
parser, resolver and effect extraction to these inputs is 8.1f.

[Kernel examples](../../../tests/translation_local_access.lean) parse local
declarations and write targets and check the resulting decisions.
[Compiler and TLS regressions](../../../tests/test_translation_local_access.py)
exercise positive and negative variants, including fixed arrays of records,
crossed assignments, branch-local shadowing, type switches and unsaved edits.

## Core 8.1e · Emitted Odin locals

[ThorLocalEmission](../../../proofs/ThorLocalEmission.lean) proves the
local declaration rule from the source grammar through the modeled Odin
declaration. `fromSource` starts with an 8.1b declaration at a known
statement boundary and a successful 8.1c–d check in its enclosing frame.
It proves that the printer produces an output and that this output
preserves typing and execution. No successful print or target type check
is assumed.

1. `sourceOrder` orders token origins through scanning, grouping and line
   handling. `emitClause` applies the same edits to tokens and bytes. It
   removes owner markers and changes an immutable binding separator to
   `=`. The byte relation preserves every intervening byte, including
   comments, the preamble and initializer text. The target reader accepts
   the edited tokens as a plain declaration at the same boundary.
2. `types` computes the target layout by expanding result groups and
   zipping types with names. It recovers the source observations, including
   references in the old frame, inferred and explicit types, result
   positions and the frame after all new bindings enter scope.
3. `exactEffects` compares recursive source evaluation with an operand
   stack. Each reached expression executes once in order, even for a
   blank. Early exit and divergence retain the observed prefix without
   installing the group. `totalExecution` rules out a failed store for
   well-sized results. `mixed` locates a result by counting all earlier
   results. For `_, a~, b~, _ := first(), both(), last()` with widths
   1, 2 and 1, the two owners both come from `both()`.
4. `oncePerLifetime` links the successful writes to 8.1d's introduction
   log. `staticReuse` skips initialization on persistent re-entry.
   `cleanupBinding` identifies the exact declared symbol of each deferred
   release. `scheduled` pushes the saved allocators in declaration order.
   Unwinding uses the final values of the bindings in reverse order.

**Scope.** The model preserves source origins on target tokens. It parses
those tokens in the shared plain declaration grammar. The byte theorem
covers the binding edits in isolation. Allocator capture and cleanup are
structured actions. The surrounding translation supplies the lifetime,
shared type and conversion rules, zero values and the behavior of each
child expression, including result arity and any explicit allocator
observations. These are per-expression requirements. The rule proves
their ordering, placement and combined effect. Relating the production
parser, resolver and emitter to this model, including helper text and
re-tokenization, belongs to 8.1f. Build and cache histories belong to
8.1g. The external Odin toolchain remains a trust boundary.

[Kernel examples](../../../tests/translation_local_emission.lean) include
deliberately altered result order, effects and cleanup. The [paired,
compiler and TLS tests](../../../tests/test_translation_local_emission.py)
compare source edits with generated Odin, check a hand-written Odin
counterpart and measure allocator behavior on real scope exits.

## Core 8.1f · Native local declarations

For `_, a~, b~, _ := first(), both(alloc), last()`, the parser records
four name positions, two owner markers and a separator. The resolver must
keep both blank slots. Both owners come from the middle call. If the two
results are slices, two capture wrappers must evaluate `alloc` **once**.
If the second result is a dynamic array, only the slice needs the wrapper.
Both owners still need cleanup.

[ThorLocalPlan](../../../proofs/ThorLocalPlan.lean) generates the
[Odin parser operations](../../../frontend/parser/local_plan.odin) and
[Rust helpers](../../../rust/src/local_plan.rs). The parser records the
names and marker positions, selects the separator policy and records the
edits. Resolution, owner checking and lowering share the result position
iterator. The emitter uses the generated names, setup, capture and cleanup
templates. `ThorLocalNative.installed` compares both checked-in sources
with the Lean generator in the kernel. After deliberately changing the
plan, regenerate them with `python3 tools/check_vet_proof.py --write-local`.
Ordinary builds use those sources directly.

[ThorLocalNative](../../../proofs/ThorLocalNative.lean) has two results.

1. **From a declaration to its plan.** Given an 8.1b source derivation
   and the local typing and access judgments, `produced` and `plan` derive
   the parser rows, old-frame uses, new bindings and file plan with 8.1e
   preservation. No observed file or successful replay is required.
   `invalid` excludes a declaration with no valid access judgment.
   `allPositions`, `producer` and `route` count results by operand, including
   blanks. `wrapping` and `oneArgument` relate the nested calls to one
   evaluation. `deferred` retains the original owner order for registration.
2. **From actual observations to agreement.** `sound` and `production`
   require a successful comparison. The checker scans the physical bytes
   after the binding edits, compares lexemes and the statement terminator,
   and only then restores source coordinates for the 8.1e target reader.
   It compares the projected parser subtree and side tables, the Rust
   identifier links, slot types and lock, and every byte of the decorated
   output including the supplied import suffix. `unique` excludes any
   second, different report in the same context.

**Boundary.** The surrounding translation supplies the statement boundary,
parent and first row, fresh name stem, scope and store, operator and child
contracts, resolved allocator parameter and imports. The direct wrapper
model covers positional factory calls, including multiple results, and
distinguishes maps and dynamic arrays through nominal aliases. Other child
rewrites and package composition require their own proofs. Replay checks
one binding in an otherwise unchanged file. A failed comparison alone
cannot distinguish an unsupported input from a compiler defect.
The projection, generator templates, remaining handwritten Odin and Rust
code, external toolchains and runtime implementations remain trust
boundaries. This step does not prove that every execution of the compiler
produces a matching observation. Configuration and cache composition are
8.1g.

The [native regressions](../../../tests/test_translation_local_native.py)
read the unmodified Odin parser packet, query the Rust resolver and use
the actual file written by `thor transpile`. They also parse that file
in Odin mode, including the helper declarations. The
[kernel fixtures](../../../tests/translation_local_native.lean) cover
physical token changes and rejected bindings. The native comparisons
include deliberately changed rows, edits, links, result positions, types,
helper calls and file contents. Run the checks from the repository root
with `python3 -m unittest tests.test_translation_local_native`.

## Core 8.1g · Local declarations across builds

Suppose `x :> identity(choice.VALUE)` stays unchanged while an imported
file changes the type of `VALUE` from `i8` to `i32`. A parser hit is fine.
Reusing the old result type would be a mistake. For every build, the
reference is a fresh translation with **that build's** inputs. Two builds
with different inputs may correctly disagree.

[ThorLocalHistory](../../../proofs/ThorLocalHistory.lean) gives the following
results for the local declaration rule.

1. **Syntax.** `diskExact` covers independent normalized and raw stores,
   misses, interrupted publication, replacement, eviction and disabled
   reads. The parser request contains the schema, exact parser context and
   source bytes. `ThorIndexCache` checks the framed request even if every
   digest and bucket collides. The representation law for a codec says
   that if it reads its own serialization, the fragment at the requested
   offset agrees with the reader. Decoding may also fail.
2. **Bindings and access.** `buildExact`, `demands` and `traceExact` keep
   positive and negative replies specific to the project image, token
   position and specialization. An image includes the parser inputs,
   dependency and resource observations (including absence), tools, target,
   ordered options, definitions and build modes. Changing it discards
   semantic replies. The model allows incomplete queries, import tracking,
   closed retries, worker snapshots and restarts. A known inactive arm has
   no plan. A pending condition keeps both possibilities for later selection.
3. **Preservation.** For any finite prior history, `preserved` derives a
   plan, bindings, permission state and 8.1e execution agreement from the
   source and child judgments. This needs no observed output. `rejected`
   covers active declarations without an admissible binding. For native
   observations, `checked` requires the 8.1f comparison and target reread.
   `changed` rules out any second, different report for the same inputs,
   even after a different history.
4. **Compile-time inputs.** `composition` compares the entire sequence of
   results with a fresh interpreter. Each event may offer different
   compile-time records, including stale or missing records for the same
   initializer. This uses the existing `ThorReuse` job semantics.

**Boundary.** The theorem concerns the local rule with the same source,
scope, child and runtime contracts as 8.1b–f. It assumes the image contains
all inputs that can affect the children, the codecs meet their representation
laws and parser publications come from those writers. It does not establish
that every native invocation captures every input, that arbitrary bytes are
valid parser output, or that the full Rust driver and filesystem implement
the model. Only the existing compile-time job fragment is covered. The
external Odin toolchain and the handwritten native code outside the checked
interfaces remain open for the whole-language goal.

Run `python3 -m unittest tests.test_translation_local_history` from the
repository root. The [kernel fixtures](../../../tests/translation_local_history.lean)
exercise hits, stale replies and configuration changes. The
[native suite](../../../tests/test_translation_local_history.py) checks
the parser protocol, symbols and delivered bytes against 8.1f observations,
with a history quantified over each replay. It checks actual cache-hit
counters, compares diagnostics for disk and editor inputs and exercises
cleanup and conditional writes with assertions enabled, assertions disabled
and unchecked release flags. `thor transpile` can emit a deferred diagnostic.
The build test checks that only a selected invalid write triggers it.

## What was checked

- [Inventory](inventory.json) indexes 180 named top-level procedure implementations under `frontend/` across 12 non-test Odin files. It excludes handler type aliases and the overload group. It separately maps the 71 AST variants explicitly matched by the exporter, 22 node fields, 24 output fields, and the 117 non-structure inductive families with 424 constructors in `ThorFrontGrammar` and `ThorLocalSource`. The constructor names were checked against the elaborated Lean environment. The groupings are a manual review by principal responsibility. The counts are mechanical. Neither counts all branches, anonymous helpers or language rules.
- [Cases](cases.json) and [results](results.json) record 100 small programs chosen to stress the boundaries of the model. All passed `thor check .` and the freshly built native parser. A subset of 16 also passed `odin check -file` and the native frontend's Odin mode. The witnesses are syntactically and statically checked. Their runtime behavior was not tested.
- For each input the replay checks the model scanner, file derivation, dialect route, existing projected packet and seven secondary position lists. The comparison uses Lean evaluation. The separate [binding regressions](Gap.lean) use kernel proofs and include rejection cases. A matching packet does not establish a grammar derivation or equality of the complete native output.
- Results are **77 matches and 23 no-parse results for Thor**, **6 matches and 10 no-parse results for the Odin subset**. The ten are the same source texts as ten Thor misses. All passed the model scan. No further mismatch appeared among these parsed projections. Selection by file tags and filenames needs separate proofs. These inputs do not exercise file selection. The sample is deliberately biased and gives no language coverage percentage.

| First repair area | Thor misses | Reproducible case names |
| --- | ---: | --- |
| Types, layout and field flags | 13 | `enum-base`, `global-enum`, `soa`, `global-soa`, `simd`, `global-simd`, `packed-record` (explicit alignment), `global-align`, `union`, `global-union`, `by-ptr`, `global-by-ptr`, `global-subtype` |
| Control flow | 5 | `label`, `loop-label`, `fallthrough`, `reverse`, `unroll` |
| Expression operands | 2 | `auto-assert` (`.?`), `directive` (inline call) |
| Binding context | 2 | `global-names` (multiple constant initializers), `inline` (local inline procedure) |
| Checking directives | 1 | `type-assert-flag` |

These are first repair areas, not 23 distinct root causes. For instance, the same `#force_inline` procedure passes at file scope and fails locally. The replay also includes successful contracts, inline callbacks, generic conditions, binding edits, directives and interpolation to detect regressions.

## Where the existing proofs stop

| Area | Reusable result | Remaining universal obligation |
| --- | --- | --- |
| Source bytes and file selection | [scanExact, headersExact, prepareExact](../../../proofs/ThorFrontGrammar.lean#L5228), operator grouping, newline decisions | Connect language-valid bytes, file tags, target selection and both dialects to these relations, including inactive files. The relations reuse lexical predicates and header decisions. Check those definitions against the spec. |
| Expressions and types | [expressionRead](../../../proofs/ThorFrontGrammar.lean#L1980), [typeRead](../../../proofs/ThorFrontGrammar.lean#L3017), operator precedence, tags, interpolation, aggregate and signature constructors | Close the grammar under legal nesting. `Term` uses empty extensions while some readers provide callbacks and complete types. `ValueTerm`, `ElementType`, `ExplicitType`, `Initializer` and `Ty` require different evidence. Some fallbacks still ask what a short reader consumed. |
| Statements and bindings | [commandRead](../../../proofs/ThorFrontGrammar.lean#L4147), [variableRead](../../../proofs/ThorFrontGrammar.lean#L4665), [regionRead](../../../proofs/ThorFrontGrammar.lean#L4715) | Construct the shared derivations from legal syntax in every context. Cover attributes, foreign declarations, procedure forms, assignments, labels and branches. |
| Consumption and resources | [regionBudget and pieceBudget](../../../proofs/ThorFrontGrammar.lean#L5932) transport finite derivations and bound outer counts | Prove consumed prefixes, suffix stability, inner depth, lookahead, case/body boundaries, separators and progress. Core 8.1b proves the interpolation byte bound for the represented local initializers. Extend this argument to other expression contexts. |
| File assembly | [fileFromPieces](../../../proofs/ThorFrontGrammar.lean#L5976) composes successful syntax witnesses | Derive `Entries Piece` from the independent file syntax. [entriesExact](../../../proofs/ThorFrontGrammar.lean#L5458) and `selectionExact` use [LocalRead](../../../proofs/ThorFrontGrammar.lean#L5372), which already assumes success of `topLevel`. That converse cannot supply the missing derivation. |
| Dialect and positions | [fileCommon and sharedFileFromSource](../../../proofs/ThorFrontGrammar.lean#L6100), [positionsExact](../../../proofs/ThorFrontGrammar.lean#L5863) | Derive token gaps, comment groups, edit ownership, source order and placement for every accepted syntax form. The shared-file result assumes the per-declaration restriction and token gaps and derives an empty edit traversal. Thor-only edits still need a construction. |
| Observable output | Tree emission, preorder parent bounds, spans, ordered roles, selected flags and feature payloads | Justify that the projection carries every semantic distinction downstream consumers use. `exportTree` appears on both sides of several results. Successful assembly alone does not establish independently specified spans or roles. |

### A separate projection gap

The original audit found fields in [Info and Output](../../../frontend/main.odin#L15) absent from both [the row comparison](../../../tests/test_translation_frames.py#L44) and [packet extras](../../../tests/test_translation_parser.py#L74). Three concrete examples have consumers.

| Field | Native origin | Example consumer |
| --- | --- | --- |
| `type_assert_check` | Node checking state | [Rust lowering](../../../rust/src/lower.rs#L2824) |
| `by_ptr` | Parameter flags | [Callback lifetime analysis](../../../rust/src/lifetime_pure_callbacks.rs#L66) |
| `subtype_field` | Record field flags | [Record layout analysis](../../../rust/src/recordpadding.rs#L29) |

[Core 1](../translation-boundary.md) added the three non-default fields
and the statement-level partial flag to packet extras. Regression tests
change individual flags and compare native packets with the independent
reader. The affected samples still fail earlier during parsing. The open
work includes deriving these flags from source and proving all projections
faithful, including feature payloads, optional semicolons, migration ranges,
file configuration and the visitor's default `Other` case.

## Recommended closure plan

A week here means one experienced engineer focused on Lean and the parser, including review and regressions. These are **planning ranges**, based on the number of distinct recursive interfaces, the remaining semantic decisions and the demonstrated mismatches. There is no reliable conversion from theorem counts to effort or from these estimates to chat turns. Work is counted once at its principal gate.

| Gate | Work and measurable exit | Engineer-weeks |
| --- | --- | ---: |
| G1. Freeze the target | Define versioned, independent syntax validity, configurations, selection and expected observations for Thor and inherited Odin. Classify every exporter field and unsupported construct. State the final theorem before extending the grammar. | 1–3 |
| G2. Prove one vertical slice | Core 8.1a shares variable rules across contexts, restricts scoped owners and replaces `typedGap` with a constructive derivation. Core 8.1b derives local trees and suffixes from source for the stated operand grammar. Extend the child proofs as G3 closes further forms. | 3–6 |
| G3. Close mutual recursion | One family of syntax judgments for expressions, types, defaults, literals and callbacks, with explicit context parameters. Prove full operand, suffix and delimiter rules for arbitrary nesting. Reuse the short reader only under a proved agreement condition. | 4–9 |
| G4. Fill production differences | Resolve the 23 witnesses by family. Cover every remaining valid alternative and legal modifier in the dispatchers, including untested variants. Use a checked opaque syntax boundary where appropriate. Record a proof or independent exclusion for each alternative. | 4–8 |
| G5. Discharge internal budgets | Generalize the G2 consumption lemma to all mutually recursive readers, including lookahead, interpolation and procedure bodies. Derive actual inner fuel and outer partition bounds from input size and syntax. No higher limits. | 3–7 |
| G6. Close byte and dialect coverage | Derive the preparation, eligibility, continuation and terminator witnesses from the source specification for active and excluded files. Include SDK and generated syntax wherever the production route accepts them. | 3–6 |
| G7. Prove metadata completeness | Prove the position and edit traversal for extended syntax, preservation of roles and all required projection fields. Include nested markers sharing a start byte, comments and byte offsets. | 3–6 |
| G8. Compose and review | Derive the complete partition and unique specified output for each valid file without parser-success premises. Audit dependencies, exclusions and source drift. Replay positive, negative and mutation cases, then run the clean Lean audit. | 2–5 |
| **Total** | **1.6g only** | **23–50** |

The low end assumes existing proofs can be lifted through the shared interfaces. The upper end allows substantial rebuilding of recursive proofs, but is not a ceiling if inherited Odin or the specification expands. Re-estimate after G2. The existing evidence covers parts of these gates. No gate currently establishes its complete universal exit condition.

### How to make the work converge

1. Start with G1 and G2. The first review should show a theorem for a **family** of declarations in a file, with the body, sibling declarations, whitespace and positions allowed to vary. Do not settle for a proof of a particular six-token example. Keep the former counterexample as a positive regression.
2. Reuse one context-indexed binding relation for names, optional type, operator and value list. Supply rules for which contexts permit constants, implicit returns, attributes and scoped cleanup. Keep the production reader unchanged while proving each case against the shared relation. Generalize statement and file wrappers separately.
3. Return a consumed span and a remainder proof with each syntax derivation. Prove progress and stability under allowed suffixes once per combinator, with explicit side conditions for terminators, continuation operators and dangling branches. Do not assume arbitrary suffixes cannot change a parse. Lift the same lemmas through lists and blocks. Use token length plus interpolation byte costs for the depth proof.
4. Use the inventory as a drift alarm. Close a rule only when it is reachable from independent source syntax and can be composed in all permitted contexts. A classifier that labels an input unsupported, a parser-supplied witness or a passing finite corpus cannot prove existence for every valid source.
5. Keep native parser refinement in 1.6i. A certificate can make agreement cheaper to check there, but still requires a proof that production supplies valid evidence on every valid input. Avoid duplicating the native implementation in Lean now.

**Exit theorem in plain English.** For every input and configuration satisfying the independent language and resource specification, selection agrees with the specification. If active, the model consumes the entire file and produces the uniquely specified tree, roles, edits and positions. The premises cannot require successful scanning or parsing by the implementation, a precomputed partition, a correct output packet, or successful edit attachment. A declarative source grammar may supply the syntax of the language, provided that grammar is independently reviewed and does not encode reader success or its budget assumptions.

The title of 1.6g concerns the model. Typed coverage, native implementation refinement, and the final frontend theorem remain in 1.6h–j. This is also distinct from proving the later transformations preserve behavior.

## Reproduce this checkpoint

From the repository root with the ordinary Thor command, matching Odin SDK, Lean and Python 3.11+ available, run

```sh
python3 -B docs/validation/grammar-audit/replay.py > /tmp/thor-grammar-observed.json
diff -u docs/validation/grammar-audit/results.json /tmp/thor-grammar-observed.json
python3 -B docs/validation/grammar-audit/inventory.py > /tmp/thor-grammar-inventory.json
diff -u docs/validation/grammar-audit/inventory.json /tmp/thor-grammar-inventory.json
```

The Mac used Thor 0.41.12, Odin dev-2026-10 (8169255b9) and Lean 4.37.0. The replay builds a fresh parser and temporary proof modules and checks the constructor index against Lean. The ordinary Thor command is a separate installed-toolchain check. Keep the raw results as a dated baseline. When closing a gap, retire its negative witness in favor of a positive proof and update the baseline after review. Do not keep a failure as required behavior.
