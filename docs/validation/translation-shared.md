# Scalar directory builds · What the proof covers

[Roadmap](translation-core.md#813--whole-language-composition) ·
[Assumption inventory](../../tools/translation_assumptions.py) ·
[General proof](../../proofs/ThorFamily.lean) ·
[Full frontend](../../proofs/ThorFamilyFull.lean) ·
[Tests](../../tests/test_translation_shared.py)

**The scalar directory model preserves behavior for every file in the
[integer chain grammar](translation-scalar.md#exact-domain).** The proof
starts with source bytes and ends with the Odin bytes read through the
modeled command. It uses the shared scanner, a specialized projection of
the integer syntax, and the shared dispatch and delivery machinery. There
is a second model that goes through the general frontend packet.
Lean proves that the general frontend parses every admitted integer
chain, selects the right declaration and slot for each read, recovers
the renderer’s source locations and constructs the exact typed graph
and 64-bit result layout. The graph’s references agree in order with
all project lookups for each body. The [mandatory checks](#mandatory-review)
succeed on every admitted chain. Both readers produce the same modeled
build and preserve behavior within the delivery limit. The [native directory handoff](#native-directory-handoff) now
checks this result before invoking Odin. Native availability and
equivalence of every internal Rust operation remain open.

Save a single source as `pilot.thor`. These are the two normalized command
forms and the original [examples](translation-scalar.md#claim).

| File | Command | Permitted calls |
| --- | --- | --- |
| `quad` | `thor build .` | Entry and every 64-bit argument to `quad` |
| `scale` | `thor build . -build-mode:obj -no-entry-point -use-single-module` | Every 64-bit argument to `scale` |

The dot matters. The production compiler declines the direct scalar route
for a directory. Its output includes compile-time guards, a private helper
and imports. The previous file theorem cannot explain those extra bytes.

## Native directory handoff

A successful ordinary build of either scalar shape now has an independent
check immediately before Odin runs. The production parser, resolver,
mandatory checks, dispatcher and publisher still construct the program.
The checker can stop a launch. Its reference bytes are never published.

For each valid input in the two normalized directory forms, the model
specifies one permissible first launch. That launch has exactly the
original project input, the ordered command and one complete Odin file.
The comparison accepts that result and rejects every other candidate.
This holds for every modeled cache history, tracked starting disk and
choice of path digest. The result preserves the public interface and
behavior on every 64-bit argument. The proof does not need a successful
sample build or assume that a candidate is correct.

| Boundary | What Lean checks |
| --- | --- |
| Private names | [Prefix selection](../../proofs/ThorHandoffPrefix.lean) takes the first six digest bytes in lowercase hex. While the prefix occurs in the source, it appends `x_` to the whole prefix. Each extension increases its length. The final prefix is well formed and absent from the input. No uniqueness assumption on SHA-256 is needed. |
| Independent comparison | [The program](../../proofs/ThorHandoffProgram.lean) captures and reprints the entire Thor input using the separate byte cursor. It recognizes exactly the size-bounded grammar. Its output instructions reconstruct every byte of the general model's result, including the sites, builtin qualification, validator and imports. |
| General translation | [Correspondence](../../proofs/ThorHandoffAgreement.lean) connects arbitrary candidate observations to the general frontend proof through `ThorFamilyFull.sameBuild`. The output inventory must agree on all tracked Odin paths. Every successful comparison preserves the candidate unchanged. |
| Driver | [Selection and command checking](../../proofs/ThorHandoffNative.lean) prove that the size, package header and option filters cannot turn off the check in the domain. The first command must match exactly. A retry preserves all its arguments and may append only the backend's serial and single-module switches, at most once each. |
| Physical observations | [File iteration](../../proofs/ThorHandoffFiles.lean) relates the short-circuit checks to independent lists of project and output files. Resolver-loaded SDK declarations and unrelated non-Odin entries are separate. The `directory` theorem starts from the listing of regular sources. It checks the working directory and explicit environment changes on every attempt. Only a configured `ODIN_ROOT` mirror can be normalized away. A duplicate, missing, excluded, misnamed or unreadable required entry cannot pass. |
| Source correspondence | [The Rust printer](../../proofs/ThorHandoffRust.lean) generates the comparison bytes from the same instructions. [The installed-program check](../../proofs/ThorHandoffInstalled.lean) checks the shipped cursor, generated renderer and reviewed directory adapter text. The release audit separately loads the actual invocation through `command.output()` and checks that a failed comparison propagates. |

For example, if a path gives `__thor_0123456789ab_` and a parameter
is named `q__thor_0123456789ab_x_tail`, the initial prefix and its first
extension both occur. The compiler must use `__thor_0123456789ab_x_x_`.
The prior model rejected this legitimate output. The new comparison
derives the prefix from the input path and contents before reading the
output. The standalone reader accepts a well-formed extended salt but
does not on its own establish which salt was required.

**What remains trusted.** The [native adapter](../../rust/src/scalar_directory.rs)
uses the same narrow [Rust and platform contracts](translation-scalar.md#how-the-result-is-obtained)
as the single-file checker. These include source selection in an ordinary
saved project, stable file and directory reads through launch, path and
SDK normalization, correct shared-source labels, the configured Odin
executable and environment, and execution of the reviewed Rust idioms.
The model represents the current directory, its single Thor file,
the managed output and its executable by fixed names. The native check
uses the real names. Additional optimization and assertion profiles are
tested. The two normalized commands above define the theorem's domain.
The SDK must accept the selected paths. For example, Odin build
`8169255b9` rejects an `=` in the output path even for a standalone
Odin program. Spaces alone worked in the native comparison tests.

**Limits.** A successful comparison constrains the observed result of
the entire pipeline. It cannot prove that the upstream Rust compiler
always reaches this point, or that every internal native syntax node,
resolution fact and check equals its Lean counterpart. A premature
diagnostic or a failure to finish is still possible. Exact text equality
also does not prove the semantics of arbitrary Rust code. Programs outside
the grammar continue through ordinary compilation without a verification
claim. The remaining proof work for native operations and availability
belongs to 8.13b and 8.13c.

Regenerate the comparison program with
`python3 tools/check_vet_proof.py --write-handoff`. Review the diff and run the full kernel audit. The
[Lean regressions](../../tests/translation_handoff.lean) and
[driver tests](../../tests/test_translation_driver.py) exercise the two
shapes, colliding names, the size limit, altered source and output, stale
files, SDK inputs, mutated commands and the actual launch site.

## General proof

[`ThorFamily.correct`](../../proofs/ThorFamily.lean) proves
`ThorBoundary.Correct` with only the managed disk and well-formed private
prefix as environment assumptions. Source validity is fixed before any
attempt to compile. It requires a normalized request, the 65,536-byte
limit and membership in the exact grammar. Neither a successful replay
nor a particular compiler output defines this set. The conclusion includes
availability, the interface, permission to call the translated function,
progress, the result for every signed 64-bit input and preservation of
the caller's state.

1. [Lexing](../../proofs/ThorFamilyLex.lean) proves the byte scanner
   yields exactly the expected tokens, positions and automatic semicolons
   for arbitrary permitted names, decimal literals and chain lengths.
   The argument covers both package headers and both file endings.
2. [Binding](../../proofs/ThorFamilyPlan.lean) reads the integer signature
   and immutable declarations. Each new binder must be fresh. The common
   lexical search must find the predecessor's slot, including in the last
   read. The projection numbers slots by introduction order. It derives
   the procedure site from the optional export attribute, and tracks
   `type_of` in the function, parameter and local names. The package name
   does not affect qualification. The size bound implies enough traversal
   steps, including the final return.
3. [Dispatch](../../proofs/ThorFamilyDispatch.lean) uses the actual ordered
   rule table in the model. Block, declaration and integer binary visits
   require three levels of nesting for any number of rows. The argument
   covers each operator, including the decline of string repetition for
   multiplication. A row replaces only the `>` in `:>`. The last read
   receives one `return ` insertion.
4. [Splicing](../../proofs/ThorFamilyApply.lean) proves the result of
   applying the edits to the original bytes. The induction keeps an
   arbitrary unconsumed prefix and source offset. This accounts for
   changing identifier widths and the growth of `fn` to `proc`. Both
   frontend models use [the same assembly](../../proofs/ThorSharedRender.lean).
5. [Delivery](../../proofs/ThorSharedRoute.lean) reads the source image,
   revalidates cache hits and derives the command and published package.
   The output model uses the published file alone to choose the qualified
   or unqualified type query. It then requires exact reconstruction of
   the full file. The chain semantics use the original word arithmetic
   proof. Wrapping at the word boundary is included.

The scalar projection bypasses the multi-purpose parser,
arena serializer, typed graph and mandatory checks of
[`ThorJoinShared.withFile`](../../proofs/ThorJoinShared.lean). In particular,
integer layout comes from the primitive layout query. The parameter and
result site numbers follow the fixed field order of this grammar.

### General parser and syntax tree

The following statements quantify over the entire [scalar domain](translation-scalar.md#exact-domain)
in the Lean model. They take no successful parser run, handpicked syntax
tree or compiler output as input. The 65,536-byte delivery limit is
unnecessary for these syntax results.

1. [Word classification](../../proofs/ThorFamilyWords.lean) and
   [token grouping](../../proofs/ThorFamilyTokens.lean) prove the
   general reader sees the expected names, decimal literals, punctuation,
   line breaks and `->`. The proof handles the contextual word `set`
   and the single letter `f` as identifiers.
2. [Expressions and statements](../../proofs/ThorFamilyBody.lean) and
   [declarations](../../proofs/ThorFamilyParse.lean) give the exact
   nested tree. The parser consumes all tokens, including the export
   attribute or the separate empty entry point. Induction accounts for
   the fuel consumed by every statement and the implicit return.
3. [Documentation attachment](../../proofs/ThorFamilySyntax.lean) leaves
   these comment-free trees intact. [Preorder emission](../../proofs/ThorFamilyRows.lean)
   gives every kind, parent, name, operator, span, role and group. Each
   binding contributes five nodes. Including the implicit return, a
   library has `17 + 5n` nodes and an executable has `21 + 5n`.
4. [Metadata](../../proofs/ThorFamilyMarks.lean) and
   [feature overlays](../../proofs/ThorFamilyWire.lean) yield the full
   packet. The [second scan](../../proofs/ThorFamilyGaps.lean) accounts
   for whitespace and virtual semicolons. [Position recovery](../../proofs/ThorFamilyDetails.lean)
   proves that each immutable edit finds its own separator and declaration
   in the original file. The stored spans remain in source order.
5. [Row validation](../../proofs/ThorFamilyValid.lean) checks every
   parent and extent, including the actual UTF-8 bytes at every identifier.
   [File opening](../../proofs/ThorFamilyReader.lean) derives the semantic
   file in Thor mode, including the independent-file check. Both project
   readers use the same packet and the modeled syntax cache preserves
   the result under its fit and valid-history conditions.
6. The [package scan](../../proofs/ThorFamilyCatalog.lean) discovers
   exactly one active source. Its [separate declaration reader](../../proofs/ThorFamilyDeclarations.lean)
   preserves exactly the expected token payloads. A semicolon inside
   the function cannot end the top-level declaration.

The parser stores the *location* of an integer literal. Changing `0` to
`7` can preserve the entire syntax packet. `ThorFamilyReader.values`
proves that reading every literal span from the opened file returns the
original decimal spellings in order. `ThorFamilyReader.accepted` proves
uniqueness of the packet and the resolver's computed observations for
fixed source bytes. The next proof identifies the meaning of each
observation independently of the resolver’s answer.

The [reader tests](../../tests/translation_family_parser.lean) exercise
both modes, the delivery size boundary, invalid syntax, stale packets,
altered observations and individual row and metadata mutations.
[Native comparisons](../../tests/test_translation_driver.py) project
eight outputs from the Odin frontend into this same packet format.
These provide evidence about the implementation on those inputs.

### General name resolution and binding selection

[`ThorFamilyAnswers.complete`](../../proofs/ThorFamilyAnswers.lean)
takes just the grammar condition. It starts with the directory image,
discovers the source, builds the project index and opens the file
independently. It queries every identifier site in the resulting tree.
For a chain of *n* locals the two readers return the
[predicted sequence](../../proofs/ThorFamilyTargets.lean) of exactly
*2n + 6* answers. Each hit identifies both the declaration and the slot
within it. A project hit adds file index zero. Absences are observable.

| Site | Expected lookup |
| --- | --- |
| Function, parameter or local declaration name | Its own slot |
| Both `int` annotations | No user binding, so the arithmetic reader can use the built-in type |
| First operand read | Parameter |
| Each later operand read | Immediately preceding local |
| Implicit return | Last local |
| Executable’s `main` | Its own slot |
| Library’s `@(export)` marker | File-level function only if its name is exactly `export`, otherwise no binding |

The marker stays an attribute in either case. A parameter or local called
`export` cannot capture it. The expectation uses the function’s source
bytes. The package name does not introduce a lexical binding.

1. [Role links](../../proofs/ThorFamilyRoles.lean) use preorder and
   ancestry to distinguish wrappers that occupy the same byte range.
   [Registration](../../proofs/ThorFamilyBindings.lean) computes the whole
   table. [Distinctness](../../proofs/ThorFamilyUnique.lean) follows from
   the grammar’s freshness requirements.
2. [Visibility](../../proofs/ThorFamilyLookup.lean) and
   [the preceding binding](../../proofs/ThorFamilyRead.lean) connect
   lexical scope, declaration order, spelling and the exact slot.
   [Selection](../../proofs/ThorFamilySelection.lean) recovers all
   arithmetic operands and the final read from the original file.
3. [Project resolution](../../proofs/ThorFamilyProject.lean) accounts
   for active declarations and package fallback. The
   [query order proof](../../proofs/ThorFamilySchedule.lean) predicts the
   entire forward, reverse and alternating lookup sequence. A separate
   corollary requires both reports accepted by the combined checker to
   contain that exact sequence. It makes no claim that a report exists.
4. [Qualification](../../proofs/ThorFamilyShadow.lean) follows the
   binding of `type_of` in the function, parameter or locals.
   [Site alignment](../../proofs/ThorFamilySites.lean) verifies the
   renderer’s offsets, operators and implicit return.

These theorems apply to either file shape at arbitrary chain length.
The [mutation tests](../../tests/translation_family_resolution.lean)
also check what happens outside the grammar when a reference skips a
local, selects itself or refers forward. Failure to match the scalar
chain means the general compiler must handle the source. It does not
imply the program is invalid. The [native checks](../../tests/test_translation_driver.py)
compare file and project lookups on finite cases. General equivalence
to the native Rust resolver remains open.

### General scalar signatures and reachability

For every admitted integer chain, [discovery](../../proofs/ThorFamilyGraph.lean)
derives the world and the complete list of checked procedures from the
source image alone. The executable checks both the scalar function and
the empty `main`, even though `main` never calls it. The library checks
just the exported function. Both graphs have zero calls. Static roots
include every active concrete top-level procedure in this grammar.

| Derived information | What Lean checks |
| --- | --- |
| [Header](../../proofs/ThorFamilyFormals.lean) and [catalog](../../proofs/ThorFamilyWorld.lean) | The function has one required parameter with the written name and one unnamed `int` result. Its procedure key points at `fn`. The executable adds a zero-argument procedure at `proc` with no results. Both have empty substitutions. |
| [Operands](../../proofs/ThorFamilyOperands.lean) and [arithmetic](../../proofs/ThorFamilyArithmetic.lean) | Each operator consumes a decimal literal and the preceding binding, stops at its own separator and yields an `int` with the exact operator and expression span. |
| [Bindings](../../proofs/ThorFamilyLocalTrace.lean) and [body traversal](../../proofs/ThorFamilyTraversal.lean) | The incoming scope supplies the read. Only then does the new immutable binding enter the scope. With `n` locals, `7n + 3` body tokens cover the traversal. It yields `n` binary facts and `2n + 1` links, including the implicit return. |
| [Reachability](../../proofs/ThorFamilyReach.lean) | The work list contains exactly the reachable keys, in source order, once each. Each checked key takes one step and termination takes one. The minimum graph budget is two for a library and three for an executable regardless of chain length. |
| [Body report](../../proofs/ThorFamilyReport.lean) | The predicted report passes `ThorFrontCompose.check`. Each reference site occurs once. Separately, any accepted report for the same image yields the same world and nodes. The body checker permits a reordering of otherwise exact links. |
| [Result table](../../proofs/ThorFamilyGraph.lean) | The computed graph has empty callback effects. The actual table builder returns one eight-byte, eight-aligned, single-cell integer result for the scalar function and no slots for `main`. This is the modeled 64-bit ABI. |

The [regressions](../../tests/translation_family_graph.lean) pin the
byte offsets separately, exercise insufficient graph budgets and change
individual facts, edges, links, roots, substitution lists and layouts.
They also test malformed signature tokens, a gap inside the arrow and
well-formed type changes that conflict with the body.
The [native comparisons](../../tests/test_translation_driver.py) compare the
predicted report with the Rust observer on cold and warm requests and on
rewrites that preserve length and timestamp. The report includes inferred
expression types and references. The proof of the full signature table uses
the Lean implementation. Native comparisons are finite evidence.

### Graph and project agreement

For every admitted file, [the combined proof](../../proofs/ThorFamilyCoherence.lean)
derives agreement from grammar membership alone. The graph records byte
locations. The project resolver selects a file, declaration node and name
slot. The conversion must use the selected name’s start byte. A declaration
and a name may start at the same byte, so comparing the byte positions
alone could miss a wrong selection.

1. [Procedure selection](../../proofs/ThorFamilyProcedures.lean) finds
   exactly one procedure at each graph key. The actual body and type
   edges lead to distinct children. The [ancestry proof](../../proofs/ThorFamilyAncestry.lean)
   excludes later siblings and the [body filter](../../proofs/ThorFamilyBodyFilter.lean)
   rules out nested default procedures for these signatures.
2. [The reference proof](../../proofs/ThorFamilyReferences.lean) follows
   the resolver’s repeated answers for the actual syntax rows. Each
   binding contributes a link to itself and a link to the previous name.
   The first read targets the parameter. The implicit return targets the
   last binding. [The complete scan](../../proofs/ThorFamilyLinks.lean)
   excludes the header, export attribute and following top-level declaration.
   The scalar procedure yields exactly the traversal’s ordered list.
   The empty entry body yields `some []`. A missing body yields `none`.
3. `ThorFamilyCoherence.verified` proves acceptance of the predicted
   reports, exported project data and query schedule. `unique` proves
   that the unified verifier accepts a pair of runs exactly when both
   equal that prediction. This covers both body observations within each
   run and every repeated lookup. The acceptance proof uses the supplied
   image and computes the graph and project from it. It assumes no successful
   report, frontend check, or source-size bound.

[Regression cases](../../tests/translation_family_coherence.lean) separate
unordered agreement in the body checker from ordered agreement in the
unified verifier. They change individual slots, declaration identities,
file numbers and repeated replies, including changes invisible in the byte
projection. [Native checks](../../tests/test_translation_driver.py) compare
the full predicted run against the Rust observer after same-length writes
at a fixed timestamp and check project identity across path aliases.
These runs sample the implementation. The theorem quantifies over the
Lean model for the two scalar file shapes.

### From the original frontend to the same result

[`ThorFamilyPacket.correct`](../../proofs/ThorFamilyPacket.lean) uses the
original `ThorSharedPilot.translate`. Its frontend premise is that
`ThorFamilyPacket.tree lib u` holds for every admitted file within the
size bound. This runs `withFile`, including signature derivation and
mandatory checks. It inspects the unedited file, integer layout, parameter
spelling, qualification, declaration order, binary operators and original
sites. A failed parse or missing signature makes the predicate false.

[`ThorFamilyFrontend.equivalent`](../../proofs/ThorFamilyFrontend.lean)
proves equality of this Boolean and `obligations`, including on failure.
The latter starts with the explicit declaration payloads and unedited
syntax data above. It still evaluates signature and type processing,
the reachable graph, coherence and flow summaries, physical layouts,
mandatory reviews and the renderer’s typed site checks. The proof uses
the original bounds of 80, 32 and 12. `ThorFamilyFrontend.correct`
requires this residual check for every admitted file within the delivery
limit. It concludes correctness of the original shared translation.

[`ThorFamilyResolution.equivalent`](../../proofs/ThorFamilyResolution.lean)
reduces that same predicate further. The remaining check requires
`typed` to succeed, `checked` to return success and the function’s
empty-specialization signature to have one result with eight bytes,
alignment eight and one cell. Missing signatures and other layouts
still fail. No plan, lookup or renderer comparison is an input.
`ThorFamilyResolution.correct` uses this smaller premise for the
original shared translation.

[`ThorFamilyGraph.equivalent`](../../proofs/ThorFamilyGraph.lean)
reduces the original check to just two conditions. The independent
project lookup trace must agree with the body links computed above,
and the mandatory review must succeed. This is equality of the two
Boolean checks, so failure of either condition still prevents success.
`ThorFamilyGraph.correct` requires both conditions for every admitted
file up to 65,536 bytes. The graph proof itself has no file size premise.

[`ThorFamilyCoherence.holds`](../../proofs/ThorFamilyCoherence.lean)
discharges the first condition for every admitted chain. Its `derive`
theorem gives the exact typed result unconditionally within the grammar.
Its `equivalent` theorem reduces the original check to success of
`ThorFamilyFrontend.checked` alone. Both a missing review result and
a review error still fail. `ThorFamilyCoherence.correct` retains that
review premise for every admitted file within the delivery limit.

### Mandatory review

The proof starts with membership in the integer chain grammar. There
is no assumption about the compiler’s verdict or any previously observed
output. For example, a library can declare a parameter named `contract`
and a local named `type_of`. Neither spelling adds an ownership contract.

1. [Role resolution](../../proofs/ThorFamilyReviewRoles.lean) proves that
   resolving spans and sorting roles preserve the absence of a label.
   [Inspection of all rows](../../proofs/ThorFamilyReviewSites.lean) rules
   out assignment destinations and contract fields, including inside
   `@(export)`. The direct write review therefore finds no violation.
2. [Request selection](../../proofs/ThorFamilyRequests.lean) visits the
   complete procedure list and reads the original keyword bytes. In order,
   the requests are the file's write check and the pure-body check for
   the function at row 3 in the executable or 5 in the library. The empty
   `main` starts with `proc` and adds no pure-body check.
3. [Statement coverage](../../proofs/ThorFamilyReviewChain.lean) holds
   for **any** successful scalar arithmetic plan. The actual block's
   immediate children equal the planned declarations, in order, followed
   by the return. Each declaration is immutable and has a binary arithmetic
   initializer with an integer literal and an identifier. A declaration
   initialized by a call anywhere in that block rules out this plan.
   Other ownership checks can still apply.
4. [The body proof](../../proofs/ThorFamilyReviewBody.lean) uses the
   previously proved binding chain, built-in integer result and exact
   source location. The effect projection yields one normal exit with
   no storage operations, outstanding owners or transferred references.
   Its ownership state satisfies the closure condition. Arithmetic
   values are handled separately by the word semantics.
5. [The scan from bytes](../../proofs/ThorFamilyReview.lean) succeeds
   for the entire list. Each requested gate passes the same opened file
   to its continuation. [The full proof](../../proofs/ThorFamilyFull.lean)
   now derives the aligned packet from grammar membership alone.
   `correct` uses the normalized scalar domain and retains only the
   managed output and well-formed private prefix assumptions. In scope,
   each existing Odin output must be tracked. The prefix salt consists
   of twelve lowercase hexadecimal digits followed by zero or more
   `_x` pairs when private names collide.

`sameBuild` gives the exact command and published disk for both readers,
including the generated guards and trailer, for any modeled cache history.
`sameReplay` equates their observation checks on arbitrary bytes and
arguments. Both can reject. `replay_iff` connects a successful observation
to the actual modeled command and readback within the admitted domain.

The [review tests](../../tests/translation_family_mandatory.lean) insert
call initializers before every declaration and the return. The
[delivery tests](../../tests/translation_family_full.lean) change output,
options, prefixes and operators, and separate review from the delivery
cutoff at 65,536 bytes. A mixed arithmetic and slice-allocation body
falls outside this grammar. The Lean reviewer returns unsupported there.
[Native regressions](../../tests/test_translation_semantic.py) check that
an unfreed named allocation in that body receives an ownership error,
including in unchecked release builds.

### Delivery through the general reader

Given those facts, `dispatched` derives the ordered changes for a block
of any admitted length. `agreement` proves that the two readers produce
the same view before assembly, including all three guard sites.
`ThorFamily.bridge` then discharges `matchesFile`. The caller supplies
no edits, output bytes or successful replay. The
[packet tests](../../tests/translation_family.lean) change individual
locations, operators and declarations to check this boundary. No
fallback in a native build consults these proofs.

## Original packet proof

`ThorSharedPilot.correct` instantiates [`ThorBoundary.Correct`](../../proofs/ThorBoundary.lean).
The definition of `examples` fixes the two sources and requests before
translation. For either request the model produces a target, preserves
the interface and accepts every permitted call. Each call has a result
allowed by Thor and preserves caller state. In particular, `scale` computes
`12 * (9 - a)` with word arithmetic. A compiler that rejects either file
fails the statement, even if all its successful outputs are correct.

1. [`ThorSharedRoute.snapshot`](../../proofs/ThorSharedRoute.lean) reads
   the binding, directory and bytes of the single source. The normalized
   target is macOS ARM64. Other answers in the input world are arbitrary.
2. [`withFile`](../../proofs/ThorJoinShared.lean) derives the active file
   and signature table, checks the mandatory rules and opens the parsed
   file. The declaration reader now preserves inherited visibility across
   `@(export)`. The [integer projection](../../proofs/ThorSemanticArithmetic.lean)
   needs a built-in `int` parameter and result. Each immutable declaration
   reads the preceding resolved slot. A different slot with the right type,
   a call or a storage operation cannot use this shortcut in the proof.
3. [`prepare`](../../proofs/ThorSharedRender.lean) consults that table,
   runs ordered nested dispatch with concrete scalar handlers and edits
   the original spans. The return and two guard locations come from the
   tree. `ThorSharedPilot.edits` checks both files by kernel reduction.
   No hypothesis supplies the desired tree, edits or successful rendering.
4. [`inspect`](../../proofs/ThorSharedOutput.lean) recovers the package
   and names from the delivered file and parses the Odin calculation.
   It requires exact reconstruction of every byte, including guard sites,
   qualification of a shadowed `type_of`, the helper and imports.
   `exact` proves both directions. `preserves` transports the scalar
   execution theorem across this reader for any admitted scalar chain.
5. `ordinary` derives the normalized command and the complete managed Odin
   package. It reads the result from the directory in that command. The
   calculation works for every modeled cache slot and history, including
   interruption, eviction and reuse, because a hit revalidates the reads
   of the same program. The result assumes all previous Odin files in
   scope are managed and the generated private prefix uses 12 lowercase
   hexadecimal digits with collision suffixes. File bindings must remain stable and publication
   requires the [ordinary platform conditions](translation-delivery.md).

The shared theorem reuses the direct path's grammar, flag spelling and
integer semantics. Its dependency check rules out the direct translator,
its Rust interpreter and the single-file delivery proof.

## What a successful replay adds

For the entire grammar, `ThorFamily.replay_iff` proves that the scalar
replay accepts exactly the normalized arguments and bytes consumed by
the scalar directory model. For arbitrary inputs, even malformed ones,
`ThorFamilyPacket.replay_factor` proves that the full replay accepts
exactly when the scalar replay accepts and the original frontend and
dispatcher produce the expected plan for the parsed file.

`ThorFamilyPacket.replay_iff` gives both directions for the original
build and replay given the typed tree for **just the file being checked**.
It needs no information about how the parser behaves on any other file.
`ThorSharedPilot.replay_iff` supplies the corresponding result through
the general frontend for the two examples without a tree premise.
For another [admissible scalar file](translation-scalar.md#exact-domain),
`observation` certifies a matching byte pair. `replayed` also requires
the shared calculation to select the expected edits and checks the
argument vector. Neither result guarantees acceptance on an unseen file.
The original `ThorSharedRoute.transfer` requires `matchesFile`.
It is a decidable equality on the derived edits, separate from grammar
membership. It cannot be used to define which Thor programs are valid.

The [native tests](../../tests/test_translation_driver.py) capture the
actual input immediately before running Odin, check the directory route,
validate the project, runtime and output paths, and retain argument order.
The two baseline captures go through Lean kernel reduction. Tests also
change an operand, guard, site, returned value, helper visibility, import,
and command. A cache test changes the source while keeping its original
timestamp. The [model tests](../../tests/translation_shared.lean) exercise
11 chain lengths from 1 through 128 in each mode. They compare the two
readers before assembly, test each shadowing position, vary fuel and
check the byte limit at 65,535, 65,536 and 65,537. Mutations include
overlapping, reordered, missing and misplaced edits. A separate Odin caller
imports the exported package and checks boundary integers. The
assertion-disabled and unchecked variants test the delivered bytes and
behavior. Only the two commands above are in the new correctness theorem.

## Assumption audit

Run [the premise export](translation-correspondence.md#inspect-and-reproduce)
and inspect `assumptions` in its JSON. Each root has a classification
of every outer binder, including implicit arguments and functions. The
corresponding `theorem` row lists the exact types and the project-local
declarations reached through types and bodies. This includes private
helpers. An unused import contributes nothing. A reachable declaration
can occur in an untaken branch, so this is a dependency report, not a
runtime trace. The kernel separately checks permitted axioms.

| Audited root | Residual inputs and scope |
| --- | --- |
| `ThorBoundary.viaCheck` | A sound checker and proof of acceptance for **every** valid request. |
| `ThorScalarDriver.production` | The direct grammar and a word width of at least 32. The fallback is arbitrary. |
| `ThorJoinPilot.ordinaryFile` | Positional filename, binding, read, width and scalar domain. |
| `ThorSharedRoute.transfer` | Admissible size and syntax, matching edit calculation, readable source, managed output and prefix. |
| `ThorFamily.edits` | Grammar membership and byte bound. |
| `ThorFamily.correct` | Normalized scalar domain, managed output and prefix. |
| `ThorFamily.replay_iff` | Grammar membership, size, readable source and prefix. |
| `ThorFamily.transfer` | Grammar membership, size, agreement with the full packet reader, readable source, managed output and prefix. |
| `ThorFamilyWire.parsed` | Grammar membership. The full parser yields the predicted packet. |
| `ThorFamilyReader.total` | Grammar membership and a Thor-mode filename. Includes all literal spellings. |
| `ThorFamilyFrontend.equivalent` | Grammar membership. The original frontend check equals the residual semantic check. |
| `ThorFamilyFrontend.correct` | Managed output, prefix and the residual semantic check for every admitted file within the size limit. |
| `ThorFamilySelection.opened` | Grammar membership. Opens the source and recovers the complete arithmetic plan. |
| `ThorFamilyAnswers.complete` | Grammar membership. File and project agree with every predicted hit and miss. |
| `ThorFamilySchedule.exactTrace` | Grammar membership. Derives the complete repeated query trace. |
| `ThorFamilySchedule.both` | Grammar membership and successful combined verification. Identifies both observed traces. |
| `ThorFamilyResolution.equivalent` | Grammar membership. Reduces the original check to typed derivation, review and result layout. |
| `ThorFamilyResolution.correct` | Managed output, prefix and that reduced check for every admitted file within the size limit. |
| `ThorFamilyReach.budget` | Grammar membership. Exact success or failure at any graph budget. |
| `ThorFamilyReach.reachable` | Grammar membership. Characterizes every possible key. |
| `ThorFamilyGraph.discovered` | Grammar membership. Computes the world and graph from source. |
| `ThorFamilyGraph.accepted` | Grammar membership and an accepted body report. Identifies the world and nodes it produced. |
| `ThorFamilyReport.witnessed` | Grammar membership. Derives an accepted body report independently. |
| `ThorFamilyGraph.derive` | Grammar membership. Typed derivation gives the exact result table if coherent, otherwise fails. |
| `ThorFamilyGraph.equivalent` | Grammar membership. Reduces the original check to coherence and mandatory reviews. |
| `ThorFamilyGraph.correct` | Managed output, prefix and those two checks for every admitted file within the size limit. |
| `ThorFamilyLinks.scalar` | Grammar membership. Reconstructs the traversal’s ordered references from project lookups. |
| `ThorFamilyLinks.empty` | Executable grammar membership. Finds the entry body and proves its link list is empty. |
| `ThorFamilyCoherence.holds` | Grammar membership. The graph and project agree before any report is supplied. |
| `ThorFamilyCoherence.verified` | Grammar membership. Computes the result of unified verification on the predicted pair. |
| `ThorFamilyCoherence.unique` | Grammar membership and two arbitrary observations. Characterizes all accepted pairs. |
| `ThorFamilyCoherence.derive` | Grammar membership. Returns the exact typed result. |
| `ThorFamilyCoherence.equivalent` | Grammar membership. Reduces the original check to mandatory review alone. |
| `ThorFamilyCoherence.correct` | Managed output, prefix and successful mandatory review for every admitted file within the size limit. |
| `ThorFamilyRequests.exactList` | Grammar membership. Computes both mandatory requests in order. |
| `ThorFamilyReviewChain.rejectCall` | A body containing a declaration initialized by a call. Excludes the arithmetic plan. |
| `ThorFamilyReviewBody.immutable` | Grammar membership and a line in the expected plan. Its declaration is locked. |
| `ThorFamilyReviewBody.projected` | Grammar membership. Computes the single normal exit. |
| `ThorFamilyReviewBody.closed` | Grammar membership. The exit satisfies the ownership invariant. |
| `ThorFamilyReview.fromBytes` | Grammar membership. The complete scan succeeds. |
| `ThorFamilyFull.tree` | Grammar membership. The general frontend produces an aligned typed packet. |
| `ThorFamilyFull.matchesPlan` | Grammar membership and size. The assembled plan is exact. |
| `ThorFamilyFull.sameBuild` | Grammar membership, size and readable source. Both builds yield the same command and disk. |
| `ThorFamilyFull.transfer` | Grammar membership, size, readable source, managed output and prefix. |
| `ThorFamilyFull.correct` | Normalized scalar domain, managed output and prefix. |
| `ThorFamilyFull.replay_iff` | Grammar membership, size, readable source and prefix. |
| `ThorHandoffNative.production` and `retries` | Grammar membership, size, readable source and managed output. Arbitrary digest and candidate. |
| `ThorHandoffFiles.launch_iff` | The same premises, with arbitrary input and output listings and command. |
| `ThorHandoffInstalled.unique` | The same premises. Derives the unique acceptable candidate and preservation of behavior. |
| `ThorHandoffInstalled.installedPrograms` | No premises. Equality of the reviewed Rust sources. |
| `ThorFamilyFull.sameReplay` | Arbitrary source, output, prefix, mode and arguments. No premises. |
| `ThorFamilyPacket.correct` | Managed output, prefix and an aligned typed tree from the general frontend for every admitted file. |
| `ThorFamilyPacket.replay_factor` | Arbitrary source, output, prefix, mode and arguments. No premises. |
| `ThorFamilyPacket.replay_iff` | Grammar membership, size, typed tree for this file, readable source and prefix. |
| `ThorSharedPilot.ordinary` | Exact source in the specified directory, managed output and prefix. |
| `ThorSharedPilot.correct` | Normalized two-file domain with one file per request, managed output and prefix. |
| `ThorSharedPilot.observation` | Successful byte comparison. |
| `ThorSharedPilot.replayed` | Successful argument, byte and edit replay, current source and managed output. |
| `ThorSharedPilot.replay_iff` | Exact source and well-formed prefix. Only compares command and readback. |
| `ThorJoinBoundary.composition` | A successful operation, publication, invocation, occurrence, retry and encoding witnesses. |

The last theorem still takes the renderer, writer, validation, runtime and
interpretations of operations as parameters. Its ten proof arguments are
`built` and `start` for success, `nd`, `listing` and `good` for publication,
`member`, `rows` and `mark` for the selected occurrence, `again` for the retry
and `writes` for correct encoding. It does not prove that a valid program
will reach that operation. The directory pilot supplies its own concrete
handlers and whole-file reader using the same underlying components.
It does not instantiate every operation of this generic theorem.

**Definitions also need review.** A directory request fixes the declined
file probe. With these flags and no source policy tags the native policy
check is inactive. The model represents this by status zero. It normalizes
paths and omits the native environment. It treats the exact validator and
imports for built-in integers as having no observable runtime effect.
The calculation uses bounded frontend traversal and a fixed nesting depth.
The proof does not interpret arbitrary Rust, prove the external parser,
execute the imported SDK or prove the platform's filesystem. The
new handoff proof derives the prefix from arbitrary digest bytes. Tests of these
boundaries supply evidence. The universal proof still needs correspondence
between the actual program and the modeled operations.

## Reassessment for 8.13

The [54 requirements](translation-correspondence.md) and 189 open
language obligations answer different questions. The first describe
production dependencies. The second cover the full extent and interactions
of each of 94 rules, plus `index-sequence/representation`. The audit checks
that every open obligation has a route to the requirements. No rule earns
whole-language credit for this pilot.

| Work | Requirements assigned | Next result needed |
| --- | ---: | --- |
| 8.13a | 10 | Classify valid bytes and configurations independently of compiler success. Extend the parser and resolver proofs beyond the scalar grammar. |
| 8.13b | 30 | Establish native correspondence for each operation and its printed effects. Prove composition under nesting, calls, storage and control flow, including divergence. |
| 8.13c | 7 | Derive successful delivery for every valid request and admitted history. Derive mandatory rejection with appropriate diagnostics separately. |
| Other | 7 | Keep one companion obligation, two evidence requirements and four external contracts visible. |
| 8.13d | Cross-check | Derive the universal correctness and rejection statements. Review the resulting dependencies and trust boundary independently. |

**Next checkpoint.** Keep the scalar handoff as an independent reference
when widening coverage. The next native proof needs to show that the
upstream implementation reaches the boundary on every admitted input.
The whole-language theorem stays open.
