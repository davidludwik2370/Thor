# Translation model review

Start with the [language judgments](../language-rules.md#how-to-read-a-program).
A theorem can be correct about its own definition while omitting a behavior
required by the spec. The useful checks are whether the source definition
makes the right distinction, whether the target definition preserves it,
and whether the actual files instantiate those definitions.

The [Core 1 boundary](translation-boundary.md) defines the current typed
claim and identifies the assumptions required to connect these earlier
models to a complete compiler. Its worked example uses six expression
forms. [Core 2](translation-typed.md) gives them independent typed syntax
and interpreters, including calls with infinite behavior.
[Core 3](translation-flow.md) relates typed statements at every control-flow
join, including nested replacements, simultaneous stores, ownership changes
and unwinding across calls. [Core 4](translation-extensions.md) proves
selection, composition and coverage for the listed extension projections.
Other proofs below retain their individual domains.

## Whole-project acceptance

[ThorWhole.sound](../../proofs/ThorWhole.lean) has one premise,
`accepts request emitted evidence family delivered = true`. Its conclusion
is `Correct request delivered`. It hides the producer's proposal and
witnesses. The program in the conclusion is decoded from the separate
observation at the Odin call. The accepted request fixes the original
files, resource observations, target and trusted context.

1. [Delivery](../../proofs/ThorDelivery.lean) checks that source and
   destination identities are unique and the ordered names correspond
   one for one. Inactive and native files must be identical. The observed
   project, environment and byte lists must match the proposal exactly.
   Equality of these lists determines the decoded output. Changing any part
   of that observation invalidates the same successful derivation.
2. The original request selects the family before inspecting the candidate.
   The executable evaluator proposes a name. Kernel reduction rechecks the
   selection, the complete file relation and the evidence for that family.
   A different choice of private names can only be accepted if the supplied
   files match the reconstructed text. Unused hints confer no authority.
3. The linked scalar case checks one root `main`, each active file's
   spelling, typed operands, declaration providers and storage slots.
   Invocations share one provider table. Command equality holds for the
   entry and by induction for any finite list of modeled calls at every
   dispatch depth. This includes repeated calls and intermediate state.
4. Five closed single-file alternatives transfer the existing structured
   control, scalar call graph, live storage, static contract and runtime
   service theorems. They retain their respective observations, such as
   cleanup order, erased annotations and call-frame agreement. They require
   exactly one source, one output and no unaccounted resource. The separate
   compile-time case checks the entry, descendant providers, emitted
   dependency files and fresh versus reusable computations.
5. [The mixed case](../../proofs/ThorPipeline.lean) projects the scalar
   binding into the compile-time reader by replacing a fully recognized
   formatting suffix with a discard. It checks the binder and expression
   boundaries, retains the original input bytes for cache identity, and
   reconstructs the output at the original offsets. An imported invocation
   and its flattened evaluation agree for every argument. The fresh result
   and every replay under the modeled cache policy supply the same
   nonnegative machine integer to the formatter. Its writes agree with
   interpolation for any common integer renderer. The helper declaration
   appears once, the type expression is unevaluated, and capture, imports
   and cleanup must match the derived file.

The [driver](../../tools/translation_whole.py) creates a private package,
enumerates it separately, proves acceptance, rechecks inputs and calls
Odin with explicit collection roots. It checks again after the call.
A saved control index is an additional consistency check. Neither its
digests nor a successful native check can establish the theorem.

**Trust boundary.** Assume faithful filesystem enumeration, stable reads
throughout the invocation, faithful host and SDK selection, ordinary tool
execution, the Lean kernel, the accuracy of the input readers and semantic
models, and the named native, platform and allocation contracts. The
interface inventory is a conservative superset for these readers. Runtime
source pins and SDK tree identities identify implementations. Their
correctness is an assumption. Resource observations distinguish missing
files, file contents and presence-only checks. The theorem does not prove
an arbitrary OS process read those bytes, compile the native implementation
in Lean, validate a physical cache hit or certify a later build.

These are conditional preservation results for the specified observations.
They do not give a single operational semantics for arbitrary Odin, a
general parser proof, unrestricted feature composition or a total producer.
For example, the worker scheduling theorems alone cannot authorize arbitrary
user code containing callbacks and threads. See the [replay instructions](translation-input.md#check-a-whole-project).

## Structured control and infinite execution

The Stage 4 proof has four boundaries.

1. [Resolved values](../../proofs/ThorValues.lean) use ordered cells,
   explicit integer widths, signed interpretation and field operations
   supplied by layout resolution. Byte repetition checks size before
   materialization. Dyadic conversion computes binary16, binary32 and
   binary64 spacing, clamps at the minimum exponent, rounds ties to even
   and tests for overflow after carry. The proof compares two rounding
   algorithms at that shared spacing. Floating powers preserve the width
   and operand bits passed to Odin's math library. Its implementation
   and selection of overloads and layouts remain assumptions.
2. [Expressions](../../proofs/ThorTree.lean) compare direct state passing
   with a continuation that saves each emitted operand before the next.
   `nesting` quantifies over the continuation and the saved switch tag.
   `projection` and `results` prove a forward pass through optional
   registers agrees with separating the last status and filtering the
   payload by position. `capture` and `skip_stores` connect the result to
   the Stage 3 addresses even when several denote the same cell.
3. [Blocks](../../proofs/ThorSteps.lean) share the stated Odin control
   semantics. `structure_preserved` derives equal effectful plans by
   induction, using expression equality under every consuming statement.
   The stack distinguishes a remaining statement, a pending cleanup, a
   saved exit and a loop continuation. Only a matching loop consumes a
   jump. A matching continue runs the post action. A break skips it.
   Native delivery retains the return snapshot. Promoted delivery rereads
   the named slots after unwinding. Slot identities and resource promotion
   are separate obligations. A trap terminates without running pending
   cleanup. An incomplete primitive stops with `limit`.
4. [Structured input](../../proofs/ThorStructured.lean) reconstructs every
   byte of the admitted templates, including the fresh prefix, captured
   names, static type checks, scratch prelude, helpers and imports. The
   [CLI example](translation-input.md#check-structured-control) states
   the exact scope. This is translation validation relative to the
   semantics of those templates and the library contracts. It assumes
   well-typed input, successful compiler checks and the documented
   semantics of inherited Odin operations.

`advance` performs a specified number of transitions. `stable` and
`unique` show that a finished observation cannot change.
`unbounded` equates an infinite stream of actual transitions with the
absence of a terminal observation at **every** natural step count.
`spinning` constructs such a stream for a loop with a continue.
`simulation` preserves all prefixes, the complete final world and signal
if there is one, and existence of an infinite path in both directions.
Thus a timeout cannot prove divergence. This argument treats calls as
atomic outcomes, including incomplete ones. Stage 5 gives the additional argument
for divergence inside the scalar call grammar.

## Specialized calls and recursion

The [scalar call reader](translation-input.md#check-scalar-calls) checks
procedures as open entries. The empty `main` in the example lets the file
compile. The proof checks the declared bodies even if execution from
`main` would never reach them.

1. [Read the source](../../proofs/ThorCallParse.lean). Read all headers
   before resolving calls, so a recursive edge can point forward. Within
   this scope, a declaration's start offset disambiguates it in the fixed
   source file. Retain the operand and whole-call ranges before inserting
   anything. Exclude shadowing, ambiguous bindings and generic operators
   that would require extra generated code.
2. [Build the graph](../../proofs/ThorCalls.lean). Enumerate the two
   admitted integer types and compatible callback bindings, including the
   guarded nil alternative. Substitute through result slots and check the
   body under each key. Select from the declared overload members, keeping
   a unique exact match. A default binds its lifted declaration only when
   the argument is absent. A dependent type reads the selected callback's
   output. No user code runs to obtain it. For example, `outer(a)` and
   `outer(b)` can reach a call at the same byte in `outer` with distinct
   types. `no_reuse` ties ordered evidence to its full caller and selected
   key. `every_edge` and `linked` check both arms and all back edges against
   the graph. They distinguish a missing entry from a checked nil trap.
3. [Relate frames](../../proofs/ThorFrames.lean). The source unfolds an
   expression schedule on entry. The target uses a table built by
   emitting into a continuation. `continuation` is by induction on the
   plan, with no induction hypothesis about the called procedure.
   `selection` derives equality of lookups on every key. `crossing` and
   `restore` preserve the caller's locals, outstanding operands and
   continuation while delivering only the callee's results. The shared
   transition semantics uses signed 64-bit and 32-bit wrapping, evaluation
   in source order and a trap before a nil callback's body. `recursion`
   quantifies over all initial states and all step counts. `diverges`
   constructs a nonterminating self-call with a growing stack. A finite
   graph bounds the different kinds of frames, never their number at runtime.
4. [Bind the bytes](../../proofs/ThorCallInput.lean). The reader rebuilds
   all expected Odin from the original source. All instantiations of one
   body must agree on the replacement text. The checker compares the
   complete file, including edits, default helpers, dependent call wrapper,
   type projections, automatic metadata, validation and imports. The
   proposal can supply fresh reserved suffixes, numeric diagnostic labels
   and the presence of an unused intrinsic import. It cannot supply the
   selected callback, substitute a second type, redirect a helper or
   choose result slots. Numeric diagnostic labels carry no execution
   meaning. Their mapping back to diagnostics is a separate obligation.

**Boundary.** The proof uses a shared contract for the meaning of the
recognized Odin templates, procedure dispatch, pure runtime guard and
type-only intrinsics. It assumes source validity, a fixed path and toolchain,
and sufficient resources. The table is the formal interpretation of those
templates. The proof does not formalize Odin's compiler independently.
The file reader covers generic `proc` and monomorphic scalar `fn` output.
Polymorphic `fn` bindings are tested in the graph. Their storage and
promotion wrappers, arbitrary higher-order values, additional overload
ranking, imported declarations, arbitrary composition with Stage 4 blocks
and ownership-bearing results require further work. The [rule report](translation-coverage.md)
keeps those limits visible.

### Comparing source, resolver and Odin output

The [body tests](../../tests/test_translation_bodies.py) exercise two
overlapping parts of the frontend. The guarantees differ.

**Blocks and arguments.** [The reader](../../proofs/ThorFrontRead.lean)
uses immutable lexical frames. For `x := id(x)` only the initializer
sees the previous `x`. Each binding gets a slot based on its byte
position. Sibling branches inherit the same outer environment. The
reader visits each syntactic call in both arms, in loop conditions and
bodies, and in deferred calls and early returns. That traversal determines
which calls to check. It says nothing about which branch executes or when
a deferred call runs. In the single-file local replay, a named local used
as a call argument must also link to its earlier declaration in Rust.
That catches a wrong shadowed binding even when both types are identical.

[Argument grouping](../../proofs/ThorFrontArguments.lean) preserves the
multiset of supplied argument occurrences and the order of the formal
parameters. An omitted literal default contributes a declaration location
but no caller occurrence or overload score. For a variadic `items: ..$T`
and `xs: []int`, `pack(xs)` infers `T = []int`. Both `pack(..xs)` and
`pack(items=xs)` infer `T = int`. With no elements and no other type
information the planner can still report an open generic result. It
cannot supply the type for a later local use. A plan by itself does
not establish that Odin accepts the program.

**Specialized calls.** [The instance proof](../../proofs/ThorFrontInstances.lean)
uses the scalar grammar described above. A node must have a declaration,
an allowed input, a checked result list and a derivation of its body.
For a dependent callback result the selected callback's return type must
agree. Every finite chain of selected calls from a pure entry stays in
pure nodes. This includes back edges. A checked nil trap has no successor.

[The combined check](../../proofs/ThorFrontSpecialize.lean) compares
executable sites from that graph with production call plans. Direct calls
select a procedure. An indirect call names a formal, so the check also
follows the name supplied at the caller, including forwarded formals.
For each accepted pair, the reconstructed Odin bytes and the observed
calls refer to the same graph. The frame theorem above then applies.
Changing a callback to another of the same type in just one observation
must fail.

**Limits.** The two readers do not yet compose over arbitrary programs.
In particular the block reader does not get the scalar emission theorem.
The native report is an observation of selected resolver queries. It
cannot establish that all Rust parser or resolver paths always compute
those answers. The specialization check covers executable calls in
the admitted bodies. Type-only queries in headers, unrelated substitution
contexts, implicit conversions, general closures, aggregate results and
arbitrary procedure values need separate reasoning. The tests exercise
both permitted type references in lifted defaults and forbidden captures
of an enclosing runtime variable.

### What the combined frontend proof establishes

Given a fixed input image, root directory, compiler flags and a traversal
budget, [ThorFrontCanonical.derive](../../proofs/ThorFrontCanonical.lean)
constructs a candidate result without reading any compiler output. A
candidate includes the ordered input files, projections of parser packets,
scope and role tables, symbol queries and the typed specialization graph.

The `equivalence` theorem is a two-way check. The combined checker accepts
two runs exactly when they are equal and the independent derivation can
produce that result with some budget. The `deterministic` theorem makes
the result independent of which sufficient budget was used. A larger
budget cannot make a different report pass. Failure to derive a report
leaves the input outside this guarantee.

| Question | What the kernel checks |
| --- | --- |
| How many bodies must be visited? | [ThorFrontClosure](../../proofs/ThorFrontClosure.lean) starts with the nongeneric bodies and follows selected calls. For a constructed world, traversal succeeds for some budget exactly when the number of distinct reachable keys is bounded and each such body analyzes successfully. A successful graph of *n* keys can be reproduced in *n* + 1 traversal steps, including the final stop. This bound says nothing about the cost of analyzing each body. |
| Which names are queried? | [ThorFrontProject](../../proofs/ThorFrontProject.lean) enumerates every identifier, polymorphic name and selector in each included file's projected tree. Each has an answer, which can be a miss. The executable catalog can omit a declaration-only intrinsic while the name lookup still finds its declaration in the pinned source file. |
| Does a use have the right target? | [ThorFrontOrigin](../../proofs/ThorFrontOrigin.lean) traces every recorded reference in every reached typed body to an identifier under a body or lifted default. Its observed lookup points to a registered file, declaration and name slot with the stated byte address. Changing both a typed reference and its lookup to the sibling slot in `x,y := pair(n)` fails even when both have type `int`. |
| Can another pass change the result? | [ThorFrontUnified](../../proofs/ThorFrontUnified.lean) checks two typed passes before and after reloading a project. It compares both sets of packet and lookup observations to the same source. It also checks body links reconstructed by walking the projected syntax. |
| How does reuse affect the result? | [ThorFrontHistory](../../proofs/ThorFrontHistory.lean) starts from empty caches and admits arbitrary sequences of reads, tracking changes, worker snapshots, partial answers, resets and input refreshes. For a successfully loaded final image, answers match fresh model queries. A change to the image, root or flags discards the modeled cache. The proof of this property needs no observed run. |

**Scope of observation.** The [test observer](../../rust/examples/frontend_observer.rs)
uses the real project loader. Its `--unified` mode is test-only. It compares
batched and direct name lookups in forward, reverse and alternating order.
The [regressions](../../tests/test_translation_unified.py) include same-width
source replacements, changed configuration, inactive files, callback
defaults, selected imports, result slots and deliberately inconsistent
evidence. The tests check the two native observations for equality before
sharing their representation in the kernel. Ordinary builds do not run Lean.

**Remaining assumptions.** Each layer can decline an input. The derivation
requires a supported image, a nonempty analyzed graph and consistency
between the lexical and typed projections. The observer extracts selected
data from production and issues extra queries. It does not collect a complete
record of all requests made by later passes. The history model uses a fully
loaded image and no pending import requests on completed cold reads.
It does not establish refinement of the native incremental loader, cache
keys, worker events or filesystem. The equivalence theorem neither proves
that a valid source always has a candidate nor that native execution
always produces it. The [release criterion](translation-release.md#1-shared-frontend-verification)
requires both properties.


### Native resolver and cache correspondence

A lookup returns a declaration or a miss. It can also discover a dependency.
For example, the first lookup of a selected import can fail before the
compiler loads that package. Reusing the miss during dependency discovery
would return the same answer but fail to request the package. Even a
successful lookup can depend on a failed lookup earlier in its search.

[ThorFrontMemo](../../proofs/ThorFrontMemo.lean) generates
[the resolver policy](../../rust/src/resolver_policy.rs). Run
`python3 tools/check_vet_proof.py --write-index` to regenerate it. The
kernel checks the rendered file byte for byte. An active query table checks
its own entries first, then the inherited table. A stored negative answer
counts as a hit. The decision to publish is separate from the answer
returned to the current caller. A nested recursion cutoff makes the answer
tentative even when the lookup returned a declaration or a concrete type.

[ThorFrontCache](../../proofs/ThorFrontCache.lean) models a completed cold
query as an answer plus all the import requests it encountered. A valid
entry has that answer. Its requests must already be recorded unless the
cache carries a marker for an unobserved miss. Entering discovery with this
marker clears dependent entries, including inherited ones. A pending request
prevents publication of a completed snapshot even when it has no resolved
package directory. A worker starts with a separate table. Serial resumption
requires the same flags and ordered source views. Each view includes the
identity of the immutable syntax, the shared-native setting, collection roots
and the compiler support collection. Identical bytes parsed twice need not
share node identities. Changes to bindings or evaluated values use separate
invalidation paths.

The table of completed calls is separate. Each plan must qualify for reuse
when the compiler stores it, after checking the arguments. A later miss
does not erase a plan that was already closed. The `retained` theorem
justifies moving a set of such plans into a retry under the same cold
query semantics. A change of namespace still requires an independent
argument that these particular answers remain stable.

The proof covers arbitrary query orders, misses, tracking changes, discarded
tentative answers and inherited entries under these invariants. For the
[expression-file reader](#production-parser-correspondence), the kernel
checks the actual sequence of native binding targets against the sequence
derived from source. Tests ask for every identifier in order, then in reverse
order, then every other identifier. Omitting a row, inventing a target for a
miss or redirecting a repeated hit to another declaration fails the check.

[ThorFrontReuse](../../proofs/ThorFrontReuse.lean) connects the same model
to the closed multi-file graph. A key includes the file, procedure site and
full substitution environment. Every reachable key has an answer matching
a native row, and every accepted row has a reachable key. This includes
recursive edges, callback targets, expression facts and lexical links. The
[tests](../../tests/test_translation_cache.py) check all four combinations
of first and repeated resolution before and after a project reload against
one independently reconstructed graph. They also substitute reports from
different configurations, overlays and same-signature callback targets.

**Boundary.** Outside those checked projections the cold answer remains an
assumption. The proofs do not derive every key, import request, epoch change,
invalidation or worker transition from the Rust implementation. Nor do they
establish that every namespace append preserves every exported answer, that
the filesystem remains unchanged, or that native observations are complete.
A successful comparison of two native runs only establishes agreement on
the observations compared. Universal frontend correspondence still needs
these links and the remaining parser coverage.


### Production parser correspondence

The production [precedence](../../frontend/parser/precedence.odin) and
[semicolon](../../frontend/tokenizer/semicolon.odin) switches are generated
by [ThorFrontParser](../../proofs/ThorFrontParser.lean). Regenerate them
with `python3 tools/check_vet_proof.py --write-parser`. Normal builds
consume the checked-in Odin files. The Lean audit compares both files
byte for byte with the renderer.

**Decisions.** Source spellings and Odin token labels are distinct keys.
Their ranks agree for all 31 operators for every modeled context. Rank zero
means stop. The native loop visits positive ranks only. Lean proves the
rank branches and stop tests implement the specification, including the
Thor dialect, interval permission, header level, membership delimiter,
comprehension filter and line break. The semicolon decision preserves
state across comments and invalid tokens. In Thor, `++` continues a
line as concatenation. The proof compares each keyword's decision with
the byte scanner. Native tests check the SDK spelling table and exercise
both dialects at negative, zero and positive expression levels.
A differential sweep compares the executable reader with production on
625 ordered operator pairs. Separate kernel reductions check whole
expression packets, role spans, binding observations and mutations.

**Source to packet.** [ThorFrontParse](../../proofs/ThorFrontParse.lean)
starts from bytes, with no supplied tree or binding answers. Every
non-semicolon token after joining adjacent operators has its original
spelling at the claimed offset. Whitespace and comments separate the
characters of a would-be operator. Infix continuation has a declarative
relation for a fixed nested reader. Successful iterations are sound,
every finite derivation succeeds with enough iterations, and its result
and unconsumed suffix are unique. This theorem concerns the continuation
loop. The source reader can still return no result for an unsupported
operand or insufficient recursion fuel.

The reader handles selected imports and declarations, aggregate types,
overload groups, polymorphic and variadic parameters, default procedure
literals, multiple and named results, explicit returns and implicit function
tails. Its statement reader includes nested blocks, conditionals, loop
headers, typed iteration, deferred blocks and statement switches. Expressions
include calls, named and spread arguments, selectors, dereferencing, compound
literals, indexing, slicing, powers, fallbacks and interval membership.
The reader also constructs nested procedures, compile-time switches,
switch results, comprehensions, sets, matrix layouts, union variants,
bit fields, type assertions, type switches and foreign declarations.
These are grammar cases. They provide no assumptions about the effects
of an external function.
Leading and trailing comment groups matter because they can contribute
nodes before a later use. The reader constructs the
exporter's preorder rows with byte spans, parents, roles, groups, projected
features, declaration separators and edits. For `c ? a : b` the exporter
visits `a` before `c`. Using lexical child order would change row identities.
Acceptance fixes the projected packet and all observed lexical frames and
binding links uniquely for the input. The [tests](../../tests/test_translation_parser.py)
check real packets and Rust observations, including deliberately altered
rows and edits. This validates syntax and name lookup independently of
whether an expression type-checks.

The package selector interprets the file tags. The independent packet
reader skips the tag lines before scanning. The `sameOffset` theorem
proves they agree on the starting byte for every successfully read header.
For an active file, `ThorFrontOrigin.sharedTokens` exposes the actual
scanner result at that offset and the split into imports and body.
Discovery, the standalone declaration reader and local configuration
conditions now use the packet scanner. The import reader requires plain
unescaped paths and decodes the path as UTF-8. The `afterHeader` and
`continuedSpelling` theorems preserve spelling at absolute byte positions. An unnamed callback parameter contributes an empty name span
at the start of the type. Consuming even one byte for the name could
make it look like a use of an unrelated symbol or split a UTF-8 character.

The [packet scanner](../../proofs/ThorFrontLex.lean) preserves the bytes
of non-semicolon tokens, including escaped, raw, triple-quoted and rune
literals. It counts one Unicode scalar or one escape as a rune. For a
non-ASCII name, `encoded` shows that re-encoding the decoded name
returns the same bytes. `ranges` checks the ordering and bounds of
the [character table](../../proofs/ThorFrontAlphabet.lean), and
`classification` proves that a lookup for a nonzero class succeeds
exactly on a matching interval. `test_identifier_alphabet` compares
these classes against the actual tokenizer over U+0000 through U+10FFFF.
This is a finite comparison with the installed SDK. To review SDK changes,
run `python3 tools/translation_alphabet.py`. Regenerate with `--write`
only after checking the new ranges.

The scanner recognizes base-prefixed and decimal numbers, dotted and
exponent forms, imaginary suffixes and hexadecimal float bit patterns.
`rangeBoundary` and `rangeTail` keep a range operator separate from
neighboring numbers. `fractional` handles arbitrary decimal digit runs on
each side of a dot. `countUnits` proves byte-length fuel suffices for the
scalar and escape count given a derivation of the individual units.
`Rich` describes the steps of the interpolation stack with a fixed suffix.
`fieldsTotal` recovers the field list for an isolated token. `richToken`
proves that a run ending at its first empty stack emits one token and
continues at the exact following byte. These statements still rely on the
local escape and transition rules. They do not establish their equivalence
to all native tokenizer decisions.

`ThorFrontParse.forFile` dispatches by the file extension and forced Odin
mode. The Odin route covers the shared subset. It discards declaration
separators, rejects modeled Thor-only operations and requires empty feature
and edit lists. It can decline valid Odin-only syntax. The tests compare
field tags, variadic markers, struct flags, interpolated string lifetimes,
partial switches, bounds modes and calling conventions. The block convention
defaults to `c`. A procedure type in a foreign block defaults to `foreign`,
even inside another signature. An explicit convention overrides that default
for its own type. Selective imports preserve member names, order and byte
offsets, including the marker position. `odinImports` excludes both selective
and wildcard imports from a successful forced Odin projection.
A parameter declared with `using` can promote direct fields of an unambiguous
file-level struct, including through a pointer. Lookup retains the parameter
slot. `directFirst` proves the ordinary bindings precede these aliases in
the same scope. Chained promotions and general package lookup need more work.

`emitOrdered` proves parent order by mutual induction over trees and lists
of children. `packetOrdered` and `fileOrdered` lift this to source-derived
packets after feature overlays, without assuming a successful resolver
check. `sequenceTotal` composes consuming declarations by induction on the
sequence. `sourceTotal` builds the complete projected packet for that
sequence given a successful byte scan and package header. The general sequence theorem
still needs a successful local read of each declaration.

The [source grammar](../../proofs/ThorFrontGrammar.lean) proves more for a
defined subset. `Lexical` relates byte sequences and tokenizer states to
tokens. `lexicalTotal` proves that each derivation runs successfully, and
`uniqueScan` proves that two derivations cannot disagree on the tokens.
The rules use the byte classifier, literal checks and interpolation
transitions of the model. `ThorInput.packetScan` is a definitional equality.
The assignment, package, range and scalar call readers now use this same
scanner. They still have their own syntax restrictions and operator handling.

#### The inductive file grammar

- `Preamble` consumes any number of complete leading `#+` lines, counting
  bytes through LF, including any CR. `preambleOffset` proves the offset
  agrees with the header reader and stays within the file. `Headers`
  adds a rule for each supported tag and preserves the original bytes,
  absolute ranges, order and multiplicity. `activeSource` checks dialect
  eligibility and the selected packet. `inactiveSource` establishes that
  the frontend skips syntax in an excluded file. Odin still requires a
  valid package header when it reads such a file during a build. The
  filename filter is separate. A directory image with no project name
  cannot resolve project guards and the reader declines that case.
- `scanExact` and `headersExact` cover both directions. A scan from code
  mode succeeds exactly for the corresponding lexical derivation, and a
  completed header read corresponds to an ordered tag derivation.
  `prepareExact` combines these with grouping and line continuation.
  `preparedUnique` fixes the resulting tags and tokens. `prepareRejected`
  characterizes absence of a preparation witness. An inactive file
  has a witness without a token stream.
- `Grouped` requires adjacent punctuation and takes a valid three-byte
  operator in preference to a pair. `Lines` distinguishes inserted
  newlines before a colon from explicit semicolons, including at nonzero
  base offsets. `groupRead` and `lineRead` show that each derivation agrees
  with the reader. `groupedAll` and `linesAll` give the converse for every
  token list. These rules share the operator tables and token definitions.
- `Term` uses separate rules for the first operand, postfix operations
  and infix continuations. It covers ordinary values, parentheses,
  negation, calls with positional and named arguments, selections,
  dereferences, indices, matrix indices, all four slice endpoint forms,
  ordinary binary and ternary operators, `#run` and `#runtime`.
  The rules include membership and interval operands, `or_else`,
  propagation, method calls, type assertions, casts, selected directives,
  literals and comprehensions. `interpolationExact` and
  `interpolationUnique` relate the field scanner to a trace with unique
  spans and format properties. They share the format transition function.
  `CaseTests` and `Arms` derive value switches, comparison labels and
  defaults. `SwitchForm` distinguishes ordinary, partial and compile-time
  cases. `expressionRead` is parameterized by the procedure reader.
  `InlineRoutine` derives a nested body with its own implicit-result mode.
- `Values` and `Sentence` derive result lists, local bindings, assignments,
  discarded calls, control transfers, explicit returns and selected
  implicit `fn` results. A caller must prove a closing brace follows an
  implicit result, possibly after a semicolon. `Commands` and `Members`
  handle nested blocks, `if` and `when` with or without a braced
  `else`, conditional loops and deferred statements. `Iterates` derives
  one or two bindings in a `for … in` header, keeping address operators
  and any parentheses in the correct spans. The first type can be
  bare. An index type must be parenthesized. These are syntax rules.
  The compiler separately restricts explicit value types to numeric
  ranges. `Branches` derives ordinary statement switches outside
  implicit-result mode, with or without a selector. The colon ends an
  empty arm. A nonempty arm ends at its final statement or separator.
  `ForClauses` separates the initializer, test and update, including
  absent clauses and compound updates. Further rules cover `do`, guard
  initializers, chained conditionals, type switches, compile-time
  switches and bounds directives. Header splitting uses the reader's
  token lookahead.
- `Ty` describes bare names, `typeid`, generic parameters with optional
  specialization, pointer and multipointer types, distinct types, fixed
  and dynamic arrays, slices and maps. The mutually recursive rules
  include records, type parameters, unions, enums, variadic arguments
  and callback types. `TypeSuffix` preserves the selector and ordered
  arguments of a qualified type application. Matrix rows and columns
  are distinct operands. Both layout directives retain their own tags.
  Sets, bit sets with or without an underlying type, and bit fields with
  expression widths have separate rules. `Slots` and `Signature` cover
  grouped names, unnamed parameters, typed and inferred defaults,
  single or multiple results and diverging signatures. Inferred defaults
  preserve the field extent and the replacement of `:>` with `:=`.
- `Procedure` joins `Calling`, `Conditions` and `Tagged` with the
  procedure body, prototype marker or bare type. A quoted convention
  belongs to the type. Conditions and tags follow that type's extent.
  `tagsExact` checks repeated flags, bounds conflicts and the implication
  from an optional allocator error to an optional result. Nested bodies
  take their implicit return mode from their own signature.
- `Variable` separates the name group from inferred, annotated and
  uninitialized values. `variableRead` preserves source order, the type
  role, separator positions and the final value's endpoint. A variable
  declared with `:>` replaces only the `>` byte. A scoped `~:=` binding
  requires a local context. `ExplicitType` supports full type witnesses
  for casts and assertions when the short reader misses the closing
  delimiter.
- `Body` covers imports, declarations, prototypes, procedures and
  selected inlining or bounds directives. `Region` adds nested
  multi-declaration `when` and foreign blocks and stacked simple or
  parenthesized attributes, including name/value pairs. Its recursive
  depth is charged to the token budget. The earlier scalar and
  single-entry proofs remain special cases.

#### From a file partition to a packet

`Entries` records which tokens belong to each declaration, in order.
`Terminates` consumes a semicolon when present. If it is absent, the
last two consumed tokens must be `->` and `!`. The test examines the
consumed prefix so the next declaration cannot provide those tokens.
`bareTail` prevents a bare signature from stopping before a body,
prototype marker, tag or `where` clause.

The following results have different premises.

- `selectionExact` decomposes a successful model read and reconstructs
  it from the same evidence. Its `LocalRead` premise calls `topLevel`
  on each remaining input. `entriesExact` makes the declaration count
  explicit. This converse helps localize disagreement to one declaration.
- `fileFromPieces` starts with a byte-bounded source, a preparation
  derivation, a package header, a partition into nonempty pieces with
  finite `Region` derivations, dialect eligibility and position evidence.
  It yields the selected packet and the unprojected tree with positions.
  `regionBudget` transports a declaration derivation to the reader's
  depth, including nested declarations and siblings. `pieceBudget` uses
  consumption to bound the number of declarations. No premise supplies
  a successful declaration or file read. `selectionFromGrammar` also
  handles inactive files and does not require secondary positions.
- `commonExact` equates the exported common-syntax test with `Shared`,
  a recursive restriction on each source tree. It checks node kinds,
  operators, attributes, tags, edits and the source spellings of
  procedure types. A procedure owns its literal signature, so the
  parent accounts for the `fn` spelling exactly once. The proof covers
  arbitrary children, preorder emission, feature sorting, and implicit
  foreign calling conventions. `sharedDocument` proves that attaching
  documentation cannot change the classification. `fileCommon`
  therefore reduces the test to the original declarations individually.
- `sharedFileFromSource` specializes the file proof to those declarations.
  The same scan supplies operator grouping, line handling and positions.
  With no edits, the marker traversal is empty. On the Odin route the
  projection drops separators. The detailed source tree keeps them.
  The proof takes a grammar partition and comment gaps as inputs.

A grammar witness still has to be constructed. Outstanding work includes
every legal nesting of declarations, defaults and expressions, and full
type derivations in all expression contexts. The inner grammar still
has local depth and lookahead premises. The shared subset describes the
model's routing criterion. Whether the model recognizes every valid
native source remains open. Neither agreement on example packets nor
the converse with `LocalRead` discharges these premises.

The executable projection includes diverging procedure types, optional
results, allocator-error results, procedure bounds modes and quoted or raw
calling conventions. It checks literal and field ranges, dynamic format
widths, switch labels, results and statements, and comprehension loop and
spread metadata against the native output. The allocator-error flag also implies the optional
result flag. The reader distinguishes condition directives such as
`where #defined(X)` from trailing procedure tags. These comparisons cover
more syntax than the inductive derivation.

`triviaExact` and `gapsExact` derive comment spans between lexemes.
A nested block comment reduces the remaining byte count. Semicolon
tokens do not advance the cursor into the next lexeme. `markExact`
and `marksExact` characterize the edit fold by first-eligible matches.
Immutable markers use the separator's declaration start, scoped and
automatic markers use the last enclosing declaration or field in preorder,
and parameter markers use the next token. `positionsExact` combines
the judgments for comments, `do` tokens and all five marker lists.
`detailedExact` relates those positions to a file with a known active
header and local declaration reads. The judgments share the comment
delimiter reader, edit classification and token predicates. Showing that
every native packet supplies the right edits and candidates remains
a separate obligation.

For single-file default configuration comparisons, `configured` filters
bindings by enclosing `when` branches before doing lookups. It evaluates
boolean literals and equality or inequality with an unambiguous top-level
decimal `#config` default. It skips inactive descendants. An unknown
condition affecting a binding stops this comparison. `registered` and
`configuredRows` show that every successful comparison used a known
decision for each binding and retained registration order. This is a
separate projection from unconditional `ThorFrontResolve.observe` and
the project catalog. Both single-file paths share the cached frame table.
`matchingFrame` and `matchingSearch` prove that filtering by spelling before
constructing visibility predicates preserves lookup results.

**Boundary.** The generated decision programs have a proved interpretation.
Rendering their primitive comparisons into Odin and native execution are
checked by source equality and differential tests. There is no general
refinement proof for the complete tokenizer, handwritten recursive parser
and JSON exporter. The byte reader restricts identifiers and literals,
accepts a subset of statements and types, and does not reconstruct every
metadata field. A successful replay establishes correspondence for that projection.
It does not show that every valid file yields a replay or that the native
parser always produces that projection.

### Grammar and lexical scope

The compiler needs to answer two separate questions. Does a node open a
scope, and which declarations can an identifier in that scope see?

[ThorFrontSyntax](../../proofs/ThorFrontSyntax.lean) partitions the 84
implementation kinds into ten unconditional openers, two contextual kinds
and 72 kinds that inherit the enclosing frame. The partition has no
duplicates. The generated Rust match must handle every variant. The raw
packet checker rejects unrecognized names even though the runtime can
preserve a future tag's spelling.

- `File`, `Procedure`, `ProcedureType`, `StructType`, `UnionType`, `For`,
  `If`, `Range`, `Switch` and `TypeSwitch` open frames.
- A `Block` inherits the surrounding frame directly under `When`,
  `CompileSwitch` or `ForeignBlock`. Otherwise it opens a frame.
- A `Case` opens a frame unless its grandparent is `CompileSwitch`.

[ThorFrontFrames](../../proofs/ThorFrontFrames.lean) checks the installed
Rust source against the generated text. On a parent-ordered packet its
compressed scope chain equals a walk through the ancestors. The
[context regression](../../tests/test_translation_frames.py) independently
checks the production scope decision for every node, parent and grandparent
combination. The 84³ synthetic contexts include trees a real parser could
never produce. The separate bundled-source test checks actual parser packets.

[ThorFrontResolve](../../proofs/ThorFrontResolve.lean) assigns aggregate
parameters to their nearest signature. A member field outside the parameter
list cannot introduce a local. A generic name has a `PolyType` site at
`$` and a child identifier. The lexical owner of `T` in
`Choice :: union($T: typeid) {T, bool}` is the union, so a use after the
closing brace can resolve to an unrelated package declaration. The
single-file proof assumes a supplied packet, including roles and
activation. It does not derive a unique parse from arbitrary source bytes.

[ThorFrontBodies](../../proofs/ThorFrontBodies.lean) separately reconstructs
typed source fragments in a discovered project. Header initializers run
in a fresh frame. Each sibling body starts from the header frame. A loop
reads the collection, interval endpoints and type annotations before
introducing either iterator. An annotation on a numeric value or a
sequence index has a field label in the packet. A reference iterator
links to the ampersand. A `when` exports only its selected declarations,
although the native query still visits expressions in both branches.

The reader covers typed locals, scalar literal constants, compound updates,
ordinary and three-clause loops, collection and interval loops, `do`,
`else if`, value switches with comparison and interval labels, and nested
deferred blocks. The checker compares lexical binding evidence. It does
not establish that every program is well typed, that a conversion fits,
or that the emitted code evaluates in the right order. Labeled transfers,
arbitrary local declarations, type-switch refinements and arbitrary mixtures
of compile-time and runtime syntax still need work in this typed reader.
Callback origin analysis declines a switch-local break, a nontrivial loop
post effect or a deferred callback effect it cannot represent.


### Typed calls across a discovered project

For `lib.relay(points[i]).x`, checking only the final type would miss a
wrong declaration of `relay`, an incorrect element type or a substitution
that accidentally selected another package's record. The
[composed tests](../../tests/test_translation_composed.py) compare those
intermediate decisions with the native resolver as well.

1. [The catalog](../../proofs/ThorFrontCatalog.lean) starts with the finite
   source image, entry directory and configuration used by package discovery.
   It collects active declarations before checking bodies. An alias continues
   lookup in its defining file. A struct gets the file index and byte offset
   of its `struct` keyword. Two files can declare identical layouts at the
   same byte offset without sharing an identity.
2. [The expression reader](../../proofs/ThorFrontExpr.lean) reconstructs
   local bindings, pointer and field selections, record construction, array
   and slice operations, nested calls and operator trees. The comparison
   covers each modeled operator's kind, spelling, span and intermediate type.
   Each modeled identifier must have exactly one native link at its offset.
   `exactLinks` proves the converse for each reported link. Extra, missing,
   duplicated and redirected links fail the comparison. Both `b ? x : y` and `x if b else y` visit the syntax children in
   the parser's order of `x`, `b`, `y`. Runtime evaluation order is a
   separate obligation.
3. [Dispatch](../../proofs/ThorFrontApply.lean) requires a unique visible
   winner with a concrete result. It checks argument grouping, substitution
   and supported scalar membership constraints. Callee type bindings take
   precedence over inherited bindings. [Body traversal](../../proofs/ThorFrontBodies.lean)
   starts with every active non-generic body, including unused ones. A key
   consists of a procedure location and the sorted substitution environment.
   On success the keys occur exactly once and are exactly those reachable
   by following the modeled calls. This includes recursive edges. Different
   instantiations of one body still need independent checks. The observation
   count supplies fuel, never the initial roots or edges. Too little fuel,
   missing rows and extra rows all prevent acceptance.
4. [Project comparison](../../proofs/ThorFrontCompose.lean) checks the
   discovered file order, activation, rows, plans, argument locations,
   result types and expression facts. `selectedBody` connects each observed
   plan to a declaration parsed from an active file and to a checked row
   with matching procedure and substitutions. Tests repeat queries on
   the same resolver, then reload the project with the same parser cache.
   The test observer stops above 4,096 instances. Exhaustion produces no
   certificate and changes no compiler limit.
5. [The output bridge](../../proofs/ThorFrontJoin.lean) projects a closed
   scalar file from these rows. Injective file renumbering preserves source
   offsets and maps only the selected file to file zero. `sameFile` requires
   the exact source bytes of that active file and the same checked project
   report. It invokes the existing scalar reconstruction and frame theorem.
   The test compares bytes emitted by transpiling the entire directory.
   Changing the selected file, input bytes or output bytes fails the check.
   Rust uses the minimum generated prefix among siblings for lifted
   defaults and the file's own prefix for imports. In this projection a
   separate 12-digit hexadecimal package hint must be no greater than
   the file hint, with one spelling shared by the declaration and every
   inserted argument. Standalone package replay requires equal prefixes.
   The byte proof checks consistency and freshness within the selected
   file. It does not derive the minimum from every sibling's path hash.

### Structural type resolution

**Identity and instantiation.** Struct and simple enum identities include
the declaring file and keyword offset. A transparent alias follows the
declaration in its own package. A `distinct` declaration has a fresh
identity even if the underlying fields are identical. The
[catalog](../../proofs/ThorFrontCatalog.lean) keeps a reference to the
written constructor, such as an imported alias, separately from the
identity used to instantiate its fields. For `Pair(B=bool,A=int)`,
`parameterOrder` proves that arranging arguments retains every actual,
each explicit label agrees with its declaration slot, and unpacking the
representation yields the ordered parameter bindings.
The [field table](../../proofs/ThorFrontStructure.lean) substitutes those
bindings into every member, including nested records and containers.

**Lookup.** A direct field ends a search. Otherwise each promoted field
contributes its reachable paths. Pointers and distinct wrappers are
peeled for this lookup. The inductive `Route` relation has no search
budget. `routes` gives both directions of membership for every completed
search. `unique` and `fieldOrigin` connect single-path selection to the
reported field type, full path, receiver and source span. A missing or
ambiguous name, a cycle that exhausts the search, or an unavailable
layout along an explored route prevents certification. This theorem
does not decide whether Odin accepts the declaration itself.

**Other projections.** For a simple enum selector the reader requires
membership in the declared list. For a fixed array it checks the component
indices and computes the result width. A map index requires a matching
key and yields the value type in single-result context. The native report
separates selector suffixes and named labels from lexical reads.
Changing a component order, enum variant or promoted path can preserve
the output type and still invalidate the report.

**Conversion and dispatch.** The [expression reader](../../proofs/ThorFrontExpr.lean)
checks supported explicit scalar conversions and conversions of records
with equal ordered, instantiated field descriptors. It records the
conversion target, span and child uses. A conversion may change which
enclosing overload is selected. [Shape matching](../../proofs/ThorFrontInfer.lean)
requires matching record identities and parameter labels. For otherwise
equal single-scalar differences in a record pattern, `specific` proves that
the explicit scalar type scores higher than an inferred binder. A tie
cannot certify a unique call. Pattern arguments are paired by declaration
position or explicit label, including labels in nested applications.

**Boundary.** These are conditional frontend theorems over the source
reader and observed native answers. They do not give a total production
parser or resolver proof, layout or numeric conversion semantics, or
correctness of generated Odin. Value-dependent record parameters,
general unions, implicit conversions through embedded records, arbitrary
enum initializers and complete Odin overload ranking remain outside this
fragment.

### Results and callback interfaces in the project reader

**Results.** [Result instantiation](../../proofs/ThorFrontResults.lean) substitutes
types without changing the number, order or labels of the declared outputs.
The observer compares the declaration and the use of a named or multiple
result by position, name and specialized type. A bare return is admitted
only when all results are named or the procedure has no results. Named
outputs are visible as local bindings. A new binding on the left is
introduced after checking all the expressions on the right.

For `a, _, c, d, e := pair(x), y, pair(z)`, each pair contributes two
slots. The discard consumes the second one. Parentheses retain every
slot, and the same flattening applies to explicit returns. The reader
retains one expression trace per call, even when the call contributes
several slots. `slotOrder`, `orderedReturn` and `assignArity` connect
flattening to ordered type compatibility and target count. Arithmetic
and other single-value contexts still require one value. This checks
the shape of a return, without proving that all control paths return.

**Callbacks and lifted defaults.** [A callback interface](../../proofs/ThorFrontCallable.lean)
records the signature site, callable kind, positional input types and
ordered result slots. Inputs may be grouped or unnamed. Signatures can
take no arguments or return no results. `operands` checks arity and
compatibility by position. `indirectPlan` links the call to the lexical
binding, substitutions, interface declaration and ordered argument sites.
Result facts retain labels from the statically known interface. Candidate
filtering uses kind, arities and the first input. After selection the
reader compares *all* specialized input and result types, so a signature
like `proc(T,U)->(T,U)` can use two independently inferred types.
Overloads still tied after filtering are outside this reader.

A callback parameter can itself take callbacks. `layout` represents each
nested interface by the path of its input positions. For example, in
`proc(int,proc(int,proc(bool)->int)->int)->int` the innermost callback
has path `[1,1]`. Substitution visits every layer. `child` checks that the
specialized interface includes each supplied child at its own position.
A terminal positional variadic input accepts zero or more individual
elements or one spread slice. `allPositions` proves that flattening the
argument groups recovers exactly the original sequence of argument sites.
`spreadOnly` rules out mixing a spread with ordinary elements of that pack.

For `cb := plus; cb = minus; x := cb(n)`, the native plan still names
the signature introduced by `plus`. `callbackWrite` requires a writable
binding and `replacement` preserves the distinction between `fn` and
`proc` and every input and result type. Argument and result names are
not part of assignment compatibility. Checking every write against the
same interface works across branches and loops.

**Possible targets.** [The flow analysis](../../proofs/ThorFrontFlow.lean)
separately records `minus` at that call. If the assignment occurs in only
one branch, either target may run. A local slot uses its declaration file
and byte offset. A write replaces the old slot while earlier observations
remain recorded. All operands of a swap read the same pre-state. A loop
joins entry with the normal and continue paths. A break exits one loop,
and a return exits the procedure. `closed` checks that the invariant
contains the entry state and is preserved by another iteration. Running
out of iterations without this check yields no certificate. The proof
covers arbitrary finite iteration counts when the check succeeds.

[The call path reader](../../proofs/ThorFrontTargets.lean) starts with
`ThorFrontCompose.check` on the source image and native report. Entry
callback parameters are symbolic. On a selected call edge, each formal
uses the caller's observed values at the corresponding parameter index,
after named argument matching and insertion of defaults. Following
`probe → relay → apply` can therefore recover the value of a reassigned
callback passed through another callback. A procedure assigned to a
variable keeps its own site, even across files.

`projected` links the initial frame to a checked native row. For a successful
projection along a specified finite chain, every completed path in the
projected statement semantics contributes only origins in the reported
set. This is an upper bound. Branches can be infeasible, and joining paths
can lose correlations between arguments. It does not prove that every
native execution has been projected. Unresolved parameters stay symbolic.
Deferred calls with recorded flow are outside this analysis. They can
still have a valid static signature plan.

A lifted callback default inherits type substitutions. Its fresh value
scope contains only its own parameters and named results. The reader checks
its body even if a caller overrides the default. A trailing type default
such as `$R: typeid = ti.result_type_of(f(x,b))` requires the intrinsic
import, an earlier callback with one result and compatible earlier operands
in order. A query can compose fixed-arity callbacks as in
`ti.result_type_of(g(f(x)))`. Checking the inner result type adds no
runtime call. The paired emission check also covers a restricted `R = int`
projection in the scalar reader.

**Constant defaults.** The [constant evaluator](../../proofs/ThorFrontConstant.lean)
handles signed 64-bit integer calculations with decimal literals, parentheses,
unary `+`, `-`, `!`, binary `+`, `-`, `*`, `/`, `%`, comparisons and Boolean
operators. Division truncates toward zero. Remainder follows the dividend.
Both operands must be evaluable. The reader declines division by zero,
out-of-range intermediate results and unsupported conversions. For
`proc($N:int, x:int=1+2*N)`, a call supplying `3` for `N` yields a default
of `7`. `reportedDefaults` connects the value and byte span to the native
report for each reached specialization. The call plan separately checks
whether the caller used that default or supplied an argument.

This check concerns frontend resolution. Odin `dev-2026-10:8169255b9`
rejected `x:int=(N+1)*3` after `$N:int` as a nonconstant default and
accepted `x:int=(1+N)*3`. Both spellings passed Thor's resolver and
the former reproduced in standalone Odin. See
`test_reassigned_dependent_default`. The test checks resolution for
both spellings and runs the latter in all three build modes.

**Constraints.** [Type predicates](../../proofs/ThorFrontWhere.lean)
support `in`, `not_in`, `==`, `!=`, negation, parentheses, conjunction
and disjunction. Conjunction binds more tightly than disjunction.
Comparison resolves aliases and substitutions, normalizes scalar aliases
and retains nominal struct identity. An unresolved operand cannot
establish a negative predicate. Scalar actuals for required `$N:int`
and `$B:bool` parameters are read from the caller after argument matching.
For example, `relay(3)` binding `$M` and calling `add(M+1)` binds `$N`
to 4, so the default `x:int=1+N` evaluates to 5. Only declared value
parameters of the current procedure are visible. Each resolved reference
must point to its original binder. A shadowing local or a substitution
inherited from a different procedure cannot supply a constant by name.
Predicates such as `T in [int,i32] && N>0 && N<=4` combine
type and value checks. A selected specialization must satisfy
its modeled constraint. This is separate from proving that every
constraint used to rank arbitrary overload sets is supported.

**Boundary.** These results concern successful checks over the admitted
grammar. General closures, exact dynamic target identity, named indirect
arguments, callback-valued results, higher-order or variadic lifted
defaults, general polymorphic inference, calls in ordinary value defaults
and some result-producing operators remain open. The output theorem still
applies only to files in the intersection with the closed scalar reader.
Aggregate layout and behavior in emitted Odin remain open. The native
tests give evidence for concrete executions. They do not prove universal
correspondence of the production parser, resolver or caches.

## Storage across calls

Stage 6 asks whether two executions preserve the same **live** storage.
Machine addresses and private scratch bookkeeping can differ. A generation
identifies a single lifetime even when an allocator reuses an address.

1. [Live storage](../../proofs/ThorLive.lean) relates each source ticket
   to a target ticket by an injection with a partial inverse. The target
   heap is the exact image of visible source blocks. Offsets, lengths,
   contents, allocator identity and permissions agree. A projection
   cannot acquire whole-owner authority, even over the full range.
   `permitted` derives bounds and write permission from a successful lookup.
   `written` covers two differently based views of the same element.
   An in-place extension keeps existing views. Replacement retires the
   old generation. Header length by itself needs no live element.
2. [Handoff](../../proofs/ThorHandoff.lean) takes a private scratch heap,
   the named-owner ledger and the final tree of result occurrences after
   user defers. Every named allocation still live must occur in the tree,
   and every occurrence must be a live, whole owner. The model gives each
   occurrence a fresh destination ticket. Only the first compatible
   occurrence may detach nonempty storage. Repeated occurrences are
   independent even if they came from the same scratch block. Unnamed
   scratch storage outside the tree disappears with the private heap.
   `present` and `unchanged` show exactly what publication writes and
   which caller generations it preserves, assuming the frontier is fresh.
3. [Calls and execution](../../proofs/ThorLifetime.lean) pair the Stage 5
   scalar frame transition with this storage relation. `enter` gives a
   read-only payload. `resume` describes every published occurrence beside
   the restored continuation. For a flat borrowed slice, the source
   specifies one independent copy. The target runs scratch handoff through
   any finite chain of forwarding wrappers. `roundtrip` proves the input
   survives, the result has the right contents and a different ticket,
   and releasing it restores the caller's entire heap. `simulate` covers
   any admitted list of operations. The model shares resolved slot names
   and access rules, and applies translated writes to separately named
   storage. Invalid access is a failed check. It proves no recovery or
   native trap behavior for an invalid program.
4. [Unwinding](../../proofs/ThorUnwind.lean) compares the reverse order of
   registrations in the executed source prefix against the target's
   pending stack. Each registration captures the allocator and slot,
   then reads the final header at cleanup. `no_remainder` derives heap
   emptiness on both sides from the finite ticket check and its frontier
   invariant. `rollback` proves that the reverse-order cleanup of an
   explicitly recoverable failed prefix restores the old heap, checking
   live tickets and allocator identity. A fatal allocation trap publishes
   no result and carries no unwind guarantee. Scratch allocation failure
   can be fatal.
5. [Byte replay](../../proofs/ThorOwnerInput.lean) binds the original
   source, resolved command list, expected edits and output equality to
   the execution theorem. The only proposed values are a reserved nonce,
   distinct allocator suffixes and inert diagnostic labels. The source
   determines each binding, view, call argument and result slot. The
   [accepted forms](translation-input.md#check-storage-across-calls) have
   executable mutation tests, including changed operands with the same
   type and freshly extracted hints.

**Boundary.** Assume valid Thor, the recognized Odin templates, ordinary
allocator contracts, the pure runtime, deep result traversal, the formatter
and the scoped cleanup helpers. The heap describes logical elements and
their ownership, excluding object layout, arbitrary raw pointers, the
runtime's bookkeeping structures and external effects. Nested trees,
failure prefixes, generation changes and retained or skipped formatting
arguments have model proofs. Their general extraction from arbitrary
programs remains open. Forwarding here is a finite chain of single-result
calls. The scalar stack and heap results do not yet give a general joint
interpreter for recursive programs with arbitrary storage. Generic
specialization of scoped clones has compiler regression tests. General
polymorphic wrapper bytes and the correctness of static rejection need
separate evidence.

## Relating two executions

`ThorSemantics.Agree` allows differences in private scalar slots. It requires
the same trace, heap identities, cell contents, saved slice spans and values
of visible locals. Equal cells can support views of different lengths, base
offsets or permissions, so all three saved fields matter. This relation is
deliberately stronger than equivalence up to heap renaming.

`ThorTranslation.validated_sim` permits different operand implementations
that preserve this relation. The site checker instantiates it for intervals,
comparison selection, indexed places and reads, and slices. `composed_sim`
lifts it through a branch and cleanup. `sim_loop` preserves each observation
depth for related tests, bodies and post actions. These results still require
proof of the operand relation. The old equality theorem for identical inputs
remains available.

## Distinctions checked before composition

| Language rules | Check against the Lean definition | Limit or action |
| --- | --- | --- |
| `eval-order`, `eval-choice` | [ThorLower](../../proofs/ThorLower.lean) records short-circuit probes. [ThorSemantics](../../proofs/ThorSemantics.lean) threads the successor state through each reached action. | A resolved type query has no runtime action. A probe represents an observation only if the reader included it. |
| `eval-exit`, `eval-defer`, `eval-trap` | Registrations wrap only the remaining scope. Fallthrough, return and matching jumps unwind. A trap ends the trace. Native return operands are captured before cleanup. Promoted slots are read afterward. | A limit is an incomplete observation. The [shared core](../../proofs/ThorCore.lean) proves uniqueness of completed loop observations. It makes no inference about divergence from finite runs. |
| `storage-generation`, `storage-access`, `index-sequence`, `index-view` | A slice captures its header, extent and permissions. A later access uses current cells. [ThorTranslation](../../proofs/ThorTranslation.lean) widens and normalizes once. An index equal to length fails, while a high endpoint can equal length. | Only checked native subscripts in this model. Unchecked builds, capacity-based slicing and migrated indexing require their own premises. |
| `expr-array`, `expr-membership`, `expr-struct`, `expr-power`, `expr-repeat`, `expr-concat`, `loop-typed` | [ThorExpr](../../proofs/ThorExpr.lean) models ordered operands and mathematical results or machine bits. Signed comparison needs a signed interpretation of those bits. Typed indices check each reached index before conversion. | Type and layout selection remain premises. The shared core supplies signed interpretation and typed, padding-free product updates. The algebraic lemmas assume well-shaped values, successful allocation and the stated widths. |
| `expr-extrema` | A missing optional value used to be encoded as an empty list. That obscured the zero returned alongside false and did not distinguish array and slice results. | The operation carries the spread kind. Slice results are two cells, including [0,0] for an empty slice and [0,1] for a present zero. A nonempty array returns one scalar. Empty fixed expansion is rejected. |
| `switch-compare`, `switch-result`, `switch-skip`, `fn-tail`, `optional-list`, `optional-panic`, `collection-build` | [ThorControl](../../proofs/ThorControl.lean) checks first match, skipped assignment, lazy defaults, filtering and reached defers. The whole-program grammar additionally connects literal arms to the final returned value. | An optional attempt abstracts the status encoding. The scalar model has no general proof of struct-valued switches, user-defined iterators or diagnostic locations. |
| `fn-input`, `fn-result`, `fn-named`, `storage-clean` | [ThorStorage](../../proofs/ThorStorage.lean) releases the final owner under the same live-generation premise as vet. Clone previously addressed the whole backing block. | Clone now reads precisely the captured subview and copies it to a fresh generation. Tree reconstruction assumes independent successful allocations. The model does not justify detachment of an arbitrary alias or copying a cycle. |
| `names-scope`, `binding-immutable`, `binding-slice`, `call-default`, `call-type`, `call-query` | [ThorResolve](../../proofs/ThorResolve.lean) erases aliases, admits a unique exact match, resolves defaults and erases permissions only on admitted sources. | Declaration resolution, general overload ranking and a complete write set are prior obligations. The program proof checks distinct names and all their uses in its grammar. |
| `fn-callback` | Previously the model passed a computation to the callback, allowing the callback to repeat or skip it. The generated guard receives the callback value and the invocation supplies a scalar. | The nil guard traps before dispatch. With a target, the argument is evaluated once. Its successor world and scalar are passed to the target. General callback graphs still require separate coverage evidence. |
| `phase-policy`, `phase-run`, `phase-switch` | [ThorPhase](../../proofs/ThorPhase.lean) distinguishes required work, optional folding, runtime barriers and failed evaluation. In the classifier the folded value is recomputed in Lean and the original call appears only as a type witness. | Cache substitution assumes complete keys and valid entries. Helper eligibility, dependency discovery, actual hashing and the runtime allocator are outside this result. |

The [source](../../proofs/ThorSource.lean), [binding](../../proofs/ThorBindings.lean),
[type](../../proofs/ThorTypes.lean), [loop](../../proofs/ThorRepeat.lean)
and [effect](../../proofs/ThorEffects.lean) certificates for vet and checked
functions have different admission grammars. Their safety judgments do not
by themselves establish output equivalence. In particular a verified
allocation history cannot justify a changed comparison or printed result.

## Whole-program proof boundary

The [program checker](../language-rules.md#checking-a-complete-program)
uses two concrete syntax grammars in [ThorProgram](../../proofs/ThorProgram.lean).
A derivation specifies names, thresholds, arm results, a default, an input
and its use. The source grammar renders the original comparison switch.
The Odin grammar requires a captured selector, explicit comparisons and
returns, support declarations and either an invocation or a typed literal.
Only the complete normalized streams can discharge both equalities.

The [accounting proof](../../proofs/ThorAccounting.lean) covers positions
in each stream. It cannot establish the correctness of the scanner itself.
The proof of behavior is a separate obligation. It compares two definitions
of selection, checks the caller sees the correct returned integer, and
relates the entries for every assertion policy and common print action.
Ordered syntax matters even if one particular input cannot reach an arm.

Review changes with the [native and mutation tests](../../tests/test_translation_program.py),
the [kernel examples](../../tests/fixtures/program/core.lean) and
`python3 tools/check_vet_proof.py`. A negative test must demonstrate the
specific rejection. A timeout, malformed Lean statement or failed build
cannot count as evidence that an incorrect translation was rejected.

## Project proof boundary

The [driver](../../tools/translation_project.py) proposes a bundle for a
single mode. It compares independently selected files to the frontend
inventory, checks the source, generates fresh Odin and checks the output
tree. The [reader](../../tools/translation_flow.py) uses source syntax for
the plan. Node indices supply type-check sites. Private reconstruction
suffixes and an optional metadata import come from fresh compiler output.
A candidate cannot replace these inputs. Generated support declarations
and all ordinary statements must match their positions. Kernel reduction
checks both streams and the link conditions. The preliminary printed
ledger exists for human diagnostics.

| Stage | Established in the model | What still needs an assumption or a different proof |
| --- | --- | --- |
| 8.4 [Control flow](../../proofs/ThorFlow.lean) | Boolean short circuiting around a three-call interval, nested branches, labeled loop exits, comparison classifiers, native named-result snapshots, reached defers, panic and early returns. Equal observations at every loop depth include incomplete traces. | Inherited actions interpret range iteration, resolved labels, variables and ordinary arithmetic. Finite exhaustion cannot decide termination. |
| 8.5 [Calls](../../proofs/ThorLink.lean) | Exact unary overload selection commutes with alias erasure, including generic parameter substitution. An explicit or default argument precedes the call. Checked callbacks trap on nil and otherwise evaluate their argument once. Recursive call tables agree at every depth. A dependent-result helper has exact unevaluated type witnesses and one runtime argument. | Lexical bindings, overload candidates, actual specialization keys, frame management and native type-query results come from a common resolver. The generic call theorem does not reconstruct candidates from arbitrary text. |
| 8.6 [Ownership](../../proofs/ThorHeap.lean) | Integer slice and dynamic buffer operations include nested views with saved offsets and lengths, header handoff with source clearing, append with or without relocation, final-slot cleanup, a promoted clone and a single formatted scalar. A cleared scoped slot does nothing. A stale bound slot still incurs a release check. | Requires successful allocation, private scratch state, correct helper behavior, resolved slots and a common relocation choice. A source safety result must concern the modeled states and operations. There is no general bridge from an arbitrary vet verdict or from native allocator code. |
| 8.7 [Evaluation](../../proofs/ThorEval.lean) | Recompute nested closed integer calls, literal equality switches and sequentially initialized owned integer rows. Check the mode and barriers. Each admitted scalar intermediate fits a signed integer at least 32 bits wide. A valid cache entry must also agree on the input tree, target width and recomputed value. | Applies to the small arithmetic grammar including square, add a literal and multiply by a literal. Actual cache keys, scheduling, allocation failures and arbitrary machine layout are outside the theorem. |
| 8.8 [Project](../../proofs/ThorLink.lean) | Per-file source and destination coverage, one executable entry, package-qualified uniqueness, direct imports and equal resolved call tables. Properties of the source outcome and state transfer to the target for each input world. | Host file selection, the scanner, the proposal's interpretation of inherited syntax, pinned support, common external behavior and the native backend are trusted. No claim about inactive configurations, arbitrary package graphs or backend machine code. |

The [independent observations](../../tests/fixtures/composition/model.lean)
fix expected traces, results and heap states, including a skipped branch,
a trap, growth with and without movement, nil dispatch and a stale cache
value. The [composition tests](../../tests/test_translation_composition.py)
also perturb actual emitted tokens and project membership. Each negative
case requires a kernel proof of rejection. Native checks repeat with
assertions disabled and with unchecked optimization. The formal host check
itself uses the default checked configuration.

### Library calls in project replay

[ThorLibrary](../../proofs/ThorLibrary.lean) gives the project grammar a
small set of library interfaces. The source reader proposes a form using
source tokens and the compiler's site IDs. Lean constructs both token
streams, including private aliases, type witnesses, helper bodies and
source locations. The correspondence is conditional on a well-typed input
and the host's lexical and type environments.

| Form | What the check establishes | What is assumed |
| --- | --- | --- |
| Selected, blank and wildcard imports | Resolve each modeled unqualified call through the file's export list and the emitted qualifier through its ordinal among exposing imports. Require one matching owner. A modeled `sorted` call also has to supply the default comparator from the checked package. | The reviewed subsets of `core:fmt`, `core:math`, `core:strings` and `thor:basic` exports, lexical shadowing, default helper identity and behavior of the actual library. |
| Multi-result `or_else` | Evaluate the call once, preserve the kept positions, and visit only the non-discarded defaults on failure, in order. Propagate a trap before later effects. | A shared decoder for the status, slot values and final binding or return. |
| Fixed array and checked slice high endpoint | Recover the fixed length and first-element type expression. Evaluate literals in order. For a named endpoint in a supported output call, save the header before reading the endpoint and compare checked projections, including negative indices. | Portable integer literals, effect-free prefix arguments and an unevaluated type witness. The output operation consumes the projected view. |
| Scoped result and comprehension | Compare a reached cleanup with its explicit defer. For a literal half-open integer range, compare an ordered arithmetic map with a builder and its final allocation. | The producer, allocator, clone and dynamic buffer primitives. The model observes the finished slice and abstracts builder capacity. |
| Owned f-string | Match the helper, captures, field writes, buffer cleanup and final owned text. Compare field evaluation order and the stored result for plain names, constants and supported string conversions. | Formatting each value with default options. Arbitrary field expressions and format specifications require further rules. |
| Caller locations and allocation policy | Match the location argument for a supported file read or clone. Account for removal of the allocation policy marker while preserving the body. | Path and position extraction, the SDK layout, native I/O and the compiler's allocation policy check. |

For translated library dependencies the reader checks the source digests
in [the project driver](../../tools/translation_project.py), checks the emitted
file inventory and requires byte identity for the type-query shim. The other
generated library bodies remain trusted. Their output hashes in the report
identify the run. A candidate cannot replace them. Native SDK implementations
and the Odin backend remain outside the theorem. An unfamiliar validator
layout cannot receive the reviewed validator's proof.

[Executable examples](../../tests/fixtures/composition/library.lean) check
independent expected observations. The [project tests](../../tests/test_translation_library.py)
also alter emitted calls, bounds, ownership operations and helper bodies
while holding the source fixed. The negative checks ask the kernel to prove
that the resulting project fails the link predicate. The native runs compare
output in checked, assertion-disabled and unchecked builds. The full
`publish` proof fixture uses the reviewed macOS validator. A smaller portable
fixture checks file-read locations and formatting without that validator.

## Source accounting

[ThorSyntax](../../proofs/ThorSyntax.lean) checks a byte partition, binary
precedence edges and build groups. For every accepted partition, concatenating
the pieces reconstructs the original bytes and each offset below the original
length lies in exactly one piece. The width of an identifier in bytes can
differ from its display width. The tests include a real partition with a
Unicode name and reject a shifted start, missing bytes, duplicate bytes and a
changed input. The proof assumes a fixed byte snapshot and the proposed
classification. It does not prove the tokenizer or frontend correct.

The [structural pass](../../tools/translation_structure.py) checks the
frontend proposal against a [separate scanner](../../tools/translation_lex.py).
It walks application packages, including relative imports and native files,
and lists dependencies on collections separately. It checks file selection,
parentage, role references, concrete identifier spellings, delimiters,
declaration separators and operator grouping. The partition digest records
each token's start, end, class and owning node index, with −1 for trivia.
Synthetic nodes such as comprehension bodies can have overlapping ranges.
The most specific node owns an overlapping token, with later tree entries
breaking ties. Unnamed procedure results have no identifier spelling.
The report is evidence from an executable check. Kernel replay of sample
partitions tests the correspondence to the formal definition. A structural
report by itself certifies neither every parse choice nor an Odin translation.

A change to token boundaries can change program behavior. In particular,
`p^=x` dereferences `p` and assigns to it. An uninitialized declaration
ending in `---` gets a statement boundary at the newline. A power chain
associates right, including when a following operand is a prefix expression.
Membership accepts a bare interval on its right. Grouped operands start a
fresh expression. The source and destination ledgers must preserve these
distinctions even when their spelling differs.

## Separate checks on a linked project

Run `thor verify-translation . --json` in a project. A successful
`ThorLink.project` report states that the two complete token ledgers match
the proposed model under its assumptions. Read the following fields
independently.

| Field | Positive evidence | Remaining premise |
| --- | --- | --- |
| `resolution` | [The paired reader](../../tools/translation_pair.py) constructs scopes separately on each side, then checks the ordered references, mentioned local types and exact calls. The kernel checks the proposed scope searches and type and call comparisons. | The frontend, scope proposals, primitive type layouts, available overloads and external signatures are trusted. A pending projection leaves shared resolution as a premise of the linked proof. |
| `buffer_safety` | [ThorSafety](../../proofs/ThorSafety.lean) checks the same main body as the link proof. From an empty heap the admitted program completes with no live modeled generations for every choice of append relocation. | Distinct bindings, integer buffers, successful allocation, checked accesses, nonretaining output, literal guards and void returns with scoped cleanup. Other forms and a work limit leave this field pending. |
| `buffer_safety.vet_projection` | [The joint theorem](#ownership-evidence-and-its-limits) additionally proves the bounds and ownership obligations for the same fixed-buffer entry. | Dynamic growth, handoff and temporary formatting require separate models. A pending projection supplies no vet guarantee. |
| `interfaces` | [Interface evidence](#libraries-and-external-interfaces) records ordered trusted roles and imports, versioned runtime and SDK sources, generated support and binding contracts. | Native implementation behavior, toolchain selection and dependencies behind the SDK remain trusted. Foreign sites retain their own obligations. |
| `files`, `excluded` | Active file ledgers and hashes. Inactive files agree with header selection, have no frontend operations, and remain byte-identical even in a supplied candidate. | The host reader checks the snapshot and membership. Lean receives the active ledgers. This statement is for one invocation and configuration. |

For an emitted scalar constant the type witness retains the source call.
The reader extracts that call from Odin after the folded value and witness
are checked in the linked proof. This projection serves name resolution only.
It never contributes a second evaluation. A fixed array can use a proved
package constant as its length. Private aliases for library calls must come
from the generated import ledger and resolve to the same member. Erasing
the outer `fn` heading preserves the calling convention and every nested
callback permission. An unmodeled nested erasure keeps the check pending.

[ThorNested](../../proofs/ThorNested.lean) relates resolved expression trees.
It evaluates the left operand before saving it, threads the resulting state
into the right operand, and skips work on failure. A saved view records its
length and generation before evaluating the subscript. Reading happens after
the subscript, so writes can be visible and relocation can invalidate the
view. The theorem takes the tree and leaf meanings as inputs. It cannot turn
an arbitrary source file into such a tree.

For cloned buffers, the safety check charges the longest possible captured
view for each copy, and explores both append choices. It declines work above
4,096 modeled units. The final predicate checks live generations, including
allocations with no remaining binding. A rejected certificate can signify a
model or work limit, so it cannot diagnose a leak on its own.

[ThorParallel](../../proofs/ThorParallel.lean) models a negative request as
failure before the empty-input case. It caps positive counts at the job
count. Nested parallelism, unavailable threads and unavailable work storage
use one chunk for nonempty input. Failure to allocate task storage preserves
the partition and runs all chunks locally. Individual creation failures run
just those chunks locally. The theorem assigns each job to exactly one chunk
and proves which chunks require joins. It assumes the native scheduler
executes that plan and that captures and results meet their contracts.

### Repeating a validation run

From a development checkout with Lean, the checked compiler and SDK available,
choose a new report path for each run.

```sh
python3 tools/translation_matrix.py --output replay.jsonl --repeat 2 \
  --comptime normal --comptime required --comptime aggressive --comptime override \
  examples/comptime_modes examples/implicit_returns tests/fixtures/composition/diamond
```

The batch driver requires linked project replay. A normal single-project CLI
invocation can also use the dedicated classifier theorem. Every row records
the mode, platform, compiler digest, setup time, elapsed time and proof reuse.
A private 16 MiB cache reuses successful Lean output for byte-identical scripts
within one run against one fixed set of proof dependencies. The driver still
selects files, checks the Thor input, transpiles, and reads the generated
files on every attempt. The cache is discarded at process exit. It is
independent of the ordinary compiler cache. Exit 0 means every row verified,
1 indicates a mismatch, 2 indicates incomplete coverage and 3 signals a
timeout or tool error. A tool error has priority, followed by a mismatch.

## Type-directed translation

The project reader constructs a separate source workspace when an operation
depends on a storage representation or a generic result. It still resolves
the projected Odin and original Thor independently after checking the
emission ledger. The AST, collection of complete candidates, finite
promotion paths and accurate extraction of primitive types remain premises.
An enum index uses its declared ordinal domain, including gaps and signed
values. For signed numeric subscripts the proof reads the saved view and
performs one normalization. Layout alone cannot identify either type.

For equal-arity integer overloads the admitted costs are exact, default
integer and other representable integer, with the two type-generic penalties.
The common maximum score cancels. Unknown conversions, platform preference,
value specialization and unequal arity require separate ranking evidence.
The checker also validates a proposed generic substitution for candidates
that lose. The dependent-default rule derives fields in declaration order,
keeps names or uses the zero-based vN spelling, and rejects duplicated names.
An input expansion must match all of the selected callback parameters.
The call proof treats the evaluated job as an opaque value in a shared
environment. The result-type witnesses never evaluate the callback or the
job. This does not prove the runtime implementation of every callback.

## Expression and control-flow composition

[ThorCompose.compose](../../proofs/ThorCompose.lean) compares two executions
of a typed plan. For any starting world, both must produce the same result
or stop, the same variable and heap state, and the same ordered trace.
The proof is by induction over the plan. A continuation receives the value
already computed. A selected branch receives the world left by its guard.
A failing operand can leave observable writes but cannot start the next
operand. The proof covers arbitrary nesting of the modeled constructs.

The following boundaries matter when applying the result.

| Operation | What is checked | What must already be known |
| --- | --- | --- |
| Immutable bindings and parameters | An accepted closed permission graph excludes any write reachable from a protected path, including through cycles. | The reader supplied all relevant writes, aliases and transfers. |
| Expressions | Saved operands, both string repetition orders, integer powers, record field order and width, membership, interval endpoints, extrema and lazy branches. | Leaf actions, primitive types and widths agree. Ordered bytes describe string values. Allocator behavior needs the storage model. |
| Views | Capture before bounds, normalize signed indices against the captured length and read the current cells. A write can change the answer, a rebind cannot redirect the saved base, and retirement invalidates it. | Valid incoming header and checked element access. The subview rule covers lengths within the saved view. |
| Switch and optional results | First matching case, skipped stores, retained result positions, discarded defaults, and the success, panic and early-return continuations. | Elaboration supplies the fallback, status convention and exact failure tuple or diagnostic action. |
| Results and cleanup | Explicit and implicit exits propagate the same ordered cells. A native named result snapshots before cleanup. A promoted result reads its slot afterwards. Only reached defers run, in reverse order on ordinary exits. | The named-slot theorem handles one slot at a time. Separate storage evidence is needed for ownership transfer. |
| Loops | Labeled jumps, post steps, per-visit narrowing and representable typed bounds. Finite guard budgets report an incomplete result at exhaustion. | A work limit says nothing about termination. Captured-list comprehensions use a snapshot. A live iterator requires a per-visit read from the saved view. |
| Collections | Evaluate all entries in order, including duplicate keys. Check filters before producers and require exact unpacking arity. Set algebra is observed by membership at each key. | Integer keys with mathematical equality. Table ownership, destruction effects and key lifetimes need separate contracts. No iteration order is promised. |

[ThorProducts.traversal](../../proofs/ThorProducts.lean) compares recursive
evaluation of a resolved product with execution of a flat initializer.
Each field retains its full path and nominal type. An array contributes
one subtree per element. Padding contributes no operation. The proof
allows each scalar operation to be a nested plan, including one that
stops after a visible effect. It assumes a correct resolved layout and
the same primitive operation at each leaf.

For a compound update, save the place, evaluate the right operand, then
read through the saved place. Store only after the last field succeeds.
The [native example](../../tests/fixtures/composition/products/main.thor)
selects an array element, changes a field from 5 to 40 on the right and
adds 2. Its result must be 42. The [model checks](../../tests/fixtures/composition/products.lean)
also distinguish reordered projections, loss of a distinct field type,
evaluation of padding and writes after a trap.

There are three ways this evidence is used.

1. A [linked project](../../proofs/ThorFlow.lean) can use same-type named
   integer records with `+`, `-`, `*` and their compound forms, exact-size
   expansion into bindings, or a labeled half-open range with literal
   nonnegative bounds and a fixed integer type. The projected Odin pass
   recovers operands from the generated code and checks their identities.
2. A [local replay](../../tools/pass_sites.py) checks the surrounding
   tokens and the recognized sites, including nonempty `set[int]` literals,
   their membership, count and destruction calls, and `or_return`. The
   local theorem alone cannot establish the linked-project judgment.
3. The [nested observations](../../tests/fixtures/composition/nesting.lean)
   exercise the rules independently. A [separate test](../../tests/test_translation_nesting.py)
   compares 48 switch, loop and exit paths against a Python event list,
   both Lean interpreters and actual executions in three native configurations.
   These finite comparisons check how well the definitions match the language.
   They do not establish that the reader recovers every possible plan.

The proof assumes correct extraction and matching of shared operations. For
example, it cannot infer the behavior of an arbitrary user-supplied function
from its name. A project that needs a new translation rule must remain
unsupported until the reader and the proof both cover it.

## Ownership evidence and its limits

Stage 12 uses three different checks. A translation can preserve the
behavior of a program that stops at a bad index. A safety proof may allow
that stop. The closed-buffer check additionally requires normal completion.

### Linked execution

Run `thor verify-translation tests/fixtures/composition/cut_clone --json`.
The inner slice has length one and starts two elements into its owner.
Changing the original after cloning gives two different observations, 6
and 7. Treating either the outer length or the owner's first element as the
clone input gives the wrong result.

1. [The reader](../../tools/translation_flow.py) identifies a proposal.
   [ThorLink](../../proofs/ThorLink.lean) compares both complete ledgers,
   generated helper sites and mode. The separate resolution check compares
   the proposed bindings on both sides.
2. [ThorHeap](../../proofs/ThorHeap.lean) saves the logical generation,
   base, length and write authority of each view. A nested slice uses its
   immediate parent's bounds. In-place growth does not extend an old view.
   Moving the backing data expires earlier views. A header handoff with
   explicit source clearing leaves a single owner and preserves the data.
3. [ThorSafety](../../proofs/ThorSafety.lean) checks every possible append
   relocation choice. A void return stops the sequence. The unwinder runs
   each registered action on both fall-through and return, in reverse order.
   A cleared scoped binding needs no release. A stale bound header fails.
   The check starts empty and requires no live allocation at either exit.
   Direct pure clone calls must resolve to the exact integer-slice function,
   including the parameter, body, result and scratch identity. The proof
   uses `VetFn.Pre` for all callers with valid inputs. Overlap is allowed.
4. For fixed integer buffers the same entry can also give
   [VetReplay](../../proofs/VetReplay.lean) a bounds and ownership program.
   Both interpretations use the declaration slots from this entry, the
   same literal branch, exit and cleanup locations. A clone call creates
   one new logical owner. Its extent comes from the actual argument.
   `ThorSafety.transfer` couples this guarantee with successful execution
   of the linked source and target, including the same final modeled state.
   The kernel rechecks the combined claim on those exact files. No
   independent project verdict or cached Boolean can supply the proof.

The supported entry has distinct names, checked indexing, constant bounds,
a successful allocator, private scratch storage and nonretaining scalar
output. It assumes correctly resolved names and primitives, including
allocation, copying, formatting and deallocation. Output is abstracted
away for the safety theorem. The native tests separately compare printed
values. Unchecked builds are regression observations. The theorem does
not grant unchecked code an access guarantee.

`buffer_safety.status` and `buffer_safety.vet_projection` can differ.
A dynamic buffer, header handoff or temporary string can pass the first
check while the second stays pending. The fixed-buffer projection uses
positive extents. Unsupported syntax, unresolved callees and exhaustion
produce no safety certificate. The optional check keeps the limits of
4,096 estimated work units and 12 growth sites. Neither check includes
package startup, external code, or the implementation of the allocator.

### Resolved rules and separate contract replay

[ThorRegions](../../proofs/ThorRegions.lean) checks initialized extents,
type identities and permissions. A reused slot has a new epoch. The model
requires the complete reachable set, including borrowed table keys, and
can check repeated edges in a cycle without recursively unfolding the
graph. For strings, maps, sets, pointers, structure-of-arrays columns and
big-number limbs the claim covers storage. Content operations such as
hashing or arithmetic require their own library rules. A separate failure
model proves that construction stops on the first failed acquisition and
unwinds exactly the successful prefix. It assumes fresh successful roots.

[ThorContracts](../../proofs/ThorContracts.lean) distinguishes named
obligations from unnamed scratch storage. The supplied live generations
belong to the current frame. Each outgoing node must have whole-owner
authority, a live generation and a unique position in the result tree.
Only unnamed, unreturned scratch can be reclaimed implicitly. Specialization
checks use concrete declarations, type substitutions and all callback
targets. The recursive rule requires a body proof assuming the callee
postcondition. It covers finite returns and supplies no termination proof.

For a resolved input path, the contract proof checks access permissions,
every supplied competing argument, loan and worker, and the actual return
or transfer. A successful conditional move retires the original generation
and installs a fresh one in the declared available destination. Its other
outcome leaves the original owner live. An exclusive borrow conflicts
even with a disjoint sibling on the same allocation. These results assume
complete effect paths, origins, destination availability and accurate
worker and join information.

The [erasure fixture](../../tests/fixtures/composition/erased/main.thor)
uses a separate whole-file rule, `ThorClause.replay`. It consumes normalized
source and real emitted Odin tokens. Its grammar admits one allocated
integer buffer and unary helpers with `.read`, `.write`, `.exclusive`,
`.take` or `.consume`, literal indexed operations and optional final
deletion. The call sequence must discharge the owner. The proof compares
addresses, store payloads and release events. It also rejects inconsistent
effects when both token streams agree on the same incorrect operation.
This fixture rule is outside the general project reader. Arbitrary contract
syntax, recursive call graphs and collection implementations still need
source-to-model evidence before they can receive automatic certificates.

Run `python3 tools/test_compiler.py --match '^tests\.test_translation_safety\.'`
for the model counterexamples, target mutations and native runs. Use
`python3 tools/check_vet_proof.py` for the independent proof audit.

### Mandatory checks and erasure

The [Stage 7 reader](../../proofs/ThorStaticParse.lean) starts from the
original bytes. It reads a signature and an implementation independently
of the annotation. For a Boolean input it evaluates the control choices
for both values. It records each path's accesses, final storage action
and actual result. The name in a guard must be the named Boolean output.
The condition on a slot and the condition on the corresponding owner must
match. That syntax test precedes the semantic check.

[ThorDuties](../../proofs/ThorDuties.lean) computes the promised effect
at the returned status. The implementation supplies the possible effects
independently. In particular, returning a whole header can lend a view or
hand off ownership. Returning a subrange can only lend. A slot installation
cannot count as a release. For each resolved path, acceptance is equivalent
to having permission for every access and a promised effect witnessed by
the body. Every normal exit is obligatory, even for an uncalled declaration.
The callback theorem quantifies over a supplied, nonempty set of resolved
targets. Completeness of that set is a separate resolution obligation.

[ThorCaller](../../proofs/ThorCaller.lean) binds one direct call. Both
continuations of a conditional call must parse. Replay selects by the
actual result, including a negated guard. [ThorStatic](../../proofs/ThorStatic.lean)
derives live generation, whole-owner permission, pending release and
empty destination from the prefix. Exclusive views in this grammar use
direct names. Once the caller accesses the owner again it cannot keep
using the returned view. Abstract entry checks also cover sibling arguments
and outstanding loans. Table initialization assigns distinct row slots.
Draining releases those rows in order and leaves the outer slot alone.

The verdict and erasure check share a single decision. The kernel proves
that an admitted path realizes the promise, each interpretation of an
unchanged returned header has the same physical copy, and the actual
continuation and deferred releases finish with matching observations
and an empty live heap under every admitted generation renaming. The
[output check](../../proofs/ThorStaticInput.lean) removes the original
attribute span, retains a supported private attribute and accounts for
the intrinsic import. It compares the complete resulting bytes. A failed
check admits no candidate. An unsupported parse or an outstanding caller
allocation also prevents this stronger certificate. Neither implies
that a regular build must issue an error. The compiler regression tests
compare mandatory failures, messages and source positions separately.

[ThorChecks](../../proofs/ThorChecks.lean) gives a closed-region check for
allocation-free code. Every reachable operation in the resolved graph
must be allocation-free under the active settings. The graph may contain
cycles. Unknown reachable edges prevent closure. The byte reader covers
a direct procedure, without assuming that every compiler graph is
extracted correctly. It also checks two worker forms. Split callbacks
use a nonempty portion on each side, cannot transfer the captured storage,
and must finish before the owner is released. Ticket traces require each
acquisition, read, write and release to be permitted. A completed cell
trace closes all tickets and destroys the payload exactly once. These
facts concern permissions and lifetimes. The library supplies the actual
synchronization and the effects of the callback and cell primitives.

**Checking policy.** In the five standard verification profiles, file,
procedure and statement settings inherit in order. A nearer explicit
directive replaces the lexical default. Global `-no-bounds-check` and
`-no-type-assert` disable their respective checks even with an inner
positive directive. The file feature `force-type-assert` is outside this
model. `-disable-assert` drops the runtime assertion condition and message.
It leaves required operations, `ensure`, static obligations, and the
independent bounds and type settings intact. A type-only operand never
runs. The driver uses the same semantic flags for preflight and emission.
Optimization selection applies to emission. A saved candidate has no
attested build profile. The policy theorem works over resolved settings.
The contract reader itself admits only required operations with valid
indices. Tests of generated LLVM separately check local and global options.

[ThorCheckedFn](../../proofs/ThorCheckedFn.lean) connects the pure clone
grammar to the same-input caller obligation. For each reached copy in
the accepted source, recover the actual prefix heap and argument slot.
Their generation limit, extents and view instantiate the pure safety
theorem. Zero-length copies retain a logical header without requiring a
nonempty allocation. The target round trip for that same view preserves
the input, returns the same contents under a fresh identity and restores
the old heap when released. The proof assumes valid input and successful
allocation. An unchecked profile receives no general indexing guarantee.

These theorems leave arbitrary effect extraction, multiple interacting
contracts, full field and generic resolution, dynamic destinations,
general concurrency and all-path diagnostic coverage open. Exact erasure
assumes inherited Odin semantics for unchanged bodies and the stated
runtime interfaces. See the [runnable example](translation-input.md#check-ownership-contracts)
and [regressions](../../tests/test_translation_static.py).

## Compile-time evaluation and replay

For a substituted expression, check three things separately. Does this
invocation belong at compile time? Which typed value does the source
compute? Does the emitted Odin reconstruct that value with the right
ownership? A compiler log or a cache hit alone answers none of them.

### Compile-time evaluation and reuse

The [stage 8 example](translation-input.md#check-compile-time-results)
has three independent questions. Which branch supplies the result? What
would the source compute from the argument? What must appear in the
emitted Odin for this mode and result type?

1. [ThorRunParse](../../proofs/ThorRunParse.lean) reads the definition,
   its bound argument, the demand at each call and the consumer from
   the original bytes. [ThorFresh](../../proofs/ThorFresh.lean) selects
   the source branch. The target decision follows the complementary
   fallback tests. The two agree at any admitted nesting depth. A list
   of literal alternatives demands exactly the prefix through the first
   hit. Nonliteral alternatives have separate native tests. An
   inactive site cannot cause a compile-time trap. A selected, required
   invocation cannot become a residual call. A selected failed execution
   admits no successful output. The four modes share the language's
   phase decision table. Tests compare its 192 input combinations
   against a separately written oracle.
2. Each field has a source recurrence and a target fold. The proof
   establishes equality for an arbitrary sequence of the admitted
   operations. [ThorRunPackage](../../proofs/ThorRunPackage.lean) reads
   explicitly qualified calls along a local import chain. Its source
   interpreter evaluates the leaf and applies each wrapper on return.
   Concatenating the operations for replay gives the same answer for
   every argument. This check includes the actual imported procedure
   names, rewritten paths and emitted files. The terminal resource can
   contribute its loaded byte count or its presence bit.
3. [ThorRunOutput](../../proofs/ThorRunOutput.lean) derives whole-file
   output including type witnesses, guards, scratch scopes, helpers
   and all inactive arms. Only the selected site contributes a value.
   For allocated results the same list of indexed assignments drives
   both the printer and the store proof. Replaying it fills every field.
   Reconstructing the same value twice uses disjoint fresh allocation
   ranges, including distinct singleton rows with identical contents.
   This describes successful reconstruction. It imposes no general
   postcondition on later caller cleanup.

[ThorReuse](../../proofs/ThorReuse.lean) compares structural inputs. These
include the resolved job, source units, import edges, resource observations,
mode, debug selection, target and host, profile flags, tool identity tokens
and schema. A loaded empty file differs from absence. For an existence
query only the presence bit matters. Local closure implies coverage of
every transitively reached unit and its resource observations. Validation
also requires exact equality with the independently derived canonical
value. Every admitted folded result has such a packet. A wrong packet
with the right key fails, including one with an altered inner element.
A miss uses the fresh derivation. For every finite sequence of modeled
publication, interruption, replacement and read events, the checked
reads equal fresh answers.

[ThorRunInput](../../proofs/ThorRunInput.lean) ties those facts to the
same parsed job and accepted bytes. The kernel checks the admitted file
or package again after classification. The normal compiler uses its own
cache. The verifier recomputes the result independently and does not need
a record of which cache entry produced a file. The
[packet tests](../../tests/test_translation_phase.py) compare real
`eval-v1` values after canonical JSON encoding. The proof concerns
that encoding and the checked reuse rule. It does not establish correct
locking, hashing, binary identity, filesystem snapshots or publication
by the production implementation.

The driver supplies host and configuration facts, file discovery,
resource observations and tool digests. The model assumes faithful
capture, the specified meanings of unchanged Odin operations, successful
allocation and the stated runtime interfaces. It does not verify the
native evaluator process or every possible compile-time expression.
General import graphs, arbitrary effects, other result layouts and full
diagnostic correspondence remain open. These limits are separate from
the older project and fixed-width proofs below.

### Evaluation policy

`ThorEval.phase` handles closed integer formulas, a resolved generic
callback and equality choices. It derives the demand at each nesting level.
An ordinary procedure can run inside an explicit request. The same call
in an optional argument can keep its parent at runtime. A runtime prefix
suppresses optional folding in the marked subtree. A barrier in a callee
body need not suppress independent work in its arguments. For example,
in normal mode, with a pure square function and a barrier inside `held`,
`sq(held(sq(2)))` can fold the innermost square. The outer two calls
remain. Only override may execute through the barrier. The project
checker compares all nested type witnesses as well as the final number.

The portable fragment admits nonnegative operands, constants and
intermediates below 2³¹. A zero multiplier cannot hide an out-of-range
literal. The project theorem assumes resolved eligible definitions,
selected branches and normal compilation flags. Debug suppression and
eligibility outside that grammar have separate compiler tests.

### Typed and exact results

`ThorCompute.accepts` checks both normalized token streams against one
closed plan. A site supplies a procedure body and input, never the answer.
The model uses fixed declaration slots and a shared enum and record
prelude. Its integer expressions cover 8, 16, 32, 64 and 128 bits in
either signedness. Every cast and operator uses its own width.
The proof relates reconstruction by low bits to source arithmetic.
The control rules cover a counted accumulation, descending factorial
recursion, ordered enum selection and a nested call in a record constructor.
A fold over the iteration range agrees with the source recurrence even
when an intermediate wraps. Array elements and named fields carry their
own Odin type witnesses.

For f32 and f64 the linked rule accepts exact halving of small integral
values. The checker independently compares the signed encoding with
the rational result by cross multiplication, including a separate check
for either sign of zero. Rounded operations, subnormals, infinities and
NaNs are outside this rule. No host floating-point calculation decides
acceptance.

`ThorDigits.accepts` checks a second closed grammar for arbitrary-size
integer multiply-add and adding a finite decimal to a rational. It reads
all emitted backing blocks, resolves references by name, checks their
63-bit digits and padding, and reconstructs the integers with unbounded
arithmetic. Fractions must be reduced, have positive denominators and
agree by exact cross multiplication. The names of the data blocks
supply no evidence about their values. This rule assumes the runtime
digit layout and covers nonzero static views. The typed and exact checks
are independent whole-file fixtures. They do not extend the general
project reader or its verdicts.

### Lifetimes and cache agreement

`ThorPayload.serialized` checks consecutive stores from a zero-filled
integer row, taking a value snapshot before releasing the helper's
allocation. The other live generations are unchanged. Reconstruction
allocates in the caller. For two distinct destination slots, releasing
the first copy preserves the second copy's generation and contents.
This argument assumes successful allocations and a complete initialized
row. Arbitrary graphs, allocation failure and helper process behavior
require separate evidence.

`ThorPayload.reusable` compares the active compilation inputs and the
entire typed packet against a fresh derivation. Changes to recorded
dependencies (including absence), the host or target, schema, flags,
specialization, argument contents, plan or result prevent reuse.
Replay then renders exactly the cold tokens. This is a validation rule.
The proof assumes an accurate manifest and does not verify discovery,
disk operations, hashing, eviction or the native Odin toolchain.
The normal compiler does not execute Lean during a build.

Run `python3 -m unittest tests.test_translation_compute tests.test_comptime_modes`
to check the fixture proofs, altered programs, policy and cold/warm
comparisons. The source and target tokenizers remain trusted boundaries.

## Libraries and external interfaces

A translation proof may assume the same external operation on both sides.
That requires identifying the operation, preserving its operands and stating
the behavior being assumed. The result of `thor verify-translation --json`
separates these three questions.

### What the verifier checks

1. [ThorInterfaces](../../proofs/ThorInterfaces.lean) projects each ledger
   to its ordered trusted groups and imports, including unchanged imports.
   The kernel compares each occurrence's role and complete normalized token
   list with the host projection in the same script as the translation proof.
   Repetition matters. Dropping one of two identical cleanup groups fails
   this check. The active file, side and byte span come from the existing
   ledger. Type validators keep their separate pinned-body checks.
2. The linked reader compares resolved identities. The closed classifier
   has a dedicated grammar for its optional print. Both require interface
   evidence before reporting success. Unknown trusted roles, undeclared
   external bindings and unidentified packages stop verification.
3. The [manifest](../../tools/translation_interfaces.py) follows imports
   from application ledgers, source and generated support files, and
   reachable runtime packages. The latter traversal includes platform
   alternatives and excludes test members. It stops at the Odin SDK.
   A package can appear because of an inactive alternative or generated
   helper. Presence in this list does not imply that a call ran.

| Schema 2 field | Interpretation |
| --- | --- |
| `packages`, `imports`, `runtime_imports` | Direct source fingerprints, file/side/import edges and native runtime edges. Project redirects refer to generated or checked application packages. |
| `bindings`, `helper_contracts` | Behavior assumed for resolved external identities and roles used by the proof. `declared_interfaces` also lists reviewed operations available in the selected packages. |
| `generated`, `native_inputs` | Source and output identities, package redirects and imports of generated support, plus runtime Odin files selected by the frontend. |
| `trees`, `host`, `comptime` | Content identities of the local runtime and Odin base and core trees, host and compile-time policy. A rename or change in a transitive source changes the identity. |
| `evidence_sha256` | SHA-256 of the other interface fields in canonical JSON. This is a run identifier. It confers no authority on a different installation. |

The source fingerprint includes relative names and content of Thor and
Odin members. A linked member cannot silently disappear from the hash.
The SDK behind a wrapper, overlays, build configuration, embedded data,
native libraries and platform behavior still require a trusted toolchain.
The reader trusts installation stability during extraction. The aggregate
tree fingerprint is conservative and can change for unrelated edits. It
is unsuitable on its own as a proof cache key.

### Helper and collection contracts

[ThorHelpers](../../proofs/ThorHelpers.lean) distinguishes an element from
a legal slice endpoint after widening, including the empty sequence.
An integer loop index must represent every reachable position. A cleanup
reads the last slot and uses the captured allocator unless the header
supplies its own. The scratch theorem requires the checked ownership exit
and fresh logical result generations. A physical block can be detached
without reusing its generation. Formatting assumes rendered bytes per
field. The comprehension proof sequences the ownership transfer after a
successful ordered traversal. The existing ledger checks still determine
which real programs instantiate these models.

[ThorCollections](../../proofs/ThorCollections.lean) checks value mapping,
left-to-right reductions, Boolean identities, a proposed sorted permutation
including duplicates, and the observation of named zip lanes up to their
shortest length. A sorted copy need not be stable. Relocating a supported
graph preserves sharing and offsets along finite paths through cycles,
given fresh roots and a complete edge description. Arena destruction removes
exactly its members. Hash folding assumes canonical bytes and the supplied
incremental algorithm. Parsing checks both value and status against a
supplied parser. Element callbacks, schema construction, graph discovery,
destructors, parse arithmetic and allocation behavior remain library premises.

### Foreign calls

The structural report uses resolved call identities and preserves original
argument spans. Its `protocol` entry recognizes a narrow Raylib sequence
from `InitWindow` through a failed-readiness early return, zero or more
drawing frames and `CloseWindow`. A title can be retained and requires
static storage. Text passed to `DrawText` is borrowed for the call.
The current reader accepts plain literal text, reviewed dimensions from
1 to 4096, nonnegative integer coordinates in range and selected color
constants. A mismatched shape, an extra statement, an unmodeled branch
or a missing guard keeps an obligation. It never concatenates calls from
different procedures. The window path describes one procedure entered
with a cold window. It assumes the failure continuation may return.

[ThorForeign](../../proofs/ThorForeign.lean) separately checks resolved
arguments against value, borrow, retain-static and consume modes. Each
occurrence is evaluated once in the supplied order. Consumed roots must
be live owners without another actual alias and leave the live set.
The model assumes accurate root and authority information. The tests
replay a real structural window trace in Lean and reject incorrect orders.
A matched structure still has status `contract-required`. It proves
neither the ABI nor the external implementation. General foreign calls
remain outside linked verification.

### Generated services and native context

[ThorServiceInput](../../proofs/ThorServiceInput.lean) reconstructs both
complete files for the [three service grammars](translation-input.md#check-generated-helpers).
A successful check gives the same request, exact generated bytes and the
[service law](../../proofs/ThorServices.lean) for **every** common rendering
of one decimal field. Source magnitudes use positional weights. The target
model accumulates digits from the left. Every accepted machine operand and
product fits a signed 64-bit integer. A big literal uses mathematical
naturals, subject to native storage and resource availability.

The stateful iteration theorem allows a visit to emit zero, one or many
values and to change the state passed to the next visit. A separate prefix
lemma stops at the first callback error. The slice reader instantiates the
successful singleton-output case. The theorem does not claim that arbitrary
callback bodies or native allocation failures have been extracted from Odin.

Both fresh linked projects and saved certificates now check the generated
support tree. The checker reconstructs the four dependent defaults in
`parallel/pmap.thor`, requires the type-query shim to remain identical,
and validates the specialized record guards and operands in `basic`.
Fixed regions still have reviewed implementation identities. Constructed
record field sequences go through `ThorCertificate.field_operands`.
The [paired reader](../../tools/translation_pair.py) checks unchanged
Odin against both lexical environments and the source unit providing each
resolved declaration. [ThorNames.unchanged](../../proofs/ThorNames.lean)
preserves that ordered projection. The paired type and dispatch checks
and the separate checks on the providers remain necessary.

The [native table](../../tools/translation_interfaces.py) publishes the
preconditions and outcomes for each bundled runtime package in `CONTRACTS`.
The report includes the reachable subset as `runtime_contracts`. Operation
and helper clauses refine the package requirements. A missing contract,
new production member or changed reviewed runtime body stops this replay.
A source fingerprint binds an assumption to a revision. It cannot establish
that the native implementation satisfies its contract. The ABI, SDK,
allocator, OS and hardware are still external. Outside the three closed
grammars, the exact set of comparisons depends on the chosen checker.

[ThorTrace](../../proofs/ThorTrace.lean) models tracking selection on a
retained procedure. Given the selected entry and parsed attribute keys,
payloads cannot change the plan. The off configuration adds no hooks.
A non-naked entry gets one tracking start when requested. User hooks,
attribute parsing and actual instrumentation are checked by native
regressions. These statements do not model the debugger or prove native
symbolization.

### Parallel completion

[ThorParallel](../../proofs/ThorParallel.lean) partitions by quotient and
remainder. [ThorWorkers](../../proofs/ThorWorkers.lean) distinguishes
local execution from successful launch. [ThorSchedule](../../proofs/ThorSchedule.lean)
expands each interval into its exact ordered jobs and allows arbitrary
interleavings of the resulting work queues. This includes more interleavings
than the coordinator needs. A missing work array collapses to serial
execution. Missing task storage keeps the chunks local. Each failed start
keeps that chunk local. The empty queue is valid. A negative request is
invalid even on an empty input.

Every step removes one pending operation. Every unfinished bank admits
a step, a completed execution exists, and there is no infinite sequence
of such steps. For every completed execution, projecting a worker recovers
its **exact** history. Remote work starts before its first callback and
joins before destruction. Concatenating the intervals tiles the input, so
every complete trace contains each index once. This supplies the permutation
premise of `ThorWorkers.in_order`. A value goes in its input slot even
when another lane finishes first. The result is observed only after
draining all lanes. Action jobs have the same coverage without output.

[ThorMailbox](../../proofs/ThorMailbox.lean) models one matching sender
and receiver. Publication can precede parking or wake a waiting worker.
Inline delivery runs at join after send. Pre-send cancellation invokes no
callback and joins a waiting thread before freeing the box. Both wait orders
have complete runs. For a queue of positive capacity, `ThorMailbox.queue`
compares the physical ring to a list for **every finite sequence** of
submissions and receives. It preserves the delivered prefix across wraparound
and the first error on a full submission, empty receive or premature close.
This assumes the parent alone manages the ring, representable slot arithmetic
and a successful finish returning each matching job. Channels and queues are separate APIs.
There is no mid-batch cancellation operation for `pmap`.

Progress is measured in completed operations. Assume terminating,
independent callbacks, disjoint writes, live read-only captures, private
scratch with no escaping borrows, appropriate allocators and successful
output allocation. A started thread runs once, start publishes captures,
join publishes writes and waiting threads eventually resume after a signal.
Panics have no successful completion trace. These proofs give no fairness
guarantee for the OS, no order between independent effects and no general
deadlock theorem. The [native regressions](../../tests/test_translation_services.py)
exercise real worker code with controlled creation and allocation outcomes.
General native-to-model extraction remains outside the proof.

## Whole-project replay

There are three distinct checks. Only the last can give a translation
verdict. An unsupported body remains open even when every file and every
generated byte has been accounted for.

1. **Source structure.** The host reader enumerates selected and excluded
   files and checks the frontend tree against source bytes. The source
   report records half-open operation spans, including synthetic nodes.
2. **Artifacts.** The [artifact reader](../../tools/translation_artifacts.py)
   checks fresh emission, project collection, requested flags, map snapshots,
   copy bytes, application membership and local dependencies.
   [ThorWorkspace](../../proofs/ThorWorkspace.lean) checks two separate facts.
   Given the extracted views, `compose` preserves package names and ordered
   direct local edges. An additional generated alias can repeat only a local
   edge already present in that file. Given the extracted endpoints,
   `complete` puts each output byte in exactly one interval and no interval
   beyond the output. Its indexed `Block` carries the actual endpoints and
   list through each join. This matters because two different successful
   Boolean checks can both reduce to true. Neither theorem proves an
   expression's meaning. Source-map labels and non-copy contents, directory
   enumeration, SDK overlays, flag interpretation and the scanner still
   rely on the host implementation.
3. **Linked translation.** `Checked` binds the complete ordered source
   and destination lists to the linked bundles. It checks lengths before
   zipping, forbids duplicate paths, keeps excluded members out of the
   active bundles, and checks native token identity. Package identity is
   the full relative directory path. A single package has one declared
   name and distinct packages must have distinct declared names in this
   model. File-local qualifiers can differ across files. The host reader
   additionally checks excluded and inherited native bytes for exact
   equality. `ThorWorkspace.project` combines this evidence with
   `ThorLink.Linked` and the existing fuel-indexed execution model. The
   verifier also requires paired name and type resolution and interface
   checks. The native backend, runtime contracts and host extraction
   assumptions from earlier sections still apply.

### Qualified compile-time calls

For a supported folded argument such as `left.apply(4)`, the reader
proposes a route from source imports and declarations. The model checks
the qualifier in the importing file at each step, the exact procedure
name, parameter, signature and body, and the intermediate integer ranges.
A route ends in a closed arithmetic operation or forwards an integer to
another qualified provider. The admitted bodies are single returns on
`int` with nonnegative inputs, constants and intermediate results below
2³¹. The reader bounds traversal to 32 declarations and rejects cycles.
The target must contain the original call as an unevaluated type witness
and the computed value at that same argument. The name projection
extracts the witness from the target. It cannot borrow the source call
to fill in a missing target reference. The induction in
[ThorFlow](../../proofs/ThorFlow.lean) equates the source and lowered
arithmetic at every step and preserves the order of arguments. Effectful
procedures, arbitrary specialization and arbitrary compile-time execution
remain outside this rule.

### Selected library calls and typed constants

For selected `deepclone` and `deepfree` calls the source chooses an export
by name. Odin resolves a private import by ordinal. The `graph` case of
[ThorLibrary.resolved](../../proofs/ThorLibrary.lean) requires the unique
source export to agree with that ordinal. Both sides pass the same root
and effective caller location to the same operation. The target must spell
out the generated argument at the call. The projection strips it only
after the full token check. Ordinary graph initializers may use addresses
of named places, nonnegative literal subscripts and simple slice views.
Map keys and record fields remain part of the checked token stream. The
external graph implementation, allocation results and host extraction
of source positions remain assumptions.

For direct `thor:big` calls the reader distinguishes a default location
from a supplied argument and checks the generated package and location
tokens. An extra private big-number import requires the source dependency
and an otherwise unused alias. Number representations are opaque in
resolution. A contextual error selector must be a member of the expected
external enumeration. The [interface ledger](../../tools/translation_interfaces.py)
records the selected member as well as each library operation. These
rules cover direct calls with the supported arguments. Built-in number
operators, property rewrites and implicit copies need separate rules.

An unchanged typed data table must be one complete compound literal.
Nested storage, field labels and enum keys stay in source order. The
reader requires an explicit type and a matching expression span. Calls,
computed elements and compound arithmetic cannot use this rule. Paired
resolution checks both streams. The shared native semantics still supply
the meaning of an unchanged literal.

The SDK can change the generated layout probes. For expanded validators,
the scanner requires the native system's reviewed helper digest and
exact external field spellings. Only the generated namespace is normalized
in that digest. A candidate cannot select a different probe set from the
fresh output. A new SDK or architecture can require another review.

### Local declarations and collection loops

A local constant supplies a binding in its lexical scope. It has no
runtime evaluation event. The reader admits literals, resolved aliases,
field and table reads and selected typed tables. Local records retain
their own type declarations. Paired resolution checks unused local
constants as well as references, including a reference that shadows a
package or outer declaration. A call in a constant initializer needs a
separate compile-time derivation.

[ThorFlow](../../proofs/ThorFlow.lean) models a loop through setup,
a per-visit test, body, and advance. For a collection, setup establishes
the sequence. For an iterator, the test performs the next iterator call,
including the final false result. The shared primitive semantics supply
the actual contents, effects and binder updates. Both sides must retain
the value or place binding, its type and the index binding if present.
The [paired reader](../../tools/translation_pair.py) checks even unused
names. A bare continue advances the nearest loop once. A matching break
skips that advance. An outer jump or return propagates through the inner
loop. As with the other resolved names, the environment must assign
distinct identities to distinct active labels. The observation limit
still bounds iteration.

Coverage includes named arrays and slices, field selections, nonnegative
literal slice bounds, integer intervals with simple endpoints, and
`strings.fields_iterator` over a string variable. For an inferred list of
integer literals, the Odin count, unevaluated first-element type witness
and ordered initializer must all agree. Negative or computed slice bounds
and other iterator calls need additional evidence. The
[iteration](../../tests/fixtures/composition/iteration/main.thor) and
[field iteration](../../tests/fixtures/composition/member_iteration/main.thor)
fixtures exercise these boundaries.

### Ordered alternatives and owned values

`ThorFlow.first_match` equates a search for the first matching arm with
the nested decisions used by the translation. It applies to every integer
selector, including overlaps and the exclusive high endpoint. A statement
switch reads its selector once. Each comparison and each half of a range
must use that saved value. The statement rule covers straight-line calls.
The constant rule checks a literal selector and literal text results. A
pure function returning an owned string uses the selected arm's formatter
and the caller's allocator. The ledger checks the deferred promotion,
return slot and scoped cleanup. The paired projection recovers actual
selector uses and result strings from the target. Formatting, allocation
and promotion retain their runtime contracts.

For parallel assignments to distinct local `Integer` variables,
[ThorLibrary](../../proofs/ThorLibrary.lean) checks the order of captures,
clones, arithmetic, destruction and replacement. The proof evaluates all
right-hand sides before committing any destination. It assumes arithmetic
and cloning return independent values as specified by the runtime. The
current grammar covers unsigned decimal construction, direct copies and
binary addition, subtraction and multiplication between distinct names.
Temporary print sites check the value or address captures, grouping,
terminator, and cleanup around the call. A second reviewed validator for
big-number-aware pure code has its own digest. Neither validator may
stand in for the other. These checks establish translation under the
stated contracts. They do not prove the big-number runtime or the
allocator, or discharge the separate buffer safety obligation.

### Named aggregate returns

For `proc() -> (board: Board, ok: bool)`, a bare `return` reads the
procedure's own results in declaration order. A write inside a deferred
action can change a local slot after that read. It cannot retroactively
change an integer, Boolean, enum or aggregate value already copied out.
An unsuccessful cleanup can still stop the return. This rule concerns
logical values. It does not specify padding, an ABI or a deep copy of
referenced storage.

[ThorFlow](../../proofs/ThorFlow.lean) assigns fresh zero-initialized
places to the scalar leaves of fixed arrays and records. Fields and
indices give paths within a result. `copies_snapshot` proves that
successive native reads agree with a single snapshot for every input
state. `named_exit` establishes the same exit on both sides.
`result_before_cleanup` keeps the snapshot when the cleanup completes
normally. Missing slots and values of the wrong kind cannot produce a
successful read. Fresh, non-overlapping local locations and matching
primitive operations are assumptions. When a local or loop binder
shadows a result, the body reader stops until it can assign the two
places distinct identities. Explicit generic tuple returns with no
reference to any result slot do not need an implicit copy.

The body checker also recognizes signed variable indices on fixed
integer arrays, including negative indices, selected comparisons and
single-guard conditionals. It checks captures and the operation at the
computed place. Assertion checks observe the build's assertion mode.
For the supported scoped integer comprehension over a half-open range,
the bound is evaluated once and an empty range skips the element
expression. Shuffle and other library effects rely on the reviewed
operation contracts. The checker does not prove the random generator
or promise identical samples from independent runs.

#### Independent checks inside a larger project

Run the [result checker](../../tools/translation_results.py) against real
source directories, for example from the checkout on this Mac.

```sh
python3 tools/translation_results.py --compiler rust/target/release/thor-rust \
    ~/Code/Thor/hilo ~/Code/Thor/hilo_test
```

It checks the application inventory and output byte partitions, then
parses both sides. It considers procedures bound by a single declaration
name, including nested declarations. A copied position must be unique,
and the destination must independently have a corresponding declaration.
Synthetic identifiers on unnamed outputs do not introduce results.
Nested returns belong only to their own procedure.

| Per-procedure result | Evidence |
| --- | --- |
| `boundary-checked` | Ordered result identities and field layouts, corresponding return positions and explicit arities, and the logical copy at each bare exit given equal incoming result slots. |
| `layout-only` | Names, order, types and closed field layouts. No bare exit to check, or a representation needing a separate storage model. |
| `unsupported` | A required layout, declaration or unique source position could not be established. |

The independent `inline-prefix` check handles `[dynamic; N]T`, including
nested buffers with different lengths. `InlineResult.bounded` proves
each observed length fits its capacity. The projection rejects a
missing, mistyped, negative or oversized length and never interprets
unused elements. `InlineResult.copy` proves agreement of the logical
return for that projection. This does not extend the body proof to
length-changing operations, heap-backed `[dynamic]T`, pointer targets or
borrowed storage.

An inventory can be empty. A partial inventory exits with code 2.
A correspondence mismatch or failed proof fails the check. No inventory
result establishes that a return is reachable, verifies the expressions
in an explicit return, establishes the preceding writes, or upgrades a
whole-project verdict.

### Reuse and reproduction

[The batch runner](../../tools/translation_matrix.py) retains successful
scripts and independent closed resolution goals in a bounded 16 MiB
session cache. Entries require exact script bytes or the complete header
and goal. A failed batch contributes no new entries. Each session owns
one build of the Lean dependencies. Selection, extraction, hashing,
resolution and evidence collection run again on every project. Nothing
is reused across invocations. A hit count includes both scripts and
individual goals. Subtract `goals_reused` to count just script hits.

From a built source checkout, supply one or more directories and a new
report path. Each invocation creates a fresh report. The first command
requests semantic replay. The second checks the emitted graph and maps
for two locally selected targets.

```sh
python3 tools/translation_matrix.py --output replay.jsonl --repeat 2 \
  --comptime normal --comptime required --comptime aggressive --comptime override \
  examples/comptime_modes tests/fixtures/composition/deep_diamond
python3 tools/translation_matrix.py --output artifacts.jsonl --artifacts \
  --target darwin_arm64 --target linux_amd64 --profile release examples/imports
```

The [corpus report](translation-corpus.json) records each first unsupported
obligation. A project can have further obligations after the first one.
Native execution on a different operating system requires a separate run.

For a cross-host check, run the first command independently on both
hosts with the same projects, modes and repetition count. Use unique
project directory names. Save the two reports separately and compare
them on either host.

```sh
python3 tools/translation_compare.py --projects 2 --repeat 2 mac.jsonl linux.jsonl
```

The comparison rejects missing, duplicate or failed runs. Within a host,
verified repeats must retain their output hashes and interface evidence.
Across hosts, a verified pair must agree on the selected source hashes,
output names, external contracts and proof status. SDK and generated file
bytes can differ between platforms. Two unsupported results agree only
on status. The comparison checks report consistency and supplies no new
proof of the compiler or the native backend.
