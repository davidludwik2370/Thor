# Thor semantic rules

This is the current contract for Thor extensions. [The rule inventory](semantics.json)
is the source of the named sections below. The [language specification](language-spec.md)
indexes detailed syntax, type tables and historical requirements. Apply these rules
first, then the linked feature reference for details, then the selected Odin
version for inherited constructs. A conflict with an example, test or compiler
implementation requires review. It cannot silently amend a rule.

## How to read a program

Fix a configuration **C**, including source bytes, target, native toolchain, bounds
policy and compile-time mode. Use the following judgments in order.

1. **Resolve.** In lexical environment Γ, resolve each selected use to a declaration
   and a concrete specialization. Each reference to the same declaration and
   bindings has the same identity, regardless of its emitted name.
2. **Check.** Given Γ and any expected result types, derive an ordered result
   signature and required permissions. Distinguish a type, a value and a writable
   place. An implicit untyped literal may take a contextual type. A multi-result
   expression supplies positions, never an implicit heap tuple. Check each active
   operand even when a runtime branch may skip it.
3. **Evaluate.** For a well-typed expression or statement, from state S derive
   an outcome, final state S′ and ordered trace. State includes local bindings,
   allocated generations, permissions and pending cleanups. Expressions yield
   typed values or locations. Statements can fall through, return, break or
   continue. A failed mandatory runtime check traps. A program can also diverge.
   An operation outside its memory preconditions has no safety guarantee.
4. **Translate.** Given related initial states, every observable target behavior
   must be allowed by the source under C. For deterministic terminating inputs
   require the same result, externally visible state, effects in order and exit.
   For unspecified order allow any permitted order. Compare storage up to fresh
   identity renaming while preserving aliasing and required cleanup. Private
   temporaries and helper names may differ. A target cannot invent a trap or
   turn a required rejection into a successful evaluation.

A rule inherits these judgments unless it explicitly specializes one of them.
For example, in `ready() && (v() in lo()..<hi())`, `eval-choice` guards the
entire `expr-interval` computation. If ready is false the only call is ready.
Otherwise the call order is ready, v, lo, hi, even for a low-side miss.

## Boundaries and evidence

See [verification by obligation](validation/translation-coverage.md) for the
scope of the proofs, their links to real code and the remaining gaps.
Use `python3 tools/check_semantics.py --rule index-sequence` to inspect
one rule with its source locations.

* **Inherited** behavior includes ordinary Odin source, native ABI, arithmetic
  and underlying operations unless explicitly extended. Foreign calls require
  their documented preconditions. A missing contract supplies no proof.
* **Unspecified** behavior permits multiple results, such as set iteration order.
  A test must compare allowed outcomes. Accidental compiler behavior cannot
  settle an unspecified choice.
* **Invalid** source violates a static rule and must be rejected. Incomplete
  evidence for a required build-time proof also rejects the build. An incomplete
  optional vet analysis reports its uncertainty. Neither a test timeout nor a
  finite interpreter limit is a language outcome.
* **Unchecked** bounds remove the corresponding runtime guarantee. They do not
  change operand evaluation order, ownership transfer or required cleanup.
  Caller obligations include valid, live inputs and any required non-aliasing.
* **Evidence is per claim.** A linked test exercises examples. A finite check
  names its domain. A model theorem applies only to the stated abstraction.
  Source replay ties a particular input to a model. Odin replay additionally
  checks selected operations in normalized emitted code. See the
  [certificate assumptions](validation/vet-checked-functions.md) for ownership
  and the [translation reader assumptions](#checking-an-expression-translation)
  for the supported lowering rules.
  A missing evidence field means no such claim here. A green inventory check
  by itself says nothing about test outcomes or whole-program equivalence.

Read the [coverage guide](transpiler-conformance.md) for the scope of the
bounded matrices. Test links below open modules. The JSON gives exact test IDs,
Lean declarations, theorem names and replay modes. Rule IDs are stable. Add a
new ID for a different obligation and review existing references on a rename.

## Common execution model

[ThorSemantics.lean](../proofs/ThorSemantics.lean) gives executable meanings
to a small set of resolved operations. A language rule can use these operations
without assuming the compiler chose a particular lowering. The comparison is
between what a source operation means and what the target operations do.

| Concept | Meaning in the model | Obligation at the boundary |
| --- | --- | --- |
| Identity and type | A local is a resolved declaration number. A scalar is a mathematical integer or a Boolean. A typed load checks its tag. | Resolve scopes, select specializations and assign stable, distinct numbers. Check assignment permissions and native widths separately. |
| State | A world holds scalar bindings, buffer headers, generation liveness, integer payloads and an ordered effect log. | Record every effect observable in the fragment, including calls, cleanups and failed operations when relevant. Numeric probe IDs name source sites. |
| Execution | An action maps one world to an outcome and a successor world. Bind runs its continuation only after success, in that successor world. Choice runs a guard and selects one arm. | Static checks also apply in runtime arms that will be skipped. A type query emits no action. |
| Control flow | A statement either succeeds or leaves via a return, labeled jump, trap, invalid operation, rejection or observation limit. Only the matching loop consumes a jump. Continue runs the post step. Break skips it. | Rule out illegal targets and escaping jumps from a deferred body before interpretation. Each loop observation counts guard evaluations. More fuel preserves every complete result. An exhausted sample cannot establish divergence. |
| Cleanup | Wrap the remaining body at the registration point. On an ordinary exit, cleanup receives the current world and the pending outcome is preserved if cleanup succeeds. Nested wrappers implement last-in, first-out order. | Choose the actual registration scope, including across compile-time selection. The model stops at a trap and makes no general promise about cleanup after a panic. |
| Delivery | A native return snapshots the scalar. A promoted named slot is read after cleanup. The model represents one slot at a time for this distinction. | Use promoted delivery for a `fn` returning owned storage, including its scalar siblings. Validate the returned storage after cleanup and separately justify any payload promotion. |
| Storage | [Generations](../proofs/VetGenerations.lean) separate logical allocation identities from addresses. Projecting a view retains a root and narrows an interval without granting ownership. Moving preserves contents under a new generation. | Supply the correct header, extent and write permission. Check conflicting loans, nested owners, cleanup, allocation failure and other allocator behavior separately. The modeled buffer operations assume successful allocation. |
| Checked access | Capture the base before evaluating an index. Use the captured length and the current heap. Normalize negative offsets mathematically. An out-of-range element traps. An expired generation is invalid even if the address is reused. | Show that the target implements this arithmetic, including at machine limits. Unchecked access, migrated native indexing and capacity-based reslicing need their own rules. |
| Evaluation phase | The selector takes a resolved demand, mode, function kind, eligibility, barrier and debug flag. Failure of a started scalar computation rejects the build. | Prove eligibility and helper correctness separately. Cache substitution assumes a hit agrees with fresh evaluation when selected. This does not certify the implementation of a cache key. |

### Proving a translation rule

1. Specify the admitted source form, its static checks and any excluded cases.
   Explain how its subexpressions are bound, typed, evaluated and cleaned up.
   Define the source operation independently of the target rewrite.
2. State the related initial worlds. `Same` requires identical outcomes and worlds
   for every initial state. `Sim R` allows different states, requires equal
   outcomes and reestablishes relation R on exit. `Agree` compares the selected
   scalar bindings and the entire heap, payloads and trace. It hides fresh
   private scalars. Renumbering generations would need a separate relation.
3. Prove preservation for the target operations. `sim_bind` and `sim_scope`
   compose local proofs even across an early exit. For example, the independent
   `probe` evaluates a conjunction by choosing its right operand only on true.
   `guard_embedding` proves agreement with the reference trace for every nested
   condition. `control_lowering` connects the full structured plan to the
   [lowered branch machine](../proofs/ThorLower.lean).
4. Separately connect real source and emitted Odin to the two sides. Record
   the accepted fragment, assumptions and evidence. Test changes to evaluation
   order, skipped work, ownership or exits that should break the claim. An
   unrecognized form stays outside that claim even if its example passes.

The general plan theorem concerns marked effects, guards, captured returns
and successful deferred marks. Its target is an abstract machine. The existing
[translation comparisons](../tests/test_translation_validation.py) check actual
generated programs on a finite input domain. The [common model tests](../tests/test_semantics.py)
also compare jumps, delivery and cleanup with native runs. Source and Odin replay
in the inventory refer only to the specific restricted readers listed there.

### Checking an expression translation

Use the development [translation validator](../tools/verify_translation.py)
with the repository compiler, Odin and Lean available. From the repository
root, save this example as `check.thor` in a temporary directory.

```odin
package main
main :: proc() {
    a := [3]int{1,2,3}
    s := a[-2:]
    i := -1
    if i in -2..<0 {
        switch s[i] {
        case >= 3: return
        case: panic("unexpected value")
        }
    }
}
```

```sh
python3 tools/verify_translation.py /path/to/check.thor --json
```

The tool checks the source, obtains a fresh AST and emits Odin into a temporary
directory. To check a saved candidate from the same source path, add
`--odin /path/to/check.odin`. The candidate is read as data. JSON lists
SHA-256 digests for both inputs, the evaluation mode and the paired source
and target operations. Each site has a zero-based, half-open source byte
`span` and a `parent_span` for the enclosing rewrite, if any. An implicit
return inserts text at an empty span. The expression it returns can have a
separate nonempty span starting at the very same byte. Exit 0 requires a nonempty match and successful Lean
replay. Exit 1 indicates a structural mismatch, 2 an unsupported input and 3
a tool, compilation or proof error. A new correct emitter shape can also cause
a mismatch. Inspect the difference before changing the reader.

| Rule | What the translation preserves |
| --- | --- |
| `expr-interval` | The value and both endpoints are saved in order, even on a lower-bound miss. Integer literal predicates can repeat only the literals. Negation applies to the whole result. |
| `index-sequence` | Read the current element or produce its exact storage location. A fixed array index can fold. Runtime signed bounds widen before normalization. The native element check excludes length. |
| `index-view` | Capture the original header or array address before evaluating either bound. Omitted bounds use zero and the original length. Preserve storage identity and permissions, including for an empty view. |
| `switch-compare` | Save the selector once, test alternatives in order and stop on the first match. A default in any position runs only on a miss. The model yields an arm identity, with zero for no matching arm and no default. |

[ThorTranslation](../proofs/ThorTranslation.lean) gives separate meanings to
the source and target operations. Operands can change the world or stop with
an error. For every accepted pair, `validated` proves equal results and final
worlds, including the heap and ordered trace. `nested` allows those equalities
to compose through operands, continuations, guarded branches and registered
cleanups. The theorem is quantified over the modeled actions. The
[replay tests](../tests/test_translation_sites.py) also execute real programs,
change emitted tokens deliberately and check rejected normalized pairs.

**Proof boundary.** The [structural reader](../tools/translation_sites.py)
uses Thor's AST spans and the original source to identify operands, then checks
the complete Odin token stream. This includes private helper bodies and their
visibility, value versus address captures, type witnesses, checked calls and
the surrounding tokens. It connects the two representations by operand site.
Lean checks the resulting pairs. The parser, Python reader, specialization,
native type conversions, sequence runtime and Odin compiler remain trusted.
The kernel does not parse these files or establish equivalence of arbitrary
Odin code. Its composition theorem requires the surrounding operations to agree.

### Checking additional passes

The [pass reader](../tools/pass_sites.py) extends the same token check.
Try these [fixtures](../tests/fixtures/translation) from the repository root.

```sh
python3 tools/verify_translation.py tests/fixtures/translation/exits.thor
python3 tools/verify_translation.py tests/fixtures/translation/optional_forward.thor
python3 tools/verify_translation.py tests/fixtures/translation/sets.thor --json
python3 tools/verify_translation.py tests/fixtures/translation/storage.thor
python3 tools/verify_translation.py tests/fixtures/translation/resolution.thor --json
python3 tools/verify_translation.py tests/fixtures/translation/phase.thor --comptime=override
```

| Stage and model | What can be replayed | Boundary of the proof |
| --- | --- | --- |
| 3 [Expressions](../proofs/ThorExpr.lean) | Inferred integer arrays, membership, spread extrema, ternaries, literal string doubling, concatenation, integer powers, like-record addition and subtraction, typed indices and half-open literal ranges | Integer operations use target-width bits. The checker assumes correct type selection, native equality and successful storage allocation. The key-list model abstracts container representation. |
| 4 [Control flow](../proofs/ThorControl.lean) | Selected value switches, skipped stores, tail expressions, lazy multi-value defaults, panic on a miss, filtered sequences and defers | Underlying command actions include failures and early exits. Tests exercise short-circuiting, named results and loops with labeled exits. A surrounding native loop still needs its own correspondence argument. |
| 5 [Storage](../proofs/ThorStorage.lean) | Single mutable scoped bindings, one temporary formatted argument and checked integer slice clones with scratch promotion | The cleanup proof starts from a live final owner. Relocation is a generation change. Tree reconstruction proves payload and identity properties given successful independent allocation. Native allocators, formatting, detachment checks and general cyclic layouts are outside this proof. |
| 6 [Resolution](../proofs/ThorResolve.lean) | Selected imports, immutability and slice qualifiers, noncapturing comparison defaults, integer callbacks, exact unary overloads, scalar aliases and a dependent result query | Erasure requires a checked source and correct permissions. Ambiguous bindings, general conversion ranking and arbitrary generic bodies need separate evidence. |
| 7 [Evaluation](../proofs/ThorPhase.lean) | Small decimal addition or multiplication, literal switches, explicit runs, optional evaluation and runtime barriers in all four modes, nested allocated singleton rows | A cache hit is equivalent to fresh evaluation given a valid entry, deterministic computation and complete input key. The tests exercise real reuse and invalidation. The abstract key theorem does not certify the implementation of dependency discovery, hashing or disk I/O. |

For `or_return`, the reader matches the attempted expression and propagation
site. The surrounding procedure supplies the failure tuple. For `set[int]`,
the reader checks nonempty literals, membership, count and destruction.
The [set proof](../proofs/ThorSets.lean) preserves the order of all key
expressions, including duplicates. It assumes a common count operation
and destruction behavior. These local checks alone cannot certify a project.

Use one checked ASCII Thor file and unambiguous bindings. Imports of the
reviewed native runtime and the intrinsic query declaration can accompany
the file. Unrelated rewrites in that file can prevent replay. The reader
checks an entire emitted unit against restricted grammars, including
the fixed pure type-checking library, lexical helper placement and uses of
generated names. A type-only rendering of an operand never counts as a
second execution site. Each recognized rewrite that needs evidence must
have exactly one corresponding site, even when two rewrites share a start.
The [regressions](../tests/test_translation_passes.py) check that every
rule linked to this replay test actually appears, execute the fixtures with
checks, with assertions disabled and with unchecked release flags, and
reject corruptions at both the Odin and normalized levels.

**Limits on composition.** An accepted file has checked local translations.
It can still contain ordinary Odin operations that passed through unchanged.
A whole-program proof would also need to establish that the reader discovered
every source operation, that unchanged code has its intended meaning and
that each consuming step satisfies the preceding step's assumptions about
types, captures, permissions, allocator state and the compilation target.
No verification tool runs during ordinary builds or vet.

## Checking a complete program

Run this from the repository root with Lean, Thor and Odin available.

```sh
python3 tools/verify_translation.py --program tests/fixtures/program/classify.thor --json
python3 tools/verify_translation.py --program tests/fixtures/program/classify.thor --comptime=required
python3 tools/verify_translation.py --program tests/fixtures/program/sign.thor
```

The first [example](../tests/fixtures/program/classify.thor) folds a literal
call to `classify(15)` in normal mode. The second command leaves it at runtime.
The [printing example](../tests/fixtures/program/sign.thor) uses a local
argument and overlapping guards. The order of the cases matters.

**Admission.** Supply a single checked ASCII file, or a directory containing
just one Thor source and no Odin siblings. The initial grammar accepts one
unary `int` function followed by `main`. Its implicit result is a switch on
its parameter with one or more comparison cases and a final default. Bounds
and results are signed decimal literals of magnitude less than 2³¹. The entry
passes a literal or a freshly bound local. It either binds the result and
asserts equality with a literal, or calls `fmt.println` on it. Names must
be distinct. Use statement boundaries as in the examples. An explicit file
checks that file as the entry, independently of unrelated sibling files.

**Meaning.** A successful kernel check establishes
[`ThorProgram.Verified`](../proofs/ThorProgram.lean) for both complete
normalized token lists in the selected mode. The source selects the first
matching value. The target saves its selector, tests guards in order and
returns through a helper. The call theorem covers every modeled argument
action. The entry theorem preserves the outcome and state for all initial
worlds and both assertion policies. The entry and printer have private
frames. The theorem specifies the complete final state, including restoration
of the caller’s bindings, the effects of printing the selected value and the
outcome of a checked assertion. Two failed lookups cannot establish this.
A translation can correctly preserve a failing assertion.

**Accounting.** The [scanner](../tools/program_accounting.py) retains
statement boundaries, normalizes one private namespace and collapses only the
reviewed type validator after a digest check. A [proposed derivation](../tools/translation_program.py)
cannot change either observed token stream. Lean renders separate source
and Odin grammars and checks equality against each full stream. The
[partition theorem](../proofs/ThorAccounting.lean) assigns each token exactly
one group and forbids empty or unsupported groups. Conversely, each token
in a group belongs at exactly one position, even if two groups or token
spellings are identical. A group may contain
multiple tokens or represent a whole trusted helper. This counts syntax,
not dynamic executions. The JSON `accounting` arrays include the role, kind,
half-open token range and byte span. Whitespace and ordinary line comments
are trivia. A virtual final semicolon can have an empty byte span.

| Kind | Obligation |
| --- | --- |
| `inherited` | The same resolved operation occurs in the same context on both sides. |
| `rewrite` | The derivation relates different syntax, such as a comparison case or a folded call. |
| `generated` | The grammar requires this helper, capture, private binding or type witness in its exact position. |
| `trusted` | The syntax is checked. A named external behavior or library implementation is assumed. |

With `--program`, exit 0 means `verified`. Exit 1 means a mismatch, 2 means
unsupported, and 3 means a compiler, tool or kernel error. There is no fallback
to site replay. Use `--odin FILE` to inspect a candidate without running it.
These outcomes concern translation equivalence. The memory verdict from
`thor vet` is independent.

**Trusted boundary.** This proof starts at checked, normalized tokens.
It relies on input selection and typing, the scanner, private-name
normalization, the pinned type-validation library, the stated scalar Odin
semantics and the native toolchain. Type witnesses are unevaluated.
The scalar callee's scratch storage and allocator context are private,
successful and restored on return. A print is modeled by an arbitrary
common action on the selected integer. The proof does not establish the
implementation of formatting, the ABI, the cache or an arbitrary imported
package. New compiler output shapes require a new derivation or review.

See the [model review](validation/translation-model.md) for cross-checks
against the language rules and the limits of each definition.

## Checking a project

Use `thor verify-translation --structure --json .` to inventory the active
application files first. This source-only check compares the frontend tree
with UTF-8 byte boundaries, checks key grouping and operand rules, and
records every operation as `[kind, start, end, parent_index]`. Ranges are
half-open. It returns `accounted` on success. It takes no Odin candidate
and does not check types, prove safety or establish behavioral equivalence.
See the [roadmap](validation/translation-roadmap.md) for the separate gates.

Use `thor verify-translation --artifacts --json .` to emit a fresh translation
and check the application file inventory, local import graph and output
byte ranges. It needs Lean and can execute compile-time code. Exit 0 here
means `accounted`. The JSON field `semantic_verdict` stays null. Use the
default project check below to ask whether a translation is verified.

Only the artifact check accepts `--profile` and `--target`. Profiles are
`checked` (default), `debug`, `release` (speed optimization), `no-assert`
and `unchecked` (speed optimization with assertions, bounds and type
assertions disabled). Choose `darwin`, `linux` or `windows` followed by
`_amd64` or `_arm64`, for example `--target linux_amd64`. This selects
files and checks emitted artifacts locally. A project requiring native
compile-time execution on another target returns `unsupported`.
Use `--comptime` to select a mode independently. Artifact checks cannot
take an `--odin` candidate.

From a built source checkout with Python 3.10+ and Lean on PATH (last
tested with Lean 4.37.0), run

```sh
./thor verify-translation examples/comptime_modes
./thor verify-translation examples/imports --json
./thor verify-translation examples/scoped_owners
./thor verify-translation tests/fixtures/composition/project --json
./thor verify-translation tests/fixtures/composition/diamond --json
./thor verify-translation tests/fixtures/composition/deep_diamond --comptime=aggressive --json
./thor verify-translation tests/fixtures/composition/fields --json
./thor verify-translation tests/fixtures/composition/iterations --json
./thor verify-translation tests/fixtures/composition/owners/main.thor
./thor verify-translation examples/comptime_modes --comptime=required
./thor verify-translation tests/fixtures/composition/nested --comptime=required --json
```

Omit the path to check the current directory. The verifier checks one host
configuration and one of `normal`, `required`, `aggressive` or `override`.
It may execute ordinary Thor compile-time work during compilation. Use it
on sources you trust. Supply `--odin PATH` to compare a candidate file or
a directory mirroring the generated package tree. Candidates are read as
data. Normal builds do not invoke Python or Lean for this check.

**Replay a saved translation.** Use a dedicated output directory outside
the source tree. `--certificate` is a switch for the producer and takes
the directory for the checker. Use the same host and `--comptime` mode.

```sh
./thor transpile examples/implicit_returns --certificate --output-dir /tmp/thor-example
./thor verify-translation examples/implicit_returns --certificate /tmp/thor-example --json
```

The producer may execute compile-time work. Saved replay parses both files
and runs the checker without triggering lowering or executing the project.
A well-typed input is a premise. Use `thor check` separately to check types.
The [current scope](validation/translation-certificates.md#saved-control-certificates)
requires default checked flags and a complete linked derivation. An emitted
file alone carries no verification claim.

| Exit | Status | What to do |
| --- | --- | --- |
| 0 | `verified` | Read the theorem, assumptions and per-file hashes and accounting in `--json`. The result applies to this translation. |
| 1 | `mismatch` | Inspect the first differing group and token, or the listed discrepancy in the project inventory. Check the selected mode and reduce the example. |
| 2 | `unsupported` | The model cannot cover the indicated construct or configuration. Use a smaller standalone reproducer or extend the grammar. |
| 3 | `malformed`, `timeout`, `error` | Check the evidence format, time limit or compiler and kernel environment. |

Saved replay always uses the linked project grammar. It cannot be combined
with a candidate, an artifact profile, structure-only checks or a different target.

For fresh project checks, the verifier chooses the closed classifier theorem above when its source
grammar applies. Otherwise it tries the [project grammar](../tools/translation_flow.py).
It never falls back to accepting a few matching sites. An unsupported result
says nothing about whether the program compiles or is memory safe.

**Project boundary.** A directory selects package `main` and its supported
dependencies below the entry directory. Two packages can import the same
sibling, as in the [diamond fixture](../tests/fixtures/composition/diamond/main.thor).
Dependencies must precede their users in the checked package order.
A single-file entry is explicit. The reader accepts `#+vet no_alloc` and
`@(no_alloc)` on a procedure. An inherited Odin file must fit the declaration
grammar, have no imports and remain byte-identical. Excluded files must
remain excluded with unchanged bytes. The [nested diamond](../tests/fixtures/composition/deep_diamond)
uses two packages with the same final directory name, explicit aliases,
parent-relative paths and a shared Thor/Odin dependency. An implicit
qualifier follows the final directory component. Full package paths
identify providers. Active directives outside the checked subset,
dependencies outside the entry directory and ambiguous identities
still require additional evidence.
The reader recognizes simple relative packages
and a [fixed set of library paths](../tools/translation_flow.py). Recognition
of an import does not establish that its entire API is modeled.
The [linked example](../tests/fixtures/composition/linked/main.thor) combines a forward declaration, a folded call into another file and a package import.
The reader checks the discovered source list and the complete set of
generated Odin files, including the type-query shim when selected.

**Library calls.** [Imports](../examples/imports/demo.thor) exercises
file-local wildcard and selected calls, shadowing and a default comparator.
[Scoped owners](../examples/scoped_owners/main.thor) combines clone, growth,
an integer comprehension and cleanup. Other supported forms include a
multi-result [fallback](../examples/or-else-lists/or_else_lists.thor),
an [array literal](../examples/no_alloc/demo.thor), a checked
[slice endpoint](../examples/no_alloc_io/demo.thor) and simple owned
[interpolation](../examples/publish/main.thor). In project JSON, `files`
lists the checked application translations. `trusted_runtime` records the
source and output hashes of accompanying runtime units when present.
Supply only the application files to `--odin`. The verifier obtains
runtime support from the fresh build.

Both the closed program and linked project JSON include
[interface evidence](validation/translation-model.md#libraries-and-external-interfaces).
The kernel checks the ordered imports and trusted parts of each ledger.
Use `interfaces.bindings` for the operation contracts and
`interfaces.trees` for runtime and SDK source identities. The structural
report also records foreign call obligations. Even a matched Raylib window
protocol still requires a trusted foreign implementation.

**What verified means.** [ThorLink.project](../proofs/ThorLink.lean)
requires a real `main` body, unique package-qualified declarations, a
consistent mode, resolved package imports and both token partitions for
every admitted file. The model equates source and target outcomes and
states for all finite call and loop depths, given the same resolved
environment. Thus any property already established about those source
observations carries over to the target. This includes modeled heap
properties. A successful translation check alone supplies no source
safety judgment. `thor vet` and this command answer different questions.

[Expression and control-flow composition](validation/translation-model.md#expression-and-control-flow-composition)
describes the typed plan theorem, the supported source forms and which
observations are checked separately against actual native executions.

Read `resolution`, `interfaces`, `excluded` and `buffer_safety` in the linked
project report. For example, the [owners fixture](../tests/fixtures/composition/owners/main.thor)
checks an independently allocated copy, later writes through the original
owner and cleanup of both buffers. In the [nested clone](../tests/fixtures/composition/cut_clone/main.thor),
the copy must use the saved start and length of the innermost slice.
When both `buffer_safety.status` and `buffer_safety.vet_projection` are
`checked`, the [joint theorem](validation/translation-model.md#ownership-evidence-and-its-limits)
also checks bounds and ownership for this entry. A pending extra check leaves the
corresponding assumption in place. See the [separate checks](validation/translation-model.md#separate-checks-on-a-linked-project)
for exact conditions and a batch replay command.

In [nested compile-time evaluation](../tests/fixtures/composition/nested/main.thor),
the argument to `#run` includes another eligible `fn` call. Its folded value
has to match even in required mode. A call in the emitted type witness
does not execute again. A similar call outside a required expression
can remain at runtime.

The [model review](validation/translation-model.md#project-proof-boundary)
lists the precise supported operations and remaining assumptions. A kernel
proof here starts from normalized syntax and a proposed interpretation of
shared native operations. It does not independently derive the entire Odin
type environment, parsing, name resolution or native execution.

## Inventory format

In `semantics.json` schema 1, `rules` is an ordered list. Each record requires
a stable `id`, `section`, normative `rule` and nonempty `tests` of fully qualified
test IDs. Optional `feature` links a README heading. Multiple obligations may
share one heading. `bounded` identifies a finite `domain` and the exact
`tests` covering it. Each `lean` entry identifies a `definition`, theorem
`claims` and their `scope`. Optional `validation` gives the replay `mode`
(`source`, `odin`, `program` or `project`) and a specific linked `test`. These dimensions overlap.
Absence means no claim. The inventory contains no cached pass status.

## Recheck or extend

Edit `docs/semantics.json`, including the example anchor for each tour feature.
Keep the introduction in this file. Regenerate the following sections with
`python3 tools/check_semantics.py --write`. Do not edit generated text directly.
Run the checks from a built checkout with Lean installed.

```sh
python3 tools/check_semantics.py
python3 tools/check_semantics.py --run
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
```

<!-- Generated from semantics.json by tools/check_semantics.py -->

## Program and names

### program-selection

Fix the entry, command, target, build tags, defines, collection roots, flags and source snapshot before resolving names. Select files by native rules including explicit test tags. Inactive declarations contribute no executable effects. Changing a relevant selection input invalidates derived facts.

**Reject the derivation if**  active, excluded or reachable files differ for the same entry, target, tags, project name or test mode.

[source_discovery](../tests/test_source_discovery.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py)

**Project replay** (`program-selection/closure`)  One selected root, one compile-time mode, unique package-qualified declarations, acyclic aliased root and sibling imports and a main entry. Host selection and file identity are trusted. `ThorLink.Linked` · `ThorLink.entry` · `ThorLink.project`

**Model theorem** (`program-selection/tags`)  Nonempty build groups over the system and architecture axes. Filename matching, file discovery, project names and header parsing are tested separately. `ThorSyntax.selected` · `ThorSyntax.all_lines` · `ThorSyntax.exclusion`

**Project replay** (`program-selection/dependencies`)  Local imports from the root or between sibling packages must point to present lower-ranked packages. Shared dependencies have a single checked inventory. Native Odin members in this fragment must remain byte identical. `ThorLink.edges` · `ThorLink.decreases` · `ThorLink.entry` · `ThorLink.project`

**Project replay** (`program-selection/controls`)  Saved checked-host translations require a whole-workspace derivation and all expected control sites in order. Source selection, byte decoding, positions, parsing and resolution remain host obligations. See the [certificate scope](validation/translation-certificates.md). `ThorCertificate.validate` · `ThorCertificate.complete` · `ThorCertificate.expansions` · `ThorCertificate.preserve`

**Odin replay** (`program-selection/package-members`)  For a supplied directory listing and host pair, a disabled suffix cannot be active. An excluded member with matching selection retains its exact bytes. This covers the closed selector grammar. `ThorPackage.classify` · `ThorPackage.inactive_suffix` · `ThorPackage.retained`

**Open obligations**

- `program-selection/extent` Resolve filename constraints, overlays, collections and build flags on every host.
- `program-selection/interaction` Compose inactive files, generated packages and separate test roots.

### program-odin

Native `.odin` files retain Odin syntax and semantics. For unchanged Odin constructs preserve accepted types, aliases, control flow and all native ordering constraints. Disambiguate collisions with Thor syntax through `migrate`. Apply the result per source file, including dependencies and compile-time helpers.

**Reject the derivation if**  a native region changes token meaning, selected binding, evaluation policy, calling convention or effect.

[extension_contracts](../tests/test_extension_contracts.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_package](../tests/test_translation_package.py)

**Whole-program replay** (`program-odin/partition`)  Every position in each admitted normalized stream has exactly one owner. Both streams must match their entire ordered grammar. `ThorAccounting.Covers` · `ThorAccounting.partition` · `ThorAccounting.slot` · `ThorAccounting.exactly_one` · `ThorAccounting.no_gap`

**Whole-program replay** (`program-odin/classifier`)  Single-file integer classifier with a comparison switch and a checked assertion or one printed result. Includes unchanged main code, type-only uses and trusted support declarations. `ThorProgram.Verified` · `ThorProgram.program` · `ThorProgram.certify` · `ThorProgram.assertion_result` · `ThorProgram.printed`

**Project replay** (`program-odin/package`)  Two complete normalized streams per admitted file. Folded dependencies must occur in the same package. Inherited statements have a common interpretation in a resolved environment. `ThorLink.AcceptedIn` · `ThorLink.certify` · `ThorLink.project`

**Project replay** (`program-odin/interfaces`)  The linked and closed-program kernels check the ordered trusted parts and imports of each source and target ledger. Package identities, the SDK and native implementations remain trusted. `ThorInterfaces.uses` · `ThorInterfaces.recorded` · `ThorInterfaces.cut`

**Model theorem** (`program-odin/foreign`)  Resolved actuals and authority for each declared mode, including exact argument order and exclusive consumption. The window protocol uses an early return on failed readiness. Native behavior remains external. `ThorForeign.accepts` · `ThorForeign.checked` · `ThorForeign.guarded` · `ThorForeign.split_path` · `ThorForeign.inside_frame`

**Project replay** (`program-odin/members`)  Within the linked fragment, every active application member is paired with a checked bundle for its full package path. Source and output paths are unique including excluded members. Native tokens agree. Directory enumeration and byte decoding are external. `ThorWorkspace.Checked` · `ThorWorkspace.inventory` · `ThorWorkspace.names` · `ThorWorkspace.project`

**Project replay** (`program-odin/edges`)  Separate application graph theorem. The ordered direct local edges and package declarations agree. Generated local aliases repeat an existing provider. Extraction, target selection, external packages and procedure behavior are outside this judgment. `ThorWorkspace.Closed` · `ThorWorkspace.edges` · `ThorWorkspace.compose`

**Project replay** (`program-odin/intervals`)  Each application output byte offset belongs to exactly one half-open interval, including at block seams. This checks endpoints supplied to Lean. The labels, bytes and the semantic content of each interval are separate obligations. `ThorWorkspace.chain` · `ThorWorkspace.join` · `ThorWorkspace.partition` · `ThorWorkspace.complete`

**Project replay** (`program-odin/folded`)  Qualified folded integer calls use exact single-return proc bodies and per-file aliases on each leg. Preservation is conditional on the linked model, including range checks at each intermediate step. This fragment excludes side effects and arbitrary compile-time execution. `ThorFlow.Route.eval` · `ThorFlow.route_step` · `ThorFlow.route_eval` · `ThorFlow.folded_arguments`

**Odin replay** (`program-odin/package-images`)  Each source member has one corresponding path and exact reconstructed image in the checked listing, including identical bytes for admitted native members. Each active image is tied to a typed plan for that exact source file. Assumes faithful directory enumeration. `ThorPackage.covers` · `ThorPackage.coverage` · `ThorPackage.active_image`

**Open obligations**

- `program-odin/extent` Prove identity for inherited Odin syntax and bindings after interleaving rewrites.
- `program-odin/interaction` Compose shared native SDK files, metadata and per-file migration policies.

### program-migration

Migration may rename a colliding declaration and all its references. Preserve original type and generic parameter names in reflection. Retain native indexing and slicing in converted files, even beside new Thor source in the same package. Compare under the same target configuration.

**Reject the derivation if**  a renamed collision captures a use, changes reflected identity or loses the file's bounds policy.

[extension_contracts](../tests/test_extension_contracts.py)

**Open obligations**

- `program-migration/extent` Preserve native names and generic parameter names in reflection through collision renames.
- `program-migration/interaction` Preserve bounds defaults after migrating a subset of a package.

### names-scope

Resolve each reference in its original lexical environment. Generated helpers, imports, temporaries and labels must avoid capture in either direction. Evaluate a local initializer before introducing the local binding. Preserve distinct declarations under shadowing and specialization.

**Reject the derivation if**  a use resolves before its declaration is visible, across the wrong scope, or to a different or ambiguous definition.

[imports](../tests/test_imports.py) · [branch_locations](../tests/test_branch_locations.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [translation_frontend](../tests/test_translation_frontend.py) · [translation_frames](../tests/test_translation_frames.py) · [translation_bodies](../tests/test_translation_bodies.py) · [translation_scope](../tests/test_translation_scope.py) · [translation_parser](../tests/test_translation_parser.py) · [translation_cache](../tests/test_translation_cache.py) · [translation_unified](../tests/test_translation_unified.py)

**Source replay** (`names-scope/bindings`)  Binding and use offsets of the admitted single-file function fragment. `ThorBindings.Resolved` · `ThorBindings.complete`

**Model theorem** (`names-scope/private`)  Typed scalar bindings after resolution. A fresh private write preserves all public observations. `ThorSemantics.assign` · `ThorSemantics.read_after_assign` · `ThorSemantics.private_temp`

**Odin replay** (`names-scope/resolution-replay`)  Scalar aliases are expanded before choosing a unique exact unary overload. Ambiguous or shadowed bindings are outside the reader. `ThorResolve.source` · `ThorResolve.fresh` · `ThorResolve.unique` · `ThorResolve.replay`

**Model theorem** (`names-scope/blocks`)  Declaration numbers are distinct. Scalar caller frames are restored after a call. Writes to outer declarations survive lexical exit. `ThorCore.block` · `ThorCore.outer` · `ThorCore.returned`

**Project replay** (`names-scope/calls`)  Equality at every call depth and specialization in a shared resolver. Native lexical resolution and unique private names are assumptions. `ThorLink.execute` · `ThorLink.calls`

**Project replay** (`names-scope/references`)  For paired reference lists with supplied lexical frames, every use must select the same single declaration. The reader supplies visibility, imported exports and correspondence after private helper removal. `ThorNames.checks` · `ThorNames.initializer` · `ThorNames.shadow` · `ThorNames.ambiguity` · `ThorNames.fresh` · `ThorNames.resolved` · `ThorNames.references`

**Project replay** (`names-scope/nominal`)  Canonical type identity, reflected spellings, nested fields and layouts for the supplied target atoms. An outer fn permission can be erased only at a separately checked header. Nested callback types remain significant. `ThorIdentity.equal` · `ThorIdentity.preserved` · `ThorIdentity.aliases` · `ThorIdentity.nominal` · `ThorIdentity.specialize` · `ThorIdentity.field_names` · `ThorIdentity.empty_aliases` · `ThorIdentity.outer_layout` · `ThorIdentity.outer_parameters`

**Project replay** (`names-scope/canonical`)  Nominal enum indices, inline capacities, bit sets, tagged payloads and recursive pointer headers. Native scalar sizes and representation choices remain ABI premises. `ThorIdentity.measureCanonical` · `ThorIdentity.canonical_once` · `ThorIdentity.index_identity` · `ThorIdentity.capacity_identity` · `ThorIdentity.recursive_header` · `ThorIdentity.promotion`

**Project replay** (`names-scope/recursive`)  A recursive pointer back edge keeps the ordered argument types. Identical header sizes do not make two specialized nominal records equal. The reader checks that cycles pass through indirection. `ThorIdentity.measureCanonical` · `ThorIdentity.recursive_instance`

**Project replay** (`names-scope/packed`)  Aligned and packed structures, raw unions and bit field widths retain their representation. Check reader layout predictions against Lean for resolved bindings, with explicit absence when a representation remains open. `ThorIdentity.measureCanonical` · `ThorIdentity.representation_identity` · `ThorIdentity.packed_step`

**Odin replay** (`names-scope/place-bytes`)  Both byte streams independently determine the same declaration names, frame boundaries, typed parameter order, slot references and ordered operand trees in the direct ASCII place grammar. Assumes a checked source. This does not evaluate the operations. `ThorInput.accepts` · `ThorInput.paired` · `ThorInput.determined`

**Source replay** (`names-scope/place-resolution`)  Stack lookup for one name returns the nearest match and any successful lookup identifies a declared local with that spelling. `ThorInput.resolve` · `ThorInput.nearest` · `ThorInput.declared`

**Odin replay** (`names-scope/package-operands`)  Each event operand has an integer derivation from the visible slots and file signature environment. Each callable name in that environment has a matching signature among the resolved bindings. `ThorPackage.soundPlan` · `ThorPackage.typed`

**Project replay** (`names-scope/expression-layout`)  For the checked integer and slice expression grammar, resolve the nearest declaration across frames and derive a duplicate-free first-use order including slice and writer identities. `ThorExprScope.layout` · `ThorExprScope.prepend` · `ThorExprScope.scopes` · `ThorExprScope.shadow` · `ThorExprScope.member` · `ThorExprScope.distinct` · `ThorExprScope.order` · `ThorExprScope.captures` · `ThorExprScope.typed` · `ThorExprScope.source`

**Model theorem** (`names-scope/role-ancestry`)  On any parent-before-child wire table, relate the bounded ancestry walk to the strict parent closure and characterize equal-span candidate priority and fallback. `ThorFrontRoles.Below` · `ThorFrontRoles.sound` · `ThorFrontRoles.complete` · `ThorFrontRoles.eligible` · `ThorFrontRoles.descendant` · `ThorFrontRoles.first` · `ThorFrontRoles.fallback`

**Model theorem** (`names-scope/visibility`)  Candidate eligibility given binder-region, initializer, field, ordering and file facts. Generate the shipping visibility predicate from this Boolean policy. `ThorFrontPolicy.policy` · `ThorFrontPolicy.complete` · `ThorFrontPolicy.distinct` · `ThorFrontPolicy.correct`

**Model theorem** (`names-scope/frame-selection`)  Nearest eligible active declaration for arbitrary ordered lexical buckets. Check both generated Rust artifacts for drift. Frame construction and package fallbacks remain separate. `ThorFrontLookup.search` · `ThorFrontLookup.installed` · `ThorFrontLookup.ranked` · `ThorFrontLookup.admissible` · `ThorFrontLookup.scan` · `ThorFrontLookup.first` · `ThorFrontLookup.missing` · `ThorFrontLookup.shadow` · `ThorFrontLookup.fallthrough`

**Model theorem** (`names-scope/operand-links`)  Derive ordered local capture slots without supplied binding answers for every typed operand of every file accepted by the ThorInput grammar. `ThorFrontUses.links` · `ThorFrontUses.slots` · `ThorFrontUses.count` · `ThorFrontUses.typed` · `ThorFrontUses.found` · `ThorFrontUses.aligned` · `ThorFrontUses.derived` · `ThorFrontUses.captures`

**Source replay** (`names-scope/observer-links`)  Check the ordered local operand use positions, declaration offsets and types against an independent read of source in the supported expression grammar. Section bounds must be immediate. `ThorFrontReplay.accepts` · `ThorFrontReplay.nearest` · `ThorFrontReplay.original` · `ThorFrontReplay.complete` · `ThorFrontReplay.exactRows` · `ThorFrontReplay.different`

**Model theorem** (`names-scope/scope-tags`)  Classify every concrete tag from the compiler grammar, with context-sensitive wrapper blocks and compile-time cases. Generate the exhaustive Rust opening match, overlay targets and header policies. `ThorFrontSyntax.opens` · `ThorFrontSyntax.unique` · `ThorFrontSyntax.noMatrix` · `ThorFrontSyntax.block` · `ThorFrontSyntax.arm` · `ThorFrontSyntax.other` · `ThorFrontSyntax.visible` · `ThorFrontSyntax.partition` · `ThorFrontSyntax.overlayCoverage` · `ThorFrontSyntax.unionScope` · `ThorFrontSyntax.passiveScope`

**Model theorem** (`names-scope/scope-chains`)  For every ordered syntax table, prove compressed frame traversal equals lexical ancestry and nearest lookup with the same ordered candidates. `ThorFrontFrames.build` · `ThorFrontFrames.installed` · `ThorFrontFrames.smaller` · `ThorFrontFrames.size` · `ThorFrontFrames.retained` · `ThorFrontFrames.built` · `ThorFrontFrames.exactEntry` · `ThorFrontFrames.compressed` · `ThorFrontFrames.nearest`

**Model theorem** (`names-scope/feature-rows`)  For projected Odin features, preserve row identity and ancestry through target selection and role overrides. Excludes pure and layout flags. `ThorFrontOverlay.applyAll` · `ThorFrontOverlay.exactTarget` · `ThorFrontOverlay.priority` · `ThorFrontOverlay.untouched` · `ThorFrontOverlay.runOperand` · `ThorFrontOverlay.switchSelector` · `ThorFrontOverlay.shape` · `ThorFrontOverlay.preserved` · `ThorFrontOverlay.stable` · `ThorFrontOverlay.order` · `ThorFrontOverlay.lookup`

**Source replay** (`names-scope/packet-bindings`)  Check byte spellings of identifiers and derive binding buckets, scopes and references from an ordered single-file packet. Includes aggregate parameters, poly binders, by-reference iterators and direct record members promoted by using parameters. Assumes supplied syntax, roles and activation. Chained promotions and cross-package lookup remain outside this projection. `ThorFrontResolve.observe` · `ThorFrontResolve.validRow` · `ThorFrontResolve.ordered` · `ThorFrontResolve.selected` · `ThorFrontResolve.firstBinding` · `ThorFrontResolve.directFirst` · `ThorFrontResolve.exact` · `ThorFrontResolve.different` · `ThorFrontResolve.observed` · `ThorFrontResolve.aggregateField` · `ThorFrontResolve.polyOwner` · `ThorFrontResolve.classified` · `ThorFrontResolve.enumerate_eq` · `ThorFrontResolve.matchingFrame` · `ThorFrontResolve.matchingSearch`

**Source replay** (`names-scope/source-ranges`)  For a successful byte replay of integer aliases and nested typed ranges, uniquely determine the ordered parser row projection and use links from source, including scope restoration and decimal or identifier bounds. No totality claim. `ThorFrontRange.agrees` · `ThorFrontRange.namedBound` · `ThorFrontRange.shadows` · `ThorFrontRange.other` · `ThorFrontRange.certified` · `ThorFrontRange.unique`

**Model theorem** (`names-scope/body-frames`)  Lexical lookup inside a procedure. Enter blocks with inherited bindings, admit later shadowing after initializer lookup, separate siblings and reject duplicate locals in one frame. `ThorFrontScope.declare` · `ThorFrontScope.inherited` · `ThorFrontScope.shadows` · `ThorFrontScope.unrelated` · `ThorFrontScope.duplicate` · `ThorFrontScope.isolated`

**Source replay** (`names-scope/parser-packet`)  Derive projected packets with exact byte offsets for selected UTF-8 identifiers, escaped strings, raw strings, rune literals, declarations, signatures, callback defaults, compound statements, typed iteration, switch cases, expressions and selected type forms. Check ordered roles, overlays, edits, frames and links. Includes numeric and interpolation transitions, infix continuation for a fixed subparser, earlier parents for arbitrary constructed trees and file assembly for scanned declarations whose local readers consume their inputs. Checks Thor and common Odin mode metadata. Does not prove every native grammar production has a derivation. Single-file default configuration replay handles boolean literals and decimal config equality. The source derivation covers named type applications, matrices, bit fields, sets, aggregate definitions and literals, callbacks, nested procedures, contextual operators, interpolation, comprehensions, iteration and switches. Header, scanner, token preparation and interpolation trace results admit converse proofs. File selection is characterized exactly relative to the local declaration reader. The independent direction derives the outer nesting and declaration budgets from nonempty source pieces with finite grammar derivations. Comment gaps and metadata attachment have converse proofs relative to the block-comment reader, edit classification and source packet. Native equivalence is tested on examples. Calling conventions, where clauses, procedure tags, inferred defaults and grouped file bindings compose for the represented signatures, types and expressions. The modeled common-syntax predicate is equivalent to a per-declaration structural restriction before adding comments or exporting rows. Shared files derive dialect routing and position evidence from the same scan, token gaps and syntax witnesses. `ThorFrontParse.checks` · `ThorFrontLex.bounded` · `ThorFrontLex.present` · `ThorFrontLex.ranges` · `ThorFrontLex.classification` · `ThorFrontLex.encoded` · `ThorFrontLex.rangeBoundary` · `ThorFrontLex.rangeTail` · `ThorFrontLex.decimalTail` · `ThorFrontLex.fractional` · `ThorFrontLex.countUnits` · `ThorFrontLex.fieldsTotal` · `ThorFrontLex.richToken` · `ThorFrontLex.validLine` · `ThorFrontLex.exact` · `ThorFrontLex.valid` · `ThorFrontParse.installed` · `ThorFrontParse.separated` · `ThorFrontParse.adjacent` · `ThorFrontParse.tailValid` · `ThorFrontParse.spellPair` · `ThorFrontParse.joinValid` · `ThorFrontParse.lexeme` · `ThorFrontParse.parent` · `ThorFrontParse.childRoot` · `ThorFrontParse.earlierAppend` · `ThorFrontParse.emitEarlier` · `ThorFrontParse.forestEarlier` · `ThorFrontParse.emitOrdered` · `ThorFrontParse.continuedSpelling` · `ThorFrontParse.packetOrdered` · `ThorFrontParse.sequenceTotal` · `ThorFrontParse.sourceTotal` · `ThorFrontParse.route` · `ThorFrontParse.forcedOdin` · `ThorFrontParse.fileOrdered` · `ThorFrontParse.branchBoundary` · `ThorFrontParse.association` · `ThorFrontParse.weaker` · `ThorFrontParse.consumes` · `ThorFrontParse.sound` · `ThorFrontParse.enough` · `ThorFrontParse.deterministic` · `ThorFrontParse.nativeStep` · `ThorFrontParse.origin` · `ThorFrontParse.unique` · `ThorFrontParse.allParents` · `ThorFrontParse.sourceRows` · `ThorFrontParse.afterHeader` · `ThorFrontGrammar.code` · `ThorFrontGrammar.lexicalTotal` · `ThorFrontGrammar.selected` · `ThorFrontGrammar.imported` · `ThorFrontGrammar.reposition` · `ThorFrontGrammar.picked` · `ThorFrontGrammar.group` · `ThorFrontGrammar.declared` · `ThorFrontGrammar.registered` · `ThorFrontGrammar.stopAtom` · `ThorFrontGrammar.stopExpr` · `ThorFrontGrammar.scalarAtom` · `ThorFrontGrammar.scalarExpr` · `ThorFrontGrammar.constantItem` · `ThorFrontGrammar.binderHead` · `ThorFrontGrammar.typeNameRead` · `ThorFrontGrammar.formalHead` · `ThorFrontGrammar.formalRead` · `ThorFrontGrammar.formalLength` · `ThorFrontGrammar.signatureRead` · `ThorFrontGrammar.lastExpr` · `ThorFrontGrammar.explicitRead` · `ThorFrontGrammar.implicitRead` · `ThorFrontGrammar.oneReturn` · `ThorFrontGrammar.endingAppend` · `ThorFrontGrammar.returnBlock` · `ThorFrontGrammar.procedureRead` · `ThorFrontGrammar.actualsRead` · `ThorFrontGrammar.subscriptRead` · `ThorFrontGrammar.notExpected` · `ThorFrontGrammar.noComprehension` · `ThorFrontGrammar.elementsRead` · `ThorFrontGrammar.elementTypeRead` · `ThorFrontGrammar.delimitedRead` · `ThorFrontGrammar.generatorRead` · `ThorFrontGrammar.generatedValueRead` · `ThorFrontGrammar.generatedBindingsRead` · `ThorFrontGrammar.generatedSourceRead` · `ThorFrontGrammar.collectionTreeRead` · `ThorFrontGrammar.postRead` · `ThorFrontGrammar.infixRead` · `ThorFrontGrammar.operatorRead` · `ThorFrontGrammar.formatTraceRead` · `ThorFrontGrammar.widthStep` · `ThorFrontGrammar.valueStep` · `ThorFrontGrammar.formattedStep` · `ThorFrontGrammar.formatClose` · `ThorFrontGrammar.interpolationRead` · `ThorFrontGrammar.traceComplete` · `ThorFrontGrammar.interpolationExact` · `ThorFrontGrammar.interpolationUnique` · `ThorFrontGrammar.embeddedRead` · `ThorFrontGrammar.atomRead` · `ThorFrontGrammar.labelsRead` · `ThorFrontGrammar.armsRead` · `ThorFrontGrammar.valueChoiceRead` · `ThorFrontGrammar.evalRead` · `ThorFrontGrammar.Head.choice` · `ThorFrontGrammar.choiceRead` · `ThorFrontGrammar.Head.scalar` · `ThorFrontGrammar.nonemptyHead` · `ThorFrontGrammar.primaryStart` · `ThorFrontGrammar.expressionRead` · `ThorFrontGrammar.noLiteral` · `ThorFrontGrammar.termRead` · `ThorFrontGrammar.exprFuel` · `ThorFrontGrammar.exprValuesRead` · `ThorFrontGrammar.readExprValues` · `ThorFrontGrammar.readValues` · `ThorFrontGrammar.plainStmt` · `ThorFrontGrammar.returnRead` · `ThorFrontGrammar.simpleBinding` · `ThorFrontGrammar.bindRead` · `ThorFrontGrammar.expressionStmt` · `ThorFrontGrammar.simpleAssignment` · `ThorFrontGrammar.assignmentRead` · `ThorFrontGrammar.switchStmt` · `ThorFrontGrammar.sentenceRead` · `ThorFrontGrammar.rowsRead` · `ThorFrontGrammar.compoundRead` · `ThorFrontGrammar.bindersRead` · `ThorFrontGrammar.defaultExpr` · `ThorFrontGrammar.plainDefault` · `ThorFrontGrammar.defaultRead` · `ThorFrontGrammar.anonymousRead` · `ThorFrontGrammar.modeRead` · `ThorFrontGrammar.layoutRead` · `ThorFrontGrammar.typeApplicationRead` · `ThorFrontGrammar.namedTypeRead` · `ThorFrontGrammar.conventionRead` · `ThorFrontGrammar.slotRead` · `ThorFrontGrammar.slotsRead` · `ThorFrontGrammar.resultFields` · `ThorFrontGrammar.fieldSpan` · `ThorFrontGrammar.signatureUsing` · `ThorFrontGrammar.recordFieldRead` · `ThorFrontGrammar.recordFieldsRead` · `ThorFrontGrammar.variantListRead` · `ThorFrontGrammar.bitMemberRead` · `ThorFrontGrammar.bitMembersRead` · `ThorFrontGrammar.typeRead` · `ThorFrontGrammar.signatureTotal` · `ThorFrontGrammar.membersRead` · `ThorFrontGrammar.memberBlock` · `ThorFrontGrammar.testRead` · `ThorFrontGrammar.loopRead` · `ThorFrontGrammar.loopVarRead` · `ThorFrontGrammar.iterationRead` · `ThorFrontGrammar.collectionRead` · `ThorFrontGrammar.armBodyRead` · `ThorFrontGrammar.branchesRead` · `ThorFrontGrammar.statementSwitchRead` · `ThorFrontGrammar.headerStmtRead` · `ThorFrontGrammar.clauseSplit` · `ThorFrontGrammar.prologueRead` · `ThorFrontGrammar.countedRead` · `ThorFrontGrammar.typeChoiceRead` · `ThorFrontGrammar.compileChoiceRead` · `ThorFrontGrammar.labelsExact` · `ThorFrontGrammar.tagsExact` · `ThorFrontGrammar.conditionsRead` · `ThorFrontGrammar.callingRead` · `ThorFrontGrammar.procedurePrefix` · `ThorFrontGrammar.procedureValueRead` · `ThorFrontGrammar.explicitTypeRead` · `ThorFrontGrammar.inlineRead` · `ThorFrontGrammar.commandRead` · `ThorFrontGrammar.codeBlockRead` · `ThorFrontGrammar.routineRead` · `ThorFrontGrammar.initializerTotal` · `ThorFrontGrammar.initializerRead` · `ThorFrontGrammar.libraryRead` · `ThorFrontGrammar.foreignRead` · `ThorFrontGrammar.whenRead` · `ThorFrontGrammar.attributeRead` · `ThorFrontGrammar.entryRead` · `ThorFrontGrammar.decorationsRead` · `ThorFrontGrammar.bareSignature` · `ThorFrontGrammar.signatureDeclaration` · `ThorFrontGrammar.composedDeclaration` · `ThorFrontGrammar.variableSimple` · `ThorFrontGrammar.variableRead` · `ThorFrontGrammar.regionRead` · `ThorFrontGrammar.sequence` · `ThorFrontGrammar.source` · `ThorFrontGrammar.tagWidth` · `ThorFrontGrammar.preambleOffset` · `ThorFrontGrammar.pairSpec` · `ThorFrontGrammar.thirdSpec` · `ThorFrontGrammar.groupRead` · `ThorFrontGrammar.lineRead` · `ThorFrontGrammar.groupedAll` · `ThorFrontGrammar.linesAll` · `ThorFrontGrammar.sourceGrammar` · `ThorFrontGrammar.headerRead` · `ThorFrontGrammar.headerSpan` · `ThorFrontGrammar.inactiveSource` · `ThorFrontGrammar.activeSource` · `ThorFrontGrammar.richPrefix` · `ThorFrontGrammar.recoverCode` · `ThorFrontGrammar.recoverQuoted` · `ThorFrontGrammar.lexicalComplete` · `ThorFrontGrammar.scanExact` · `ThorFrontGrammar.headerComplete` · `ThorFrontGrammar.headersExact` · `ThorFrontGrammar.prepareExact` · `ThorFrontGrammar.prepareRejected` · `ThorFrontGrammar.preparedUnique` · `ThorFrontGrammar.preparedSource` · `ThorFrontGrammar.entriesMap` · `ThorFrontGrammar.entriesFit` · `ThorFrontGrammar.entriesRead` · `ThorFrontGrammar.entriesComplete` · `ThorFrontGrammar.entriesExact` · `ThorFrontGrammar.syntaxRead` · `ThorFrontGrammar.fileEvidenceSound` · `ThorFrontGrammar.recoverSyntax` · `ThorFrontGrammar.selectionExact` · `ThorFrontGrammar.selectionFromGrammar` · `ThorFrontGrammar.configuredRows` · `ThorFrontGrammar.odinImports` · `ThorFrontGrammar.uniqueScan` · `ThorFrontGrammar.gapStep` · `ThorFrontGrammar.blockDecreases` · `ThorFrontGrammar.commentDecreases` · `ThorFrontGrammar.triviaExact` · `ThorFrontGrammar.gapsExact` · `ThorFrontGrammar.markExact` · `ThorFrontGrammar.marksExact` · `ThorFrontGrammar.positionsExact` · `ThorFrontGrammar.detailedOrigin` · `ThorFrontGrammar.detailedUnique` · `ThorFrontGrammar.detailedFromGrammar` · `ThorFrontGrammar.detailedExact` · `ThorFrontGrammar.decorationSize` · `ThorFrontGrammar.memberBudget` · `ThorFrontGrammar.regionBudget` · `ThorFrontGrammar.pieceBudget` · `ThorFrontGrammar.fileFromPieces` · `ThorFrontGrammar.localShared` · `ThorFrontGrammar.sharedAppend` · `ThorFrontGrammar.sortedEmpty` · `ThorFrontGrammar.allowedKeys` · `ThorFrontGrammar.sharedTreeExact` · `ThorFrontGrammar.sharedForestExact` · `ThorFrontGrammar.commonExact` · `ThorFrontGrammar.sharedConcat` · `ThorFrontGrammar.sharedDocs` · `ThorFrontGrammar.sharedDocument` · `ThorFrontGrammar.sharedDocuments` · `ThorFrontGrammar.fileCommon` · `ThorFrontGrammar.sharedFileFromSource`

**Model theorem** (`names-scope/resolver-cache-policy`)  Model the source-view, observation, publication, snapshot and export decisions used by the native resolver. Generate the short-circuit guards and ordered two-layer probe from these definitions. Execution of the renderer and extraction of the native facts are trusted. `ThorFrontMemo.run` · `ThorFrontMemo.sameExact` · `ThorFrontMemo.resetExact` · `ThorFrontMemo.publishExact` · `ThorFrontMemo.freezeExact` · `ThorFrontMemo.exportExact` · `ThorFrontMemo.probeExact`

**Source replay** (`names-scope/resolver-replay`)  For fixed completed cold answers, preserve declaration identities and import demands in arbitrarily ordered memoized queries. Check ordered snapshot identities and configuration, mode switches, deltas, negative answers and recursion cuts. Connect byte-derived expression-file bindings to repeated Rust observations. Does not prove every cold Rust query, event observation or filesystem input. `ThorFrontCache.validate` · `ThorFrontCache.installed` · `ThorFrontCache.layers` · `ThorFrontCache.initial` · `ThorFrontCache.recorded` · `ThorFrontCache.monotone` · `ThorFrontCache.noteValid` · `ThorFrontCache.modeValid` · `ThorFrontCache.forkValid` · `ThorFrontCache.closed` · `ThorFrontCache.retained` · `ThorFrontCache.putValid` · `ThorFrontCache.cutoff` · `ThorFrontCache.answer` · `ThorFrontCache.discovery` · `ThorFrontCache.replay` · `ThorFrontCache.identity` · `ThorFrontCache.ordered` · `ThorFrontCache.resumed` · `ThorFrontCache.sourceTrace` · `ThorFrontCache.arbitraryOrder`

**Source replay** (`names-scope/resolver-project-reuse`)  Model reuse by full specialization key in an independently derived closed package graph. Check all four cold and repeated reports against that graph, including their file manifests and binding targets. Assumes accurate extraction of reports, cold analysis on the admitted fragment and correct native key construction. `ThorFrontReuse.rounds` · `ThorFrontReuse.passes` · `ThorFrontReuse.cached` · `ThorFrontReuse.reported` · `ThorFrontReuse.schedule`

**Source replay** (`names-scope/frontend-closure`)  Derive a finite reachable specialization graph from the source image. Traversal succeeds with some budget exactly when the distinct reachable keys are bounded and all reached bodies analyze. Its result is unique, including cycles. Does not show these conditions for arbitrary Thor programs. `ThorFrontClosure.compute` · `ThorFrontClosure.extend` · `ThorFrontClosure.exhaustive` · `ThorFrontClosure.total` · `ThorFrontClosure.terminates` · `ThorFrontClosure.tight` · `ThorFrontClosure.stable` · `ThorFrontClosure.fromReport` · `ThorFrontClosure.unique`

**Source replay** (`names-scope/project-lookup`)  Calculate file, declaration and name-slot identity, or absence, for every modeled identifier, polymorphic name and selector. Include active branches, imports, nested frames and negative answers. Limited to accepted byte projections and the modeled namespace rules. `ThorFrontProject.resolve` · `ThorFrontProject.activeBinding` · `ThorFrontProject.branchBinding` · `ThorFrontProject.nearestBinding` · `ThorFrontProject.noFallback` · `ThorFrontProject.packageBinding` · `ThorFrontProject.traced` · `ThorFrontProject.covers` · `ThorFrontProject.siteOfRow` · `ThorFrontProject.answered` · `ThorFrontProject.entry` · `ThorFrontProject.activeFile`

**Source replay** (`names-scope/unified-evidence`)  For one image, compare bytes, projected parser packets, scope walks, child links, name demands and four typed report passes. Independently reconstruct use positions in bodies and lifted defaults from the same preorder rows. Requires honest observation of the production paths. `ThorFrontUnified.verify` · `ThorFrontUnified.components` · `ThorFrontUnified.deterministic` · `ThorFrontUnified.image` · `ThorFrontUnified.file` · `ThorFrontUnified.lookup` · `ThorFrontUnified.bindings`

**Source replay** (`names-scope/frontend-history`)  For histories from empty caches, replay arbitrary symbol and specialization queries on the final image, including worker snapshots, resets and discarded partial results. Changed images invalidate by full identity. Does not establish native event extraction or operating system behavior. `ThorFrontHistory.run` · `ThorFrontHistory.changed` · `ThorFrontHistory.tentative` · `ThorFrontHistory.advance` · `ThorFrontHistory.invariant` · `ThorFrontHistory.history` · `ThorFrontHistory.loaded` · `ThorFrontHistory.independent` · `ThorFrontHistory.complete` · `ThorFrontHistory.names` · `ThorFrontHistory.session` · `ThorFrontHistory.reachable` · `ThorFrontHistory.symbols`

**Source replay** (`names-scope/canonical-frontend`)  Construct the unique report from bytes and a traversal budget without consulting a proposed report. Prove exact equivalence to acceptance by the combined checker, including order and all name slots. The projections must succeed and agree. Native execution and total grammar coverage remain open. `ThorFrontCanonical.derive` · `ThorFrontCanonical.generated` · `ThorFrontCanonical.fixed` · `ThorFrontCanonical.deterministic` · `ThorFrontCanonical.forward` · `ThorFrontCanonical.recreate` · `ThorFrontCanonical.equivalence`

**Source replay** (`names-scope/typed-slot-origin`)  Every reference in an accepted, reached typed body has a corresponding identifier below a body or lifted default, an observed name lookup, a registered declaration slot and a target byte offset. Applies to modeled references, not unobserved native queries. `ThorFrontOrigin.Witness` · `ThorFrontOrigin.tagOffset` · `ThorFrontOrigin.sameOffset` · `ThorFrontOrigin.sharedTokens` · `ThorFrontOrigin.packageSlot` · `ThorFrontOrigin.lexicalSlot` · `ThorFrontOrigin.plainSlot` · `ThorFrontOrigin.resolvedSlot` · `ThorFrontOrigin.useOrigin` · `ThorFrontOrigin.observedOrigin` · `ThorFrontOrigin.typedOrigin`

**Open obligations**

- `names-scope/extent` Relate parser identities to every emitted use, including helper capture and shadowing.
- `names-scope/interaction` Separate repeated instantiations sharing one generic site.

### names-import

`import "p" / x, y` exposes the package name and the selected public declarations in this file. `_` suppresses the namespace and `*` exposes all public members. Preserve identity, overloads and live globals. Reject missing, private and conflicting selections. Selections do not re-export names.

**Reject the derivation if**  a selective, aliased, wildcard or blank import binds a different name, provider or overload set.

[Example](../README.md#selective-and-wildcard-imports) · [imports](../tests/test_imports.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_library](../tests/test_translation_library.py) · [translation_package](../tests/test_translation_package.py) · [translation_frontend](../tests/test_translation_frontend.py) · [translation_dispatch](../tests/test_translation_dispatch.py) · [translation_graph](../tests/test_translation_graph.py) · [translation_composed](../tests/test_translation_composed.py)

**Odin replay** (`names-import/fresh`)  Qualification of unshadowed selected imports and fresh private names. The reader checks export names and validation stubs. `ThorResolve.source` · `ThorResolve.fresh` · `ThorResolve.replay`

**Project replay** (`names-import/edges`)  One selected root, one compile-time mode, unique package-qualified declarations, acyclic aliased root and sibling imports and a main entry. Host selection and file identity are trusted. `ThorLink.Linked` · `ThorLink.entry` · `ThorLink.project`

**Project replay** (`names-import/qualify`)  File-local calls and Boolean guards for modeled selected and wildcard exports. Both the source lookup and the private target qualifier must identify one package. Export lists and lexical scope classification are trusted. `ThorLibrary.resolves` · `ThorLibrary.unique` · `ThorLibrary.qualify` · `ThorLibrary.resolved_call` · `ThorFlow.imported_effect` · `ThorFlow.imported_guard`

**Odin replay** (`names-import/package-identity`)  In a linked package every procedure binding has its defining file and declaration. A unique spelling with the requested signature selects exactly one binding. This covers local imports, explicit selections and wildcard imports of the admitted procedures. `ThorPackage.linked` · `ThorPackage.origin` · `ThorPackage.resolved`

**Model theorem** (`names-import/configured-links`)  For a successful ThorPackage read, characterize the active files and the full spelling, declaration and owner of every local, qualified or promoted link. Reconnect selected tokens to file bytes after the configuration header. `ThorFrontPackage.Available` · `ThorFrontPackage.image` · `ThorFrontPackage.selected` · `ThorFrontPackage.prepared` · `ThorFrontPackage.inspected` · `ThorFrontPackage.active` · `ThorFrontPackage.spelled` · `ThorFrontPackage.preparedScope` · `ThorFrontPackage.exportOrigin` · `ThorFrontPackage.exactScope` · `ThorFrontPackage.package`

**Model theorem** (`names-import/package-priority`)  First active file declaration followed by active shared declarations in a resolved package. Qualified requests never see file locals. Boolean configurations, nested conditions and unresolved branch retention. `ThorFrontFiles.lookup` · `ThorFrontFiles.lastFlag` · `ThorFrontFiles.branch` · `ThorFrontFiles.pending` · `ThorFrontFiles.pathExact` · `ThorFrontFiles.earliest` · `ThorFrontFiles.precedence` · `ThorFrontFiles.visible` · `ThorFrontFiles.hidden`

**Model theorem** (`names-import/directory-walk`)  On a finite reachable graph the first-visit walk contains each reachable vertex once. Missing vertices prevent success. A complete finite catalog bounds the walk even for cycles and diamonds. `ThorFrontWalk.discover` · `ThorFrontWalk.invariant` · `ThorFrontWalk.exactDirs` · `ThorFrontWalk.missing` · `ThorFrontWalk.enough` · `ThorFrontWalk.total`

**Model theorem** (`names-import/file-discovery`)  Finite regular-file snapshot with unique directory and file keys, editor overlays, target tags and relative or collection imports. Only active headers induce edges. Excludes filesystem aliases and external I/O. `ThorFrontDiscovery.graph` · `ThorFrontDiscovery.replacement` · `ThorFrontDiscovery.inserted` · `ThorFrontDiscovery.reordered` · `ThorFrontDiscovery.listed` · `ThorFrontDiscovery.trailing` · `ThorFrontDiscovery.parent` · `ThorFrontDiscovery.inactive` · `ThorFrontDiscovery.member` · `ThorFrontDiscovery.imported`

**Model theorem** (`names-import/typed-catalog`)  Collect declarations from discovered active files before reading bodies. Follow aliases in their defining context. Struct identity includes both the file and the struct keyword offset. Applied constructors retain the original declaration through imported aliases and unpack arguments in parameter order. `ThorFrontCatalog.assemble` · `ThorFrontCatalog.provenance` · `ThorFrontCatalog.labels` · `ThorFrontCatalog.parameterOrder` · `ThorFrontCatalog.recordPath` · `ThorFrontCatalog.nominal` · `ThorFrontCatalog.origin`

**Open obligations**

- `names-import/extent` Resolve overload sets, private members, collisions and wildcard reexports.
- `names-import/interaction` Preserve selected aliases through SDK adaptation and helper imports.

### names-using

An applicable `using` statement or parameter enables the corresponding Odin feature for its file. Preserve promoted field lookup, shadowing and native ambiguity checks. Respect explicit feature controls.

**Reject the derivation if**  a promotion changes the selected field path, ambiguity or receiver.

[Example](../README.md#using-without-a-feature-header) · [using_default](../tests/test_using_default.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_package](../tests/test_translation_package.py)

**Project replay** (`names-using/promoted`)  Direct or unique promoted field path with an explicit search depth. Unknown receivers and unresolved recursive searches remain outside the proof. `ThorIdentity.fieldProof` · `ThorIdentity.unique_field`

**Project replay** (`names-using/write`)  Using parameters and statements retain the explicit receiver path, including promoted pointers. Restrictions propagate through the original storage. `ThorIdentity.fieldProof` · `ThorIdentity.unique_field` · `ThorAccess.write_allowed`

**Odin replay** (`names-using/opened-members`)  A using directive opens an admitted package only after resolving its alias and checking conflicts. Active members in its directory have the same declared package name. Excludes promoted fields and parameters. `ThorPackage.closed` · `ThorPackage.same_package`

**Open obligations**

- `names-using/extent` Resolve ambiguous, cyclic and pointer embeddings at each access.
- `names-using/interaction` Compose promoted writes with alias permissions and layout.

### names-location

Map diagnostics, caller metadata and debug locations back to the originating source span, including code moved into helpers. `#branch_location` in a defer denotes the triggering exit. Honor native location display flags.

**Reject the derivation if**  a helper or remapped file supplies its own location instead of the original call site's byte, line or scalar column.

[branch_locations](../tests/test_branch_locations.py) · [translation_library](../tests/test_translation_library.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_package](../tests/test_translation_package.py) · [translation_frontend](../tests/test_translation_frontend.py)

**Project replay** (`names-location/caller`)  Check the exact injected source location on a modeled library file read or slice clone. Source path and position extraction are trusted. This does not verify debug metadata. `ThorLibrary.locArg` · `ThorLink.project`

**Model theorem** (`names-location/origins`)  A partition reproduces every original byte with no overlaps or gaps. Lexeme classification and AST parsing remain trusted. `ThorSyntax.accepts` · `ThorSyntax.exactly_one` · `ThorSyntax.original`

**Odin replay** (`names-location/package-offsets`)  Each recorded event position is an in-bounds token start in the declaring file. Signed helper reconstruction also checks the printed caller path, line, column and procedure for its admitted bound forms. This excludes general debug maps. `ThorPackage.linked` · `ThorPackage.positioned` · `ThorPackage.located_token`

**Model theorem** (`names-location/lexer-spans`)  Assignment, package, range and scalar call readers now use the packet byte scanner. Every non-semicolon token spells its original bytes at its reported offset, including after nested comments and CRLF. `ThorFrontBytes.Spelled` · `ThorFrontBytes.Cursor.consume` · `ThorFrontBytes.Cursor.reset` · `ThorFrontBytes.Cursor.step` · `ThorFrontBytes.Cursor.pair` · `ThorFrontBytes.Cursor.token` · `ThorFrontBytes.Valid.add` · `ThorFrontBytes.Valid.line` · `ThorFrontBytes.Valid.word` · `ThorFrontBytes.Valid.char` · `ThorFrontBytes.Valid.quote` · `ThorFrontBytes.Valid.rev` · `ThorFrontBytes.exactScan` · `ThorFrontBytes.source` · `ThorInput.packetScan`

**Open obligations**

- `names-location/extent` Account for source bytes across edits, Unicode and synthetic statements.
- `names-location/interaction` Preserve caller, diagnostic and debug origins through nested helpers.

## Execution and evidence

### eval-order

A reached Thor extension evaluates runtime operands once each in written order unless a rule skips, delays or repeats an operand. Each observes preceding effects. A type witness adds zero runtime evaluations. Preserve these requirements when nesting expressions and discarding results.

**Reject the derivation if**  an operand moves across an observable action or executes the wrong number of times.

[evaluation_order](../tests/test_evaluation_order.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [index_general](../tests/test_index_general.py) · [translation_parser](../tests/test_translation_parser.py)

**Finite check**  48 ordered expression pairs with nine input combinations, at runtime and in required evaluation.

**Model theorem** (`eval-order/plan`)  Event traces and captured scalar return of structured plans. `ThorLower.spec` · `ThorLower.preserves`

**Model theorem** (`eval-order/bind`)  Deterministic actions under sequencing, including effects from operands that abort. `ThorSemantics.bind` · `ThorSemantics.substitution` · `ThorSemantics.associate`

**Model theorem** (`eval-order/simulation`)  A state relation preserved by each operation composes through sequencing and scope exit, with matching outcomes. `ThorSemantics.Sim` · `ThorSemantics.sim_bind` · `ThorSemantics.sim_scope`

**Model theorem** (`eval-order/stack`)  Saving intermediate operands once, with arbitrary changes to state and failed evaluations. `ThorExpr.push` · `ThorExpr.save` · `ThorExpr.ordered`

**Whole-program replay** (`eval-order/frame`)  A single argument executes before entering the private frame. The enclosing proof compares every argument action, including failure. `ThorCore.call` · `ThorCore.returned` · `ThorCore.frame_preserves` · `ThorProgram.function_call`

**Project replay** (`eval-order/guard`)  Nested Boolean guards with effectful integer range calls and saved ordered arguments. Only reached operands are evaluated. `ThorFlow.Guard.run` · `ThorFlow.guard` · `ThorFlow.body`

**Model theorem** (`eval-order/nested`)  Effectful resolved expression trees over cell lists. Nested operators, branches, comprehensions, captured subscripts and cleanup compose for arbitrary leaf actions. Does not infer a tree from arbitrary syntax. `ThorNested.source` · `ThorNested.saved` · `ThorNested.captured` · `ThorNested.invalidated` · `ThorNested.compose` · `ThorNested.in_scope`

**Model theorem** (`eval-order/composition`)  Induction over typed nested plans. Preserve the result or stop, all stores, heap and effect trace, including evaluation of arbitrary child actions. Shared leaves require the same meaning on both sides. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorExpr.ordered`

**Odin replay** (`eval-order/operands`)  For accepted interval, comparison switch, element, fixed index and slice pairs, related operand evaluations can use different private scalar variables. Preserve results, effects, stops, heap, saved spans and visible locals under related guards, continuations and cleanup. Operand simulation and reader fidelity are premises. `ThorTranslation.Operands` · `ThorTranslation.validated_sim` · `ThorTranslation.composed_sim` · `ThorTranslation.pure_action`

**Odin replay** (`eval-order/checked-children`)  Induction on typed integer terms supplies operand simulation from visible declaration slots. Scalar arguments, header writers, negation and nested subscripts preserve visible effects and abrupt outcomes under an arbitrary shared call interface. This discharges the operand premise for accepted local pairs using those children. `ThorEvaluation.evaluate` · `ThorEvaluation.invoke_sim` · `ThorEvaluation.expression` · `ThorEvaluation.child` · `ThorEvaluation.operands` · `ThorEvaluation.derived` · `ThorEvaluation.locals` · `ThorEvaluation.children` · `ThorEvaluation.file_children`

**Odin replay** (`eval-order/linked-calls`)  File and package replay connects the admitted Odin production to the evaluation of the derived operations. Calls through scalar and slice-cell signatures use fresh frames at every depth. Cutoff is an explicit limit. The target uses the semantics of the recognized templates. `ThorEvaluation.dispatch` · `ThorEvaluation.calls` · `ThorEvaluation.body_preserved` · `ThorEvaluation.direct` · `ThorEvaluation.generated` · `ThorEvaluation.package`

**Project replay** (`eval-order/mixed-frames`)  Compose different leaf rewrites under dependent continuations, element reads, sections, saved destinations, short-circuit conditions and procedure dispatch at every modeled depth. `ThorExprComposition.engine` · `ThorExprComposition.children` · `ThorExprComposition.context` · `ThorExprComposition.gathered` · `ThorExprComposition.storesInOrder` · `ThorExprComposition.branches` · `ThorExprComposition.machine` · `ThorExprComposition.bodies`

**Project replay** (`eval-order/structured-frames`)  Relocate a structured tree into one helper including status slots and implicit propagation results. Preserve its continuation, selected arms and simultaneous assignment under the location model. `ThorExprTree.relocate` · `ThorExprTree.append` · `ThorExprTree.variables` · `ThorExprTree.propagation` · `ThorExprTree.inverse` · `ThorExprTree.restored` · `ThorExprTree.continuation` · `ThorExprTree.assignment`

**Model theorem** (`eval-order/parser-decisions`)  Prove rank agreement for native labels and source operators in every mode, lowering to generated decision branches, contextual stop tests and keyword newline correspondence. The two Odin switch files are checked by the source reader. The renderer and native execution remain trusted. `ThorFrontParser.runGuards` · `ThorFrontParser.distinct` · `ThorFrontParser.agreement` · `ThorFrontParser.boundary` · `ThorFrontParser.stopMember` · `ThorFrontParser.filter` · `ThorFrontParser.newLine` · `ThorFrontParser.wordsAgree` · `ThorFrontParser.trivia` · `ThorFrontParser.lowerExact` · `ThorFrontParser.emittedRank` · `ThorFrontParser.guardsExact` · `ThorFrontParser.semiExact` · `ThorFrontParser.nativeWords`

**Open obligations**

- `eval-order/extent` Derive every operand action from real syntax and selected specialization.
- `eval-order/interaction` Show each generated temporary is private across effectful calls and abrupt exits.

### eval-choice

Evaluate a Boolean guard once. `&&` skips its right operand on false, `||` on true. Only the chosen arm runs. Skipped code creates no runtime owner, registration, failure or state change. A helper stays inside the original guard and iteration.

**Reject the derivation if**  an untaken arm executes or an active operand evades a required static check.

[translation_validation](../tests/test_translation_validation.py) · [evaluation_order](../tests/test_evaluation_order.py) · [semantics](../tests/test_semantics.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_evaluation](../tests/test_translation_evaluation.py)

**Finite check**  Four conditional shapes and all 32 Boolean assignments per shape, checked in three builds.

**Model theorem** (`eval-choice/guards`)  Boolean input sites and branch traces. `ThorLower.guard` · `ThorLower.short_circuit`

**Model theorem** (`eval-choice/skipped`)  Executing the false arm in the post-guard state, with arbitrary actions in both arms. `ThorSemantics.choose` · `ThorSemantics.skipped`

**Model theorem** (`eval-choice/embedding`)  Independent evaluation of arbitrary nested conjunctions and disjunctions preserves the result and exact probe trace. `ThorSemantics.probe` · `ThorSemantics.guard_embedding`

**Project replay** (`eval-choice/branches`)  Nested Boolean guards with effectful integer range calls and saved ordered arguments. Only reached operands are evaluated. `ThorFlow.Guard.run` · `ThorFlow.guard` · `ThorFlow.body`

**Odin replay** (`eval-choice/conditional-return`)  Equality tests chained with short-circuit conjunction and disjunction preserve order and skip unselected effects. A taken early return bypasses the remainder of the operation list. `ThorEvaluation.jump` · `ThorEvaluation.branches` · `ThorEvaluation.early_return`

**Open obligations**

- `eval-choice/extent` Check each actual lazy right operand and its skipped effects.
- `eval-choice/interaction` Compose nested Boolean, assertion and optional control with conditional defers.

### eval-exit

Fallthrough enters the next statement. Return leaves the function, break leaves its target and continue resumes its loop at the continuation point. Only the matching target consumes a jump. Preserve labels, result arity and original exit locations. Evaluate return operands before leaving their scope.

**Reject the derivation if**  the exit kind, label, evaluated return slots or reachable continuation differs.

[deferred_exits](../tests/test_deferred_exits.py) · [project_ownership_flow](../tests/test_project_ownership_flow.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_structured](../tests/test_translation_structured.py)

**Model theorem** (`eval-exit/continuation`)  Fallthrough and early returns under arbitrary modeled continuations. `ThorLower.lower` · `ThorLower.continuations`

**Model theorem** (`eval-exit/embedding`)  All structured plans in ThorLower agree with the common semantics from every initial world, including preexisting effects. `ThorSemantics.interpret` · `ThorSemantics.control_embedding` · `ThorSemantics.control_lowering`

**Model theorem** (`eval-exit/fuel`)  Whenever a loop observation finishes without exhausting fuel, additional fuel preserves the entire outcome and world. `ThorSemantics.loop` · `ThorSemantics.more_fuel`

**Model theorem** (`eval-exit/labels`)  Substitution of equal actions in a loop with labeled exits at any finite observation depth. Native return snapshots are tested in combination. `ThorControl.source` · `ThorControl.loop_context`

**Model theorem** (`eval-exit/determinism`)  Two completed observations of the same resolved loop must agree. A fuel limit supplies no outcome. `ThorCore.Completes` · `ThorCore.deterministic`

**Project replay** (`eval-exit/branch`)  Branch-local cleanup, native named returns, traps and labeled jumps for every finite loop observation. Limit exhaustion never establishes termination. `ThorFlow.Body.run` · `ThorFlow.body` · `ThorFlow.incomplete`

**Project replay** (`eval-exit/jumps`)  A bare jump targets the nearest loop even when labelled. A named outer break crosses an unlabelled loop. Collection setup, binder assignment, iterator tests and post actions use the shared primitive semantics. The paired reader checks element types, index types and reference mode including discarded names. `ThorFlow.Context.jumpTo` · `ThorFlow.enter_nearest` · `ThorFlow.enter_named` · `ThorFlow.through_unnamed` · `ThorFlow.continue_here` · `ThorFlow.break_here` · `ThorFlow.break_outer`

**Project replay** (`eval-exit/slots`)  For evaluated, non-overlapping local value places, a bare return snapshots the ordered integer, Boolean and enum leaves of named results before deferred cleanup. The reader supplies fresh slots and a resolved fixed layout. No claim about ABI layout, promotion or shared heap headers. `ThorFlow.nativeExit` · `ThorFlow.initialized` · `ThorFlow.copies_snapshot` · `ThorFlow.named_exit` · `ThorFlow.result_before_cleanup`

**Project replay** (`eval-exit/inline`)  A bare return copies the length and live elements of nested inline buffers for any valid incoming result slots. Each observed length is bounded by its own capacity. A missing, negative or oversized length rejects the projection. No claim about operations in the body, spare capacity or heap headers. `ThorFlow.InlineResult.exit` · `ThorFlow.InlineResult.copy` · `ThorFlow.InlineResult.bounded`

**Project replay** (`eval-exit/delivery`)  For a witnessed bare return with initialized slots, successful deferred cleanup leaves its writes visible and preserves the pre-cleanup result. Slot identification is a separate premise. `ThorCertificate.exitAt` · `ThorCertificate.named_cleanup`

**Model theorem** (`eval-exit/loop-simulation`)  Related guards, bodies and post expressions preserve the relation for every label and finite observation depth. Matching continue runs post, matching break consumes the jump and outer jumps propagate. Reaching the limit does not imply termination. `ThorSemantics.loop` · `ThorSemantics.sim_loop`

**Odin replay** (`eval-exit/infinite-paths`)  Induction on blocks identifies the two effectful plans. Every prefix, terminal state and infinite path agrees. Reaching an incomplete primitive is distinct from divergence. The file and singleton package readers reconstruct integer procedures, including nested conditional loops and local jumps. Label identities for nonlocal jumps are resolved inputs to the wider model. `ThorSteps.advance` · `ThorSteps.outer_jump` · `ThorSteps.matching_jump` · `ThorSteps.stable` · `ThorSteps.unique` · `ThorSteps.unbounded` · `ThorSteps.spinning` · `ThorSteps.structure_preserved` · `ThorSteps.simulation` · `ThorStructured.checked` · `ThorStructured.package_checked`

**Open obligations**

- `eval-exit/extent` Prove result initialization and alias separation for non-scalar named slots.
- `eval-exit/interaction` Compose nonlocal jumps with generated post actions, helper calls and promotion.

### eval-defer

Register cleanup only on reaching the declaration or defer. On ordinary scope exit, including returns and jumps, execute registrations in reverse order, innermost scope first. Keep registrations for scopes still active. Native returns capture result values before unwinding. A Thor `fn` with owned results promotes its result slots after user defers, including scalar siblings. Evaluate explicit return operands before cleanup in both cases. See [the delivery rules](fn-memory-safety.md).

**Reject the derivation if**  an unreached action runs, a reached cleanup is lost, or its scope, capture time or unwind order changes.

[project_ownership_flow](../tests/test_project_ownership_flow.py) · [deferred_exits](../tests/test_deferred_exits.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`eval-defer/unwind`)  Modeled registration order and exit paths for buffer cleanup. `VetFlow.unwind` · `VetFlow.defer_order`

**Model theorem** (`eval-defer/order`)  Two registered cleanups that succeed unwind in reverse order on any ordinary exit. `ThorSemantics.scope` · `ThorSemantics.cleanup_order`

**Model theorem** (`eval-defer/delivery`)  One named scalar slot under native capture or post-cleanup promotion. Payload copying is outside these theorems. `ThorSemantics.deliver` · `ThorSemantics.native_snapshot` · `ThorSemantics.named_cleanup`

**Odin replay** (`eval-defer/lifo`)  Successful registrations unwind in reverse order. A failing cleanup supersedes the pending exit. `ThorControl.source` · `ThorControl.lifo` · `ThorControl.replay`

**Project replay** (`eval-defer/body`)  Branch-local cleanup, native named returns, traps and labeled jumps for every finite loop observation. Limit exhaustion never establishes termination. `ThorFlow.Body.run` · `ThorFlow.body` · `ThorFlow.incomplete`

**Model theorem** (`eval-defer/lexical`)  Only reached cleanup actions run. An inner loop propagates jumps to enclosing labels and runs its own post step only on normal completion or a matching continue. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorStorage.lexical` · `ThorCompose.loop_steps`

**Odin replay** (`eval-defer/pending-frames`)  Reached registrations wrap the remaining scope. Unwinding restores the saved signal or propagates a new abort. Direct results retain the snapshot. Promoted results reread slots after cleanup. File replay covers ordinary integer results and delayed local stores. Promotion and resource allocation remain separate. `ThorSteps.step` · `ThorSteps.lifo` · `ThorSteps.resumed` · `ThorSteps.delivery` · `ThorSteps.save_order` · `ThorSteps.simulation` · `ThorStructured.checked`

**Open obligations**

- `eval-defer/extent` Establish exactly which cleanup actions register on each edge.
- `eval-defer/interaction` Relate dynamic registrations to generated cleanup across early returns and labels.

### eval-trap

A reached nonreturning failure has no result or continuation. Preserve effects preceding it. A trap does not promise unwinding. Compilation failure, checked trap, divergence, invalid memory use and incomplete proof are distinct outcomes. Disabling assertions alone cannot remove required checks or successful work outside user assertions.

**Reject the derivation if**  a required trap is removed, newly introduced or reordered with observable effects.

[switch_diverging](../tests/test_switch_diverging.py) · [typed_loops](../tests/test_typed_loops.py) · [semantics](../tests/test_semantics.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_evaluation](../tests/test_translation_evaluation.py)

**Model theorem** (`eval-trap/abort`)  There is no continuation after an abrupt exit. The model stops immediately on a trap, invalid operation, rejection or exhausted observation. `ThorSemantics.unwind` · `ThorSemantics.abort` · `ThorSemantics.no_unwind`

**Whole-program replay** (`eval-trap/elision`)  Assertion success, failure and elision for the read-only integer comparison in main. `ThorCore.check` · `ThorCore.elide` · `ThorProgram.assertion_result`

**Project replay** (`eval-trap/failure`)  Branch-local cleanup, native named returns, traps and labeled jumps for every finite loop observation. Limit exhaustion never establishes termination. `ThorFlow.Body.run` · `ThorFlow.body` · `ThorFlow.incomplete`

**Odin replay** (`eval-trap/stopped-assignment`)  A stopped destination skips the entire right side. A stopped value skips all commits while retaining operand effects. Unchecked out-of-range indexing is outside the defined domain. The model records invalid rather than predicting machine behavior. `ThorEvaluation.guardBounds` · `ThorEvaluation.bounds_sim` · `ThorEvaluation.schedule` · `ThorEvaluation.stopped_at` · `ThorEvaluation.no_write` · `ThorEvaluation.no_values`

**Open obligations**

- `eval-trap/extent` Check actual panic and trap sites under every assertion and bounds policy.
- `eval-trap/interaction` Preserve observable effect prefixes across failing helpers and pending cleanup.

### storage-generation

Identify allocations by generation independently of address reuse. Aliases retain their original generation. Projected views cannot gain ownership by spanning a whole buffer. A release retires the generation. A move invalidates prior aliases even if the address stays fixed. Relocation invalidates old views.

**Reject the derivation if**  two distinct live generations are identified or a retired generation becomes usable after relocation.

[project_ownership_flow](../tests/test_project_ownership_flow.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_owners](../tests/test_translation_owners.py)

**Model theorem** (`storage-generation/move`)  Live generation replacement in the resolved buffer model. `VetGenerations.move` · `VetGenerations.move_expires_aliases` · `VetGenerations.dropped`

**Model theorem** (`storage-generation/release`)  Transfers keep integer buffer contents under a fresh generation. Old views cannot read after transfer or release. `ThorSemantics.transfer` · `ThorSemantics.move_preserves` · `ThorSemantics.release_expires` · `ThorSemantics.retired`

**Model theorem** (`storage-generation/frame`)  Moving the header back to its own slot preserves contents and expires old views. Grows that relocate are modeled as transfers. `ThorStorage.deferred` · `ThorStorage.relocated` · `ThorStorage.cleanup_frame`

**Project replay** (`storage-generation/grow`)  Integer buffers with a captured view length, explicit handoff and in-place or relocating append. Successful allocation and a common relocation decision are assumed. `ThorHeap.Op.run` · `ThorHeap.moved` · `ThorHeap.relocated` · `ThorHeap.preserve`

**Model theorem** (`storage-generation/replace`)  A reused slot advances its logical epoch. Any supplied reachable edge to the previous generation invalidates the graph. Independent slots are unchanged. `ThorRegions.replace` · `ThorRegions.expires` · `ThorRegions.stale_edge` · `ThorRegions.frame`

**Odin replay** (`storage-generation/live-renaming`)  Model sparse generation identities and preserve the live image through an arbitrary list of checked operations. File replay includes fresh allocation, returned copies and caller cleanup. Moves and in-place versus relocating growth have operational evidence only. `ThorLive.image` · `ThorLive.Naming.injective` · `ThorLive.recover` · `ThorLive.live_iff` · `ThorLive.aliases` · `ThorLive.put_image` · `ThorLive.installs` · `ThorLive.released` · `ThorLive.replaced` · `ThorLifetime.simulate` · `ThorOwnerInput.checked`

**Open obligations**

- `storage-generation/extent` Match concrete allocation and relocation events to fresh generations.
- `storage-generation/interaction` Propagate invalidation through aggregate, callback and map aliases.

### storage-access

An element access requires a live backing allocation, a location inside the view and appropriate permissions. A write requires writable storage. Reading a local header alone does not dereference its backing storage. A transfer or release requires a live whole owner and no conflicting obligation.

**Reject the derivation if**  a read or write targets a different allocation, span, element, permission or live generation.

[project_build_contracts](../tests/test_project_build_contracts.py) · [project_ownership_flow](../tests/test_project_ownership_flow.py) · [semantics](../tests/test_semantics.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_owners](../tests/test_translation_owners.py)

**Model theorem** (`storage-access/loans`)  Liveness and release authority of represented generations. `VetGenerations.use` · `VetGenerations.access_exact` · `VetGenerations.loan_never_releases`

**Model theorem** (`storage-access/header`)  Live generation and whole-owner check on resolved headers. Conflicting obligations are a separate analysis. `ThorSemantics.requireHeader` · `ThorSemantics.admission`

**Model theorem** (`storage-access/access`)  Writable integer views and checked offsets. Reading a written element through the same view returns the new value. `ThorSemantics.locate` · `ThorSemantics.element_access` · `ThorSemantics.write_read`

**Project replay** (`storage-access/growth`)  Integer buffers with a captured view length, explicit handoff and in-place or relocating append. Successful allocation and a common relocation decision are assumed. `ThorHeap.Op.run` · `ThorHeap.moved` · `ThorHeap.relocated` · `ThorHeap.preserve`

**Model theorem** (`storage-access/graph`)  Initialized prefix, layout, mutability, capacity and generation of every listed view. Includes string bytes, map and set keys, pointer targets, columns and limbs. The resolved graph must enumerate the reachable references. `ThorRegions.header` · `ThorRegions.header_exact` · `ThorRegions.address` · `ThorRegions.graph_exact`

**Odin replay** (`storage-access/projected-regions`)  Preserve subrange offsets, permissions, generation, payload and overlapping writes. Check constant nonnegative integer reads, stores and projections in emitted code. Full-length slices do not gain release authority. `ThorLive.locate` · `ThorLive.permitted` · `ThorLive.lookup` · `ThorLive.copy_region` · `ThorLive.projected` · `ThorLive.cannot_take` · `ThorLive.written` · `ThorLifetime.simulate` · `ThorOwnerInput.checked`

**Open obligations**

- `storage-access/extent` Check exact byte extent, alignment and writable capability of each projection.
- `storage-access/interaction` Retain permissions through pointer conversions and nested reborrows.

### storage-clean

Check access safety and normal-exit cleanup separately. Each required local owner on a normally exiting path must be discharged once by release or legal transfer. Aliasing alone discharges nothing. Results must remain valid after cleanup. A possible leak, budget stop and witnessed invalid access have distinct meanings.

**Reject the derivation if**  a cleanup is missed, duplicated, attached to another owner or changes the returned value.

[fn_named_owners](../tests/test_fn_named_owners.py) · [project_ownership_flow](../tests/test_project_ownership_flow.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_owners](../tests/test_translation_owners.py)

**Odin replay** (`storage-clean/owners`)  Single-file structured buffer programs with recognized generated wrappers. `VetReplay.Guarantee` · `VetReplay.verified` · `OdinReplay.preservation`

**Model theorem** (`storage-clean/frames`)  The final slot must satisfy the same generation and ownership predicate as checked release. All other live generations survive. `ThorStorage.deferred` · `ThorStorage.cleanup_frame`

**Project replay** (`storage-clean/linking`)  Properties of resolved source outcomes carry to the target, including modeled clone, final-slot cleanup and a single scalar interpolation. The source safety proof is a premise. `ThorLink.Preserves` · `ThorHeap.after_handoff` · `ThorHeap.still_checks` · `ThorLink.safety` · `ThorLink.project`

**Project replay** (`storage-clean/safety`)  A closed main with distinct binders, empty initial heap, successful allocations and nonretaining output completes normally or by void return. All append relocation choices release all modeled generations. Each direct clone must resolve to a checked fn body. `ThorSafety.entry` · `ThorSafety.trace` · `ThorSafety.translated` · `ThorSafety.linked`

**Model theorem** (`storage-clean/construction`)  Given a sequence of successful fresh acquisitions and failures, reverse registration and lexical unwind agree. Stop at the first failure and release exactly the acquired prefix. `ThorRegions.register` · `ThorRegions.initialization` · `ThorRegions.partial_failure`

**Project replay** (`storage-clean/joint`)  The same linked fixed-buffer entry, slots, literal branches and defers produce bounds and ownership evidence and a successful source and target execution. A bounds trap alone cannot satisfy this check. Clone extents come from the captured argument. `ThorSafety.joint` · `ThorSafety.transfer` · `VetReplay.checked` · `VetReplay.actual_extent`

**Odin replay** (`storage-clean/empty-after-exit`)  Successful clean replay leaves both heaps empty for all admitted generation renamings. The partial-construction model distinguishes normal publication, explicit reverse rollback and terminal failure. No unwinding guarantee on a fatal trap. `ThorLifetime.clean` · `ThorLifetime.prepared` · `ThorLifetime.simulate` · `ThorLifetime.empty` · `ThorLifetime.exits` · `ThorLifetime.untouched` · `ThorLifetime.frontier` · `ThorLifetime.no_remainder` · `ThorHandoff.partial_build` · `ThorHandoff.allocation` · `ThorUnwind.unwind` · `ThorUnwind.rollback` · `ThorOwnerInput.checked`

**Open obligations**

- `storage-clean/extent` Derive every caller handoff and outstanding owner from actual code.
- `storage-clean/interaction` Account for loops, partial failure, early exits and nested resource cleanup.

## Bindings, expressions and collections

### binding-immutable

`:>` initializes runtime storage once per binding lifetime. It does not make the expression compile-time constant. Reject reassignment and writes through protected views, including projections. Preserve `@(static)` lifetime. A separate writable alias can still change shared backing storage.

**Reject the derivation if**  an immutable binding gains a write, reassignment or writable escape through a projection.

[Example](../README.md#immutable-bindings-and-views) · [attributed_immutability](../tests/test_attributed_immutability.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_package](../tests/test_translation_package.py)

**Odin replay** (`binding-immutable/binding`)  Immutable locals and static integer slice literals under the premise that the binding is never mutated. `ThorResolve.source` · `ThorResolve.replay`

**Model theorem** (`binding-immutable/writes`)  An accepted graph forbids writes reached from restricted declarations. Completeness of the write and transfer graph remains a reader obligation. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorCompose.admitted` · `ThorAccess.write_allowed`

**Odin replay** (`binding-immutable/slot-protection`)  The local environment of each checked event has unique slot identifiers. No other visible spelling can grant a protected slot scalar, element, replacement or writable slice source permission. `ThorPackage.slots` · `ThorPackage.protected_slot`

**Open obligations**

- `binding-immutable/extent` Prove one initialization per lifetime including parallel declarations.
- `binding-immutable/interaction` Distinguish permitted pointee writes from rebinding across captured aliases.

### binding-slice

`#ro` requires a read-only slice path. `#mut` requires a writable argument. Propagate inferred writes through callees, aliases and reference-containing copies. A scalar copy has independent storage. A shallow header copy retains underlying permissions.

**Reject the derivation if**  an effective read-only parameter becomes writable or a mutable parameter receives a restricted view.

[Example](../README.md#read-only-and-writable-slice-parameters) · [slice_access](../tests/test_slice_access.py) · [slice_copy_hardening](../tests/test_slice_copy_hardening.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py)

**Odin replay** (`binding-slice/capability`)  Erase an admitted slice permission. A write requires a writable argument and a writer declaration. The premise comes from checking the source. `ThorResolve.source` · `ThorResolve.writable` · `ThorResolve.replay`

**Project replay** (`binding-slice/path`)  Check a closed read-only set and all write demands in a supplied graph. Complete extraction of paths from source remains a premise. `ThorAccess.check` · `ThorAccess.write_allowed`

**Project replay** (`binding-slice/alias`)  Apply the permission graph to direct and generic constrained slice parameters, variadic copies, typed immutable declarations, mutable address-taking, reference iteration and reassignments. Reject unmodeled origins. `ThorAccess.check` · `ThorAccess.write_allowed`

**Source replay** (`binding-slice/place-authority`)  For the closed place reader, an accepted parallel write has equally many destinations and values. Every destination resolves to an authorized scalar or writable slice slot in the given environment. Excludes aliases across calls. `ThorInput.assignment` · `ThorInput.assigned` · `ThorInput.write_slot`

**Odin replay** (`binding-slice/package-writes`)  For a checked package, every assignment has matching nonempty destination and value lists. All destinations carry write permission from the lexical environment at that event. `ThorPackage.check` · `ThorPackage.destinations`

**Open obligations**

- `binding-slice/extent` Track writable arguments and read-only propagation at every indirect call.
- `binding-slice/interaction` Preserve permissions through generic return views and nested record access.

### expr-array

A bracket literal produces a fixed array of the element count. Use an available element context, otherwise infer from the first element with native literal defaults. Require assignability at every position. An empty literal needs element context. Evaluate elements left to right once each.

**Reject the derivation if**  a literal changes inferred element type, length, evaluation order, constant legality or storage.

[Example](../README.md#inferred-array-literals) · [array_any](../tests/test_array_any.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_library](../tests/test_translation_library.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-array/order`)  Integer literal elements are evaluated once, in order. The inferred type of a witness has no dynamic effects. `ThorExpr.source` · `ThorExpr.ordered` · `ThorExpr.replay`

**Project replay** (`expr-array/literal`)  A nonempty list of portable nonnegative decimal literals. The target derives a fixed count and an unevaluated first-element type witness. Both sides evaluate the list in order. `ThorLibrary.array` · `ThorLibrary.array_order` · `ThorFlow.body`

**Project replay** (`expr-array/unpack`)  Expansion of a named fixed array or resolved record into ordered bindings. The arity includes discarded positions. The linked reader checks the projected types on each side. `ThorCompose.unpack` · `ThorCompose.expanded` · `ThorCompose.compose`

**Odin replay** (`expr-array/fixed-pack`)  Ordered integer cells at a resolved extent and stride. The byte reader checks a pair of integer elements inside a fixed extrema call, including its type witness. `ThorValues.operate` · `ThorValues.operators` · `ThorTree.nesting` · `ThorStructured.checked`

**Open obligations**

- `expr-array/extent` Check contextual element conversions, inferred extent and empty literals.
- `expr-array/interaction` Compose expansion with effectful elements, nested arrays and assignments.

### expr-membership

Evaluate the needle before the container. Construct a complete literal container before searching. Use equality for sequences and key lookup for maps, sets and bit sets. `not_in` negates the same Boolean. Require a compatible key or element. There is no substring search.

**Reject the derivation if**  a membership test changes equality, operand order, negation, laziness or repetition.

[Example](../README.md#membership-and-intervals) · [evaluation_order](../tests/test_evaluation_order.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py) · [translation_parser](../tests/test_translation_parser.py)

**Odin replay** (`expr-membership/search`)  For an integer sequence or a finite list of keys, lookup agrees with existential membership, including negation. Native container representation and equality are assumed. `ThorExpr.source` · `ThorExpr.membership` · `ThorExpr.ordered` · `ThorExpr.replay`

**Project replay** (`expr-membership/types`)  Exact positive and negative type lists on generic overloads. Check every instance before filtering. The linked reader checks the comparison chain and reconstructs the original ordered type list from its operators. `ThorDispatch.conditional` · `ThorDispatch.type_chain` · `ThorDispatch.holds_exact` · `ThorDispatch.gate_exact` · `ThorDispatch.guarded_selection`

**Model theorem** (`expr-membership/complete-sequence`)  Ordered, complete sequence operands precede integer equality search and optional negation. The same proof applies when a child stops or traps. `ThorTree.eval` · `ThorValues.operators` · `ThorTree.nesting`

**Open obligations**

- `expr-membership/extent` Prove complete container construction before equality search on every container kind.
- `expr-membership/interaction` Preserve custom comparison, negation and side effects under nesting.

### expr-interval

Evaluate value, low and high in order even on a low-side miss. For `v in a..<b` and legacy `..` use `a ≤ v ∧ v < b`. For `..=` use `a ≤ v ∧ v ≤ b` directly, even at maximum values. Require compatible ordered operands and native coercions. Reversed intervals are empty. Negation changes only the Boolean.

**Reject the derivation if**  an endpoint changes inclusivity, comparison type or evaluation count.

[Example](../README.md#membership-and-intervals) · [ranges](../tests/test_ranges.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py) · [translation_parser](../tests/test_translation_parser.py)

**Finite check**  All 49 pairs of value and high endpoint from −3 through 3 at low −2, using exclusive, legacy and negated inclusive intervals.

**Odin replay** (`expr-interval/endpoints`)  Integer membership and negation, including constant predicates and all three runtime operands. Native type resolution is assumed. `ThorTranslation.inside` · `ThorTranslation.endpoints` · `ThorTranslation.registers` · `ThorTranslation.preserves` · `ThorTranslation.validated` · `ThorTranslation.composed` · `ThorTranslation.nested`

**Project replay** (`expr-interval/guard`)  Nested Boolean guards with effectful integer range calls and saved ordered arguments. Only reached operands are evaluated. `ThorFlow.Guard.run` · `ThorFlow.guard` · `ThorFlow.body`

**Odin replay** (`expr-interval/operands`)  For accepted interval, comparison switch, element, fixed index and slice pairs, related operand evaluations can use different private scalar variables. Preserve results, effects, stops, heap, saved spans and visible locals under related guards, continuations and cleanup. Operand simulation and reader fidelity are premises. `ThorTranslation.Operands` · `ThorTranslation.validated_sim` · `ThorTranslation.composed_sim`

**Model theorem** (`expr-interval/eager-bounds`)  Both resolved integer endpoints execute before the test, including a low miss. Compare directly at a closed maximum. `ThorValues.operate` · `ThorValues.operators` · `ThorTree.nesting`

**Open obligations**

- `expr-interval/extent` Relate typed endpoint conversions, signedness and rounding to emitted comparisons.
- `expr-interval/interaction` Compose non-integer and overloaded comparisons with both eager endpoints.

### expr-constraint

Membership in a type list compares types. Value lists and intervals in constraints compare constants. Require a constant constraint, introduce no runtime search and preserve native overload filtering.

**Reject the derivation if**  a nonconstant constraint is accepted, a runtime action is introduced or overload filtering changes.

[Example](../README.md#membership-in-generic-constraints) · [ranges](../tests/test_ranges.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_calls](../tests/test_translation_calls.py)

**Odin replay** (`expr-constraint/scalar-selection`)  Exact type substitution and unique overload selection in the scalar call grammar. The file reader checks the emitted chain for one or two members of a type list. The model also covers literal lists and open and closed integer intervals. `ThorCalls.holds` · `ThorCalls.filtering` · `ThorCalls.sole` · `ThorCallInput.checked`

**Open obligations**

- `expr-constraint/extent` Resolve type lists separately from value lists and intervals.
- `expr-constraint/interaction` Check generic constraints after dependent substitutions without evaluating witnesses.

### expr-ternary

Continuation across a supported line boundary has the meaning of a single-line ternary. Preserve nesting, native type context and comment boundaries. Require a matching colon and evaluate only the chosen result.

**Reject the derivation if**  an inactive expression runs or the selected value loses its expected type or arity.

[Example](../README.md#multiline-ternaries) · [thor](../tests/test_thor.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-ternary/choice`)  Only the selected arm runs, including when a guard or operand exits. `ThorExpr.source` · `ThorExpr.replay`

**Project replay** (`expr-ternary/branch`)  A single guard evaluation selects only the taken arm, including a comparison with a signed fixed-array access. Primitive effects and the guard interpretation are shared. `ThorFlow.conditional` · `ThorFlow.arm_result` · `ThorFlow.selected_once`

**Odin replay** (`expr-ternary/nested-selection`)  The continuation for the selected branch runs with the post-guard state. Integer if/else values with parenthesized nesting are linked to the exact conditional and child rewrites. `ThorTree.compile` · `ThorTree.fusion` · `ThorTree.nesting` · `ThorStructured.checked`

**Open obligations**

- `expr-ternary/extent` Prove continuation parsing and type joins for multiline expressions.
- `expr-ternary/interaction` Compose chosen-arm effects with helpers, traps and scoped owners.

### expr-repeat

`string * count` and `count * string` repeat bytes in order. Require a compile-time string and nonnegative integer constant. Zero repetitions yield an empty string. Preserve numeric multiplication and reject runtime repetition.

**Reject the derivation if**  repetition changes count, contents, operand effects, failure behavior or ownership.

[Example](../README.md#constant-string-repetition) · [string_repetition](../tests/test_string_repetition.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-repeat/copies`)  Successful byte repetition via binary doubling with a nonnegative literal count. The reader also checks the emitted size guards. `ThorExpr.source` · `ThorExpr.repetition` · `ThorExpr.replay`

**Project replay** (`expr-repeat/quota`)  Byte repetition by binary chunks and the result-size limit. The reader checks the helper tokens separately. `ThorText.observations` · `ThorText.copies_size` · `ThorText.twice` · `ThorText.binary_exact` · `ThorText.quota` · `ThorText.checked` · `ThorText.preserved`

**Project replay** (`expr-repeat/constant`)  Evaluate a nested constant string expression with parentheses, concatenation and repetitions on either side. Bind every inner repetition to the actual operand of its parent. Reject reused children and check postorder helper dependencies. `ThorText.Constant.eval` · `ThorText.composed` · `ThorText.checked`

**Model theorem** (`expr-repeat/width-guard`)  For any target byte quota, test a signed count by division before building bytes. The binary result length agrees with mathematical multiplication, including empty input. `ThorValues.allowed` · `ThorValues.length_copies` · `ThorValues.size_guard` · `ThorValues.operators` · `ThorTree.nesting`

**Open obligations**

- `expr-repeat/extent` Prove byte lengths, signed count rejection and overflow at each native width.
- `expr-repeat/interaction` Preserve nested repetition with concatenation and temporary ownership.

### expr-concat

`++` associates to the left at additive precedence. Concatenate constant arrays with matching element types into a fixed array, or equal slice types into a slice. Preserve order and shallow copies. Reject implicit array/slice mixing and runtime operands. Constant storage has no runtime delete obligation.

**Reject the derivation if**  concatenation changes operand order, resulting bytes, temporary lifetime or allocation behavior.

[Example](../README.md#constant-sequence-concatenation) · [concatenation](../tests/test_concatenation.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-concat/order`)  Ordered operands and sequence concatenation after compatible element types have been established. `ThorExpr.source` · `ThorExpr.ordered` · `ThorExpr.replay`

**Model theorem** (`expr-concat/shape`)  Require identical resolved nominal element, fixed or slice kind, and positive cell stride. Concatenation preserves the ordered cells without a deep copy. Constant classification is a premise. `ThorValues.join` · `ThorValues.extent` · `ThorValues.operators` · `ThorTree.nesting`

**Open obligations**

- `expr-concat/extent` Derive result extent and converted element values for each supported operand pair.
- `expr-concat/interaction` Preserve left grouping and evaluation order around spreads and calls.

### expr-power

Infix `**` associates right above multiplication and unary signs. Preserve native prefix expansion. Use compatible numeric types with native literal coercions. Reject a negative constant integer exponent and panic on a negative runtime integer exponent even without assertions. Preserve floating-point exponent semantics.

**Reject the derivation if**  power changes associativity, unary precedence, numeric interpretation or the evaluation count of a compound destination.

[Example](../README.md#exponentiation) · [power](../tests/test_power.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py)

**Finite check**  One overflowing cube at each signed and unsigned width of 8, 16, 32, 64 and 128 bits, in three build configurations.

**Odin replay** (`expr-power/math`)  Integer powers by squaring modulo the target width. Negative signed exponents trap. `ThorExpr.source` · `ThorExpr.power` · `ThorExpr.replay`

**Model theorem** (`expr-power/width`)  Interpretation of machine bits after an integer operation. The signed high bit changes subsequent comparisons. `ThorCore.reprInt` · `ThorCore.fits`

**Model theorem** (`expr-power/parse`)  Local binary precedence edges, including right-associated powers and a membership interval. Unary signs and grouped expressions are tested in the frontend. `ThorSyntax.edge` · `ThorSyntax.power_chain` · `ThorSyntax.left_chain` · `ThorSyntax.precedence`

**Project replay** (`expr-power/bits`)  Named integer operands, signed reinterpretation, runtime power, negative exponent traps, unary sign, closed natural powers and a single local compound place. The repeated common type witness does not evaluate either argument. `ThorNumeric.Site.run` · `ThorNumeric.bits_repr` · `ThorNumeric.integer_power` · `ThorNumeric.negative` · `ThorNumeric.folded` · `ThorNumeric.ordered` · `ThorNumeric.preserve`

**Odin replay** (`expr-power/signed-dispatch`)  Integer power by doubling and signed reinterpretation at any positive width. The byte reader checks the typed int call. Floating powers dispatch by width with identical operand bits under the Odin math primitive. `ThorValues.ipow` · `ThorValues.powered` · `ThorValues.dispatch` · `ThorValues.operators` · `ThorTree.nesting` · `ThorStructured.checked`

**Open obligations**

- `expr-power/extent` Cover floating and overloaded powers and all target widths.
- `expr-power/interaction` Prove compound assignment captures any computed destination exactly once.

### expr-struct

Apply supported field operations in declaration order, skipping explicit padding. Preserve the exact result type, field types and distinctness. Require each field operation to be defined. Select a compound assignment destination only once.

**Reject the derivation if**  a field is skipped, reordered or computed using the wrong numeric rule, layout or alias.

[Example](../README.md#struct-operators) · [struct_arithmetic](../tests/test_struct_arithmetic.py) · [struct_padding](../tests/test_struct_padding.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-struct/fields`)  Pairwise addition and subtraction of matching integer fields in declaration order, modulo the target width. `ThorExpr.source` · `ThorExpr.pointwise` · `ThorExpr.replay`

**Model theorem** (`expr-struct/update`)  One resolved scalar field update in a padding-free product preserves all other positions and the product length. `ThorCore.update` · `ThorCore.update_field`

**Project replay** (`expr-struct/plans`)  Same-type named operands, local compound places and flat integer fields for addition, subtraction and multiplication. Width and sign belong to each resolved field. Check the generated helper, projections, operation, operand order and store. Reject differing arity. `ThorFields.Site.run` · `ThorFields.fields` · `ThorFields.preserve`

**Model theorem** (`expr-struct/nested`)  Resolved product trees, including nested records and fixed arrays. Flattening preserves projection paths, nominal field types, ordered effects and failure. Padding contributes no cells. Select the compound place once, read after evaluating the right operand and store only a complete result. Assumes the resolved layout and primitive field operations. `ThorProducts.walk` · `ThorProducts.suffix` · `ThorProducts.traversal` · `ThorProducts.compound`

**Project replay** (`expr-struct/helpers`)  For the generated addition helper, compare all tested, written and read field names in order. Given the reflected layout predicates and the same per-field operation, both projections produce the same ordered writes. The host checks guards, layout discovery and the pinned runtime regions. `ThorCertificate.fieldPlan` · `ThorCertificate.field_operands` · `ThorCertificate.field_append`

**Model theorem** (`expr-struct/packed-layout`)  Execute the resolved per-field operators in declaration order. Omitting padding preserves the result and rejects inconsistent component counts. Layout and operator selection are premises. `ThorValues.record` · `ThorValues.padding` · `ThorValues.operators` · `ThorTree.nesting`

**Open obligations**

- `expr-struct/extent` Match actual nested field layout, padding, unions and overload selection.
- `expr-struct/interaction` Compose aliases and overlapping compound writes with per-field effects.

### loop-typed

A typed range binds the declared value type. A parenthesized typed index changes only the index binding. Preserve reference iteration and control transfers. Reject statically oversized fixed-array index domains. Check each visited dynamic index before narrowing even without assertions. Skip unvisited iterations.

**Reject the derivation if**  a typed loop binds the wrong index or element type, traverses a different range or mishandles a jump.

[Example](../README.md#typed-loop-bindings) · [typed_loops](../tests/test_typed_loops.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`loop-typed/range`)  Checked nonnegative indices at each visit and representable, nonnegative half-open literal ranges. Signed indices use their value bits. `ThorExpr.source` · `ThorExpr.visited` · `ThorExpr.range_same` · `ThorExpr.replay`

**Project replay** (`loop-typed/visits`)  Representable nonnegative literal half-open ranges of fixed integer type. Check helper identity and lexical scope at every nesting depth, including labeled breaks and continues. The separate index theorem checks narrowing per visited index. `ThorCompose.Range.run` · `ThorCompose.range_preserved` · `ThorCompose.loop_steps` · `ThorCompose.indices`

**Model theorem** (`loop-typed/conversion`)  Unsigned index range from zero through the last possible iteration for a resolved integer limit. `ThorHelpers.fits` · `ThorHelpers.loop_type`

**Odin replay** (`loop-typed/reached-entries`)  The range saves its endpoints. The index check precedes each reached binding for a resolved nonnegative domain. The file proof covers typed int ranges with variable bounds. No trip cutoff is assumed. `ThorSteps.visit` · `ThorSteps.index` · `ThorSteps.structure_preserved` · `ThorSteps.simulation` · `ThorStructured.checked`

**Open obligations**

- `loop-typed/extent` Prove binder type, overflow and iteration order for every iterable.
- `loop-typed/interaction` Preserve captured indices, continue, post and cleanup across nested loops.

### index-sequence

For a sequence of length `n`, a signed negative index `i` denotes mathematical `n + i`. Otherwise retain its value. Check before lossy narrowing. Checked element access requires `0 ≤ j < n` after normalization. Strings count bytes. Native map keys, enumerated arrays and pointer accesses keep Odin semantics.

**Reject the derivation if**  an index uses the wrong captured base, length, signed offset, element type or bounds decision.

[Example](../README.md#negative-indices-and-slices) · [rust_compiler](../tests/test_rust_compiler.py) · [signed_slice_interactions](../tests/test_signed_slice_interactions.py) · [readme_examples](../tests/test_readme_examples.py) · [semantics](../tests/test_semantics.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_input](../tests/test_translation_input.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [translation_index_pilot](../tests/test_translation_index_pilot.py) · [rust_syntax_cache](../tests/test_rust_syntax_cache.py) · [index_general](../tests/test_index_general.py)

**Finite check**  All indices from −3 through 2 on a three-element slice, with length treated as an excluded element boundary.

**Model theorem** (`index-sequence/range`)  The accepted mathematical index interval is precisely [-n, n) for a length n sequence. `ThorSemantics.offset` · `ThorSemantics.element_range`

**Model theorem** (`index-sequence/widen`)  For lengths below 2^127, signed i128 normalization fits even at the minimum integer. Unsigned indices retain their value. `ThorTranslation.nativeLocation` · `ThorTranslation.widened_fits` · `ThorTranslation.unsigned`

**Model theorem** (`index-sequence/narrow`)  A normalized in-bounds index round-trips through the chosen finite width when the length fits. `ThorTranslation.nativeLocation` · `ThorTranslation.narrow_checked`

**Model theorem** (`index-sequence/bounds`)  Relate inclusive helper limits to the strict native element guard. Compare liveness, permission, extent and position in the current heap. `ThorTranslation.nativeLocation` · `ThorTranslation.element_guard` · `ThorTranslation.location`

**Model theorem** (`index-sequence/read-write`)  The normalized read or store has the source result and final world given the same operand actions. `ThorTranslation.nativeLocation` · `ThorTranslation.reading` · `ThorTranslation.writing`

**Odin replay** (`index-sequence/location`)  Integer array and slice reads and addresses, with checked normalization and constant folding for known array lengths. Native integer widths and the sequence runtime are assumptions. `ThorTranslation.nativeLocation` · `ThorTranslation.preserves` · `ThorTranslation.validated` · `ThorTranslation.composed` · `ThorTranslation.nested`

**Model theorem** (`index-sequence/normalized`)  Native checked read on a normalized position in a live integer view. The normalization occurs exactly once. `ThorCore.nativeRead` · `ThorCore.normalized`

**Project replay** (`index-sequence/numeric`)  Signed integer subscript on a saved integer slice or dynamic array. The two captures are simple references and bounds checks are active. Enumerated indices are a separate native operation. `ThorLibrary.Subscript.run` · `ThorLibrary.numeric_access` · `ThorLibrary.subscript_once` · `ThorLibrary.subscript`

**Model theorem** (`index-sequence/bound`)  Widened checked negative and nonnegative bounds, with distinct element and slice endpoints. `ThorHelpers.bound` · `ThorHelpers.normalized`

**Project replay** (`index-sequence/place`)  Checked signed int indexing of a fixed integer array by a simple bound. The place and value agree for every signed index, including negative indices and traps. The host reader supplies the extent, binding and capture mode. `ThorFlow.Element.place` · `ThorFlow.element_index` · `ThorFlow.element_place` · `ThorFlow.element_read`

**Odin replay** (`index-sequence/operands`)  For accepted interval, comparison switch, element, fixed index and slice pairs, related operand evaluations can use different private scalar variables. Preserve results, effects, stops, heap, saved spans and visible locals under related guards, continuations and cleanup. Operand simulation and reader fidelity are premises. `ThorTranslation.Operands` · `ThorTranslation.validated_sim` · `ThorTranslation.composed_sim` · `ThorTranslation.bound_action` · `ThorTranslation.use_action`

**Odin replay** (`index-sequence/place-expansion`)  For checked ASCII place inputs, a successful computed-index replay ties the actual output bytes to the derived operations, captures, address versus value use, site locations and checked helper forms. Assumes the standard sequence package. Evaluation remains a separate obligation. `ThorInput.generated` · `ThorInput.reconstructed`

**Odin replay** (`index-sequence/captured-address`)  Integer slice element helpers save a header before the bound. Direct nonnegative literals need no adjustment. A read-only view cannot grant a writable address and a retired generation cannot be committed in the model. `ThorEvaluation.address` · `ThorEvaluation.address_order` · `ThorEvaluation.pinning` · `ThorEvaluation.saved_cell` · `ThorEvaluation.permission` · `ThorEvaluation.retired`

**Project replay** (`index-sequence/signed-emitter`)  Check the generated and handwritten straight-line [slice read kernels](validation/translation-index.md) against their spelling, render order, failure propagation and text semantics. Assumes Rust primitives, argument selection and the Code text projection. `ThorIndexPlan.run` · `ThorIndexPlan.shipped` · `ThorIndexPlan.implementation` · `ThorIndexPlan.buffer` · `ThorIndexPlan.text` · `ThorIndexPlan.refinement`

**Project replay** (`index-sequence/signed-plan`)  Preserve checked reads under arbitrary nesting of signed subscript operands, with a saved view, ordered effects, traps and divergent operands. Prove the last element for every valid view. Scalar leaves use the existing machine. `ThorIndex.translate` · `ThorIndex.sequence` · `ThorIndex.width` · `ThorIndex.element` · `ThorIndex.last` · `ThorIndex.witness_erased` · `ThorIndex.compose` · `ThorIndex.context` · `ThorIndex.embedding` · `ThorIndex.compiled` · `ThorIndex.from_source` · `ThorIndex.abort_index` · `ThorIndex.divergent`

**Project replay** (`index-sequence/signed-files`)  Construct and compare the [three closed source images](validation/translation-index.md) through the independent reader and prove helper agreement for every argument state. Production file delivery and general Odin parsing remain outside the model. `ThorIndexBytes.output` · `ThorIndexBytes.resolved` · `ThorIndexBytes.same_type` · `ThorIndexBytes.printed` · `ThorIndexBytes.constructed` · `ThorIndexBytes.agreement` · `ThorIndexBytes.pilot`

**Project replay** (`index-sequence/signed-serialization`)  Prove both directions of the restricted Rust schedule encoding and decode the checked-in module. The decoder runs in the proof audit, outside normal builds. `ThorIndexDecode.decode` · `ThorIndexDecode.serialization` · `ThorIndexDecode.first` · `ThorIndexDecode.enough` · `ThorIndexDecode.unpacked` · `ThorIndexDecode.roundtrip` · `ThorIndexDecode.installed` · `ThorIndexDecode.exact_blocks` · `ThorIndexDecode.exact_source`

**Project replay** (`index-sequence/signed-composition`)  Connect the decoded schedule to the text projection, ordered effects, typed reads, the signed runtime guard spelling and complete-key cache model. The [pilot](validation/translation-index.md) documents the three closed inputs, trust boundary and remaining implementation obligations. `ThorIndexBridge.replay` · `ThorIndexBridge.binding` · `ThorIndexBridge.private_names` · `ThorIndexBridge.finish` · `ThorIndexBridge.child` · `ThorIndexBridge.tree` · `ThorIndexBridge.final_text` · `ThorIndexBridge.success` · `ThorIndexBridge.failure` · `ThorIndexBridge.all_values` · `ThorIndexBridge.all_traps` · `ThorIndexBridge.counterexamples` · `ThorIndexBridge.call_last` · `ThorIndexBridge.evaluated` · `ThorIndexBridge.warm` · `ThorIndexBridge.publication` · `ThorIndexBridge.delivered` · `ThorIndexBridge.replay_plan` · `ThorIndexBridge.decoded` · `ThorIndexBridge.body` · `ThorIndexBridge.runtime_read` · `ThorIndexBridge.runtime_source` · `ThorIndexBridge.guard_spelling` · `ThorIndexBridge.overload` · `ThorIndexBridge.representable` · `ThorIndexBridge.guard_changes` · `ThorIndexBridge.actual_guard` · `ThorIndexBridge.file` · `ThorIndexBridge.package_model`

**Project replay** (`index-sequence/signed-input`)  Derive spans, arguments and the helper call from checked source. For three complete pilot inputs the symbolic layout agrees with the previous file specification for every prefix salt and path. The independent edit-list image agrees for all admissible paths and salts. Syntax outside the closed reader stays open. `ThorIndexSource.compileFile` · `ThorIndexSource.lookup` · `ThorIndexSource.projected` · `ThorIndexSource.resolved` · `ThorIndexSource.lower_total` · `ThorIndexSource.total` · `ThorIndexSource.splitWord` · `ThorIndexSource.parameters_from_input` · `ThorIndexSource.pieces` · `ThorIndexSource.headTitle` · `ThorIndexSource.helperTitle` · `ThorIndexSource.same_layout` · `ThorIndexSource.same_image` · `ThorIndexSource.written` · `ThorIndexSource.edited` · `ThorIndexSource.independent`

**Project replay** (`index-sequence/signed-dispatch`)  Reconstruct a unique frontend packet and check the reported roles, value parameters and inherited modes. Check the exact read branch and mode excerpts. Earlier exits and the protocol adapter are tested on observed invocations. `ThorIndexRoute.extract` · `ThorIndexRoute.nearest` · `ThorIndexRoute.selected` · `ThorIndexRoute.anchored` · `ThorIndexRoute.projected_packet` · `ThorIndexRoute.agree` · `ThorIndexRoute.installed` · `ThorIndexRoute.linked`

**Project replay** (`index-sequence/signed-inverse`)  Parse the copied Odin header, recover actual arguments from the complete checked helper grammar and interpret the typed call. The grammar is limited to a single saved read with an immediate negative or integer parameter. `ThorIndexOdin.readFile` · `ThorIndexOdin.statement_text` · `ThorIndexOdin.spelling` · `ThorIndexOdin.fields` · `ThorIndexOdin.inverse` · `ThorIndexOdin.semantics` · `ThorIndexOdin.reread`

**Project replay** (`index-sequence/signed-handoff`)  Construct the [pilot](validation/translation-index.md) from its inputs, prove preservation on the source-only domain and for each accepted observation, including agreement with independent edits and modeled cache histories. The OS, observed files, package selection and general Rust execution remain external. `ThorIndexDelivery.accepts` · `ThorIndexDelivery.typed` · `ThorIndexDelivery.examples` · `ThorIndexDelivery.construct` · `ThorIndexDelivery.input_iff` · `ThorIndexDelivery.unique` · `ThorIndexDelivery.changed` · `ThorIndexDelivery.observed` · `ThorIndexDelivery.domain` · `ThorIndexDelivery.preserves` · `ThorIndexDelivery.pilot` · `ThorIndexDelivery.accepted` · `ThorIndexDelivery.all_paths` · `ThorIndexDelivery.exact_pair` · `ThorIndexDelivery.handoff`

**Project replay** (`index-sequence/signed-roles`)  Resolve frontend span candidates in insertion order with descendant priority. Recover the direct return and parameter fields and pin the Rust tie breaker. Excludes parser extensions and edited input. `ThorIndexFrontend.parse` · `ThorIndexFrontend.priority` · `ThorIndexFrontend.restored` · `ThorIndexFrontend.differs` · `ThorIndexFrontend.installed_roles`

**Project replay** (`index-sequence/signed-rows`)  Construct the pre-resolution rows from input tokens for two procedure signatures and an empty entry point. Prove agreement for the three closed files. `ThorIndexRows.buildRows` · `ThorIndexRows.recognized` · `ThorIndexRows.produced` · `ThorIndexRows.source`

**Project replay** (`index-sequence/signed-gates`)  Interpret access guards for direct signed reads with ordinary by-value parameters. Check the complete Rust path through the slice call and the helper spellings. Primitive queries are modeled. `ThorIndexDispatch.dispatch` · `ThorIndexDispatch.reaches` · `ThorIndexDispatch.enters` · `ThorIndexDispatch.bypassed` · `ThorIndexDispatch.installed_path` · `ThorIndexDispatch.installed_helpers`

**Project replay** (`index-sequence/signed-records`)  Prove exact request separation under arbitrary bucket and digest collisions for completed parser records, interrupted attempts and evictions. The store models completed publications, not arbitrary external edits. `ThorIndexCache.read` · `ThorIndexCache.width` · `ThorIndexCache.number` · `ThorIndexCache.cancel` · `ThorIndexCache.separate` · `ThorIndexCache.stripped` · `ThorIndexCache.peeled` · `ThorIndexCache.inspected` · `ThorIndexCache.bound` · `ThorIndexCache.originated` · `ThorIndexCache.member` · `ThorIndexCache.hit` · `ThorIndexCache.fetched` · `ThorIndexCache.transparent` · `ThorIndexCache.installed_codec`

**Project replay** (`index-sequence/signed-arena`)  Serialize and independently decode the normalized node table through interned strings and numeric links for the three closed files. Excludes the protocol and project metadata suffix. `ThorIndexArena.packetOf` · `ThorIndexArena.roundtrip` · `ThorIndexArena.restores`

**Project replay** (`index-sequence/signed-production`)  Prove the token, parser cache, dispatch, rendering and read semantics composition for the three closed files. The raw byte replay uses the same decoder on both paths. The executable and OS remain external. `ThorIndexProduction.produce` · `ThorIndexProduction.from_writer` · `ThorIndexProduction.same_stdout` · `ThorIndexProduction.unchanged` · `ThorIndexProduction.issued` · `ThorIndexProduction.both` · `ThorIndexProduction.raw_erasure` · `ThorIndexProduction.output` · `ThorIndexProduction.arena_agrees` · `ThorIndexProduction.closed` · `ThorIndexProduction.refinement` · `ThorIndexProduction.composed`

**Project replay** (`index-sequence/signed-external`)  Derive the visitor tree and separate declaration separators from bytes, independently of the flat row builder, for the three direct files. `ThorIndexExternal.frontend` · `ThorIndexExternal.agreement` · `ThorIndexExternal.same_input`

**Project replay** (`index-sequence/signed-protocol`)  Decode complete restricted parser responses including unordered maps, absent spans and separators. Prove the canonical writer and both cache paths agree for the three inputs. Check actual native responses separately. `ThorIndexProtocol.decode` · `ThorIndexProtocol.roundtrip` · `ThorIndexProtocol.cold` · `ThorIndexProtocol.restored` · `ThorIndexProtocol.transport`

**Project replay** (`index-sequence/signed-resolver`)  Derive lexical visibility, field identity, slot and type from restored links. Compare the three decisions to dispatch and check native symbol queries on the direct fragment. `ThorIndexResolve.resolveIndex` · `ThorIndexResolve.nearest` · `ThorIndexResolve.visible` · `ThorIndexResolve.stable` · `ThorIndexResolve.agrees` · `ThorIndexResolve.dispatches`

**Project replay** (`index-sequence/signed-state`)  Follow distinct by-value captures, helper reservation and reuse, stack restoration, sequence import and the resulting bytes in the direct file-local lowering state. `ThorIndexState.compile` · `ThorIndexState.capture_order` · `ThorIndexState.balanced` · `ThorIndexState.occupied` · `ThorIndexState.reuse` · `ThorIndexState.captured` · `ThorIndexState.built` · `ThorIndexState.assembled` · `ThorIndexState.emitted`

**Project replay** (`index-sequence/signed-publication`)  Prove exact output after arbitrary prior interruptions in the managed package, under stable paths, atomic operations and a single writer. Connect the delivered bytes to checked read semantics. `ThorIndexPublish.build` · `ThorIndexPublish.atomic` · `ThorIndexPublish.complete` · `ThorIndexPublish.outside` · `ThorIndexPublish.interrupted` · `ThorIndexPublish.exact_files` · `ThorIndexPublish.tracked_after` · `ThorIndexPublish.retained` · `ThorIndexPublish.retry` · `ThorIndexPublish.lost_on_early_commit` · `ThorIndexPublish.delivered`

**Project replay** (`index-sequence/signed-raw-equivalence`)  Permit raw cache records from different writers with different role orders. Derive dispatch, text and retry equivalence from the decoded responses for the requested input alone. `ThorIndexReplay.execute` · `ThorIndexReplay.provenance` · `ThorIndexReplay.replay_hit` · `ThorIndexReplay.replay` · `ThorIndexReplay.same` · `ThorIndexReplay.retry`

**Project replay** (`index-sequence/operand-policy`)  The generated decisions keep keys and endpoints read-only under arbitrarily many inline projections. Only present operands are scheduled, left to right, and unsigned calls require capture. The surrounding Rust supplies the classification. `ThorIndexProgram.edge` · `ThorIndexProgram.scheduled` · `ThorIndexProgram.nested_key` · `ThorIndexProgram.unsigned_capture`

**Project replay** (`index-sequence/source-admission`)  Arbitrary directly returned signed reads passing input-only admission, with grouped parameters and declaration-based captures. Prove lexical lookup, rendering, raw replay, managed publication and read semantics in the model. This does not certify unrestricted native compiler executions. `ThorIndexGeneral.admit` · `ThorIndexGeneral.scope` · `ThorIndexGeneral.resolution` · `ThorIndexGeneral.captures` · `ThorIndexGeneral.arguments` · `ThorIndexGeneral.closed` · `ThorIndexGeneral.assembled` · `ThorIndexGeneral.accepted` · `ThorIndexGeneral.alternate` · `ThorIndexGeneral.delivered`

**Project replay** (`index-sequence/storage-limits`)  Through 128-bit signed and unsigned inputs, prove check-before-narrow, exact extent, borrowed rights, invalidation, UTF-8 byte reads, bypass of the signed path for native keys, and early failure of nested operations and writes. Assumes a correctly represented live backing region and the existing native semantics. `ThorIndexStorage.checked` · `ThorIndexStorage.machine` · `ThorIndexStorage.limit` · `ThorIndexStorage.range` · `ThorIndexStorage.exact_length` · `ThorIndexStorage.invalidated` · `ThorIndexStorage.no_widen` · `ThorIndexStorage.access` · `ThorIndexStorage.byte_read` · `ThorIndexStorage.bypass` · `ThorIndexStorage.key_failure` · `ThorIndexStorage.early_failure` · `ThorIndexStorage.address_failure`

**Project replay** (`index-sequence/computed-file`)  Check all emitted bytes against the derived helper grammar and prove operand and frame equivalence for the admitted checked files. This uses the semantics of the modeled instructions and assumes their Odin spellings have those semantics. `ThorExprReplay.accepts` · `ThorExprReplay.checked` · `ThorExprReplay.only` · `ThorExprReplay.unique` · `ThorExprReplay.changed`

**Project replay** (`index-sequence/computed-delivery`)  Preserve the derived layout after two cache reads given a successful parser and arena round trip and matching symbol links. Link managed publication to the expression certificate under the single-writer model. `ThorExprDelivery.replay` · `ThorExprDelivery.agreement` · `ThorExprDelivery.restored` · `ThorExprDelivery.cache` · `ThorExprDelivery.delivered`

**Open obligations**

- `index-sequence/extent` Derive actual base capture and exactly-once evaluation even for effectful computed places.
- `index-sequence/representation` Prove machine widths and byte indexing of strings and preserve native map, enum and pointer indexing.
- `index-sequence/interaction` Compose overlapping indexed writes with partial failure and per-file bounds policies.

### index-view

Evaluate base then supplied bounds once in source order. Evaluating a slice base captures its header, before evaluating the index or bounds, without copying the elements. Rebinding the slice variable during that evaluation leaves the captured view unchanged. Normalize supplied bounds independently against that view. Omitted low and high default to zero and length. Apply native half-open slicing rules without clamping. Preserve addressability of array storage and native readonly restrictions.

**Reject the derivation if**  a view changes its base identity, low or high endpoint, length, evaluation order or writability.

[Example](../README.md#negative-indices-and-slices) · [signed_slice_interactions](../tests/test_signed_slice_interactions.py) · [rust_array_capture_reads](../tests/test_rust_array_capture_reads.py) · [readme_examples](../tests/test_readme_examples.py) · [semantics](../tests/test_semantics.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_library](../tests/test_translation_library.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [index_general](../tests/test_index_general.py) · [translation_index_pilot](../tests/test_translation_index_pilot.py)

**Finite check**  All valid bounds and omissions for the fixed test sequence. Also compare all ordered normalized pairs from −3 through 3 for a three-element slice.

**Model theorem** (`index-view/capture`)  Captured header and post-index heap on a successful evaluation. `ThorSemantics.index` · `ThorSemantics.snapshot`

**Model theorem** (`index-view/projection`)  Two supplied bounds within a fixed-length view. No permission amplification or new ownership. `ThorSemantics.project` · `ThorSemantics.subview`

**Odin replay** (`index-view/slice`)  Checked integer array and slice views with independent defaults. Save the original header, evaluate the supplied endpoints and preserve the loan. Native type resolution and the sequence runtime are assumed. `ThorTranslation.nativeSlice` · `ThorTranslation.slicing` · `ThorTranslation.registers` · `ThorTranslation.preserves` · `ThorTranslation.validated` · `ThorTranslation.composed` · `ThorTranslation.nested`

**Project replay** (`index-view/endpoint`)  One named high endpoint on a named sequence in a supported output call. The header precedes the endpoint. The checked projection includes negative bounds and traps. `ThorLibrary.High.run` · `ThorLibrary.high` · `ThorFlow.body`

**Model theorem** (`index-view/write`)  Capture the view before nested endpoint actions. The read sees writes through the saved view, retains its original length across rebinding, and rejects a retired generation. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorCompose.captured_write` · `ThorTranslation.slicing` · `ThorNested.invalidated`

**Model theorem** (`index-view/overlap`)  A contained subrange cannot gain write permission. Overlapping views of the same live generation agree on their common addresses. `ThorRegions.subview` · `ThorRegions.nested` · `ThorRegions.overlap`

**Project replay** (`index-view/saved`)  Nested literal slices retain the captured base, extent and write permission on both sides. Requires a live backing generation. `ThorHeap.window` · `ThorHeap.window_preserved` · `ThorHeap.saved`

**Odin replay** (`index-view/operands`)  For accepted interval, comparison switch, element, fixed index and slice pairs, related operand evaluations can use different private scalar variables. Preserve results, effects, stops, heap, saved spans and visible locals under related guards, continuations and cleanup. Operand simulation and reader fidelity are premises. `ThorTranslation.Operands` · `ThorTranslation.validated_sim` · `ThorTranslation.composed_sim` · `ThorTranslation.endpoints_action`

**Model theorem** (`index-view/spans`)  Reading and saving a borrowed window preserves agreement on the base, size and writability even when private scalar slots differ. Window endpoints here are natural numbers. The source-to-slot mapping is assumed. `ThorHeap.view` · `ThorHeap.view_sim` · `ThorHeap.save_sim` · `ThorHeap.window_sim`

**Odin replay** (`index-view/computed-endpoints`)  An admitted half-open integer slice saves its base and evaluates each supplied bound once before projection, including omitted and negative endpoints. Copies retain the range and permissions. No three-index slicing or capacity claim. `ThorEvaluation.targetSection` · `ThorEvaluation.sections`

**Project replay** (`index-view/typed-nesting`)  Arbitrary typed sequencing of range projections, reads and addresses, with checked or unchecked guards, divergence, parallel assignments and repeated destinations. The world supplies a view and operand meaning, not a proof of all concrete storage representations. `ThorIndexExpressions.target` · `ThorIndexExpressions.installed` · `ThorIndexExpressions.endpoints` · `ThorIndexExpressions.preserves` · `ThorIndexExpressions.saved` · `ThorIndexExpressions.writes` · `ThorIndexExpressions.nested`

**Project replay** (`index-view/branch-rendering`)  The complete live normalized branch, conditional on the supplied captures and storage choice. Covers endpoint omissions, pointer results, saved and reused arrays, checked mode and the optimized slice read. Replay positive and mutated production text. `ThorIndexRendering.readBody` · `ThorIndexRendering.spelling` · `ThorIndexRendering.optimized` · `ThorIndexRendering.exact` · `ThorIndexRendering.unsigned_route` · `ThorIndexRendering.installed`

**Open obligations**

- `index-view/extent` Establish the correct length or capacity and permission for each slicing form.
- `index-view/interaction` Compose nested reslicing with omitted endpoints, reallocations and escaping borrows.

### format-fields

In quoted or raw f-strings emit literal spans and fields in order. Doubled braces escape braces. Evaluate each selected value once, then its dynamic width once. Use the [format table](../README.md#f-string-format-reference) for flags, precision, verbs and type interactions.

**Reject the derivation if**  a field, escape, conversion, width or precision uses a different value, order or output.

[Example](../README.md#formatted-strings) · [dynamic_width](../tests/test_dynamic_width.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_library](../tests/test_translation_library.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Project replay** (`format-fields/order`)  Named owned f-string with literal segments and distinct plain captures, optional string conversion and constant names. Replay checks field order and result storage. Rendering individual values remains a shared operation. `ThorLibrary.Format.run` · `ThorLibrary.format_order` · `ThorFlow.body`

**Model theorem** (`format-fields/chunks`)  Concatenation of literals and rendered fields in capture order. Formatting a single value is a parameter. `ThorHelpers.appendChunks` · `ThorHelpers.format`

**Odin replay** (`format-fields/decimal-service`)  Check canonical decimal interpolation between two literal chunks. Use an arbitrary common integer renderer and preserve the order of writes. `ThorServices.source` · `ThorServices.numeric` · `ThorServices.agrees` · `ThorServiceInput.checked`

**Open obligations**

- `format-fields/extent` Match every format grammar option to bytes, width, precision and argument types.
- `format-fields/interaction` Preserve escaped braces, nested interpolation and errors in evaluation order.

### format-life

Named allocated text is owned. Release temporary interpolated arguments after their last enclosing use on the executed path. Preserve returned and stored text. `f!` passes cleanup responsibility to the recipient. An unselected fallback produces no text.

**Reject the derivation if**  a temporary outlives its allocator, an escaping result is reclaimed or a named owner silently loses its cleanup duty.

[Example](../README.md#formatted-strings) · [formatting_buffers](../tests/test_formatting_buffers.py) · [or_else_lists](../tests/test_or_else_lists.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_library](../tests/test_translation_library.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_owners](../tests/test_translation_owners.py)

**Odin replay** (`format-life/release`)  A single print with a temporary formatted value captures it before use and releases it when the scope unwinds. The formatter and allocator are trusted. `ThorStorage.deferred` · `ThorStorage.lexical` · `ThorStorage.last_owner` · `ThorStorage.replay`

**Project replay** (`format-life/transfer`)  Properties of resolved source outcomes carry to the target, including modeled clone, final-slot cleanup and a single scalar interpolation. The source safety proof is a premise. `ThorLink.Preserves` · `ThorLink.safety` · `ThorLink.project`

**Project replay** (`format-life/build`)  Named owned f-string with literal segments and distinct plain captures, optional string conversion and constant names. Replay checks field order and result storage. Rendering individual values remains a shared operation. `ThorLibrary.Format.run` · `ThorLibrary.format_order` · `ThorFlow.body`

**Project replay** (`format-life/print`)  For the modeled temporary print calls, captures are read in source order and handed to the same output operation. The ledger checks the grouping flag, terminator, captures and cleanup. The formatter, allocator and I/O remain trusted. `ThorLibrary.PrintSite.run` · `ThorLibrary.print_order`

**Odin replay** (`format-life/enclosing-use`)  Check the generated buffer, capture and expression scope for one decimal interpolation in fmt.println. The operational model distinguishes selected temporaries, retained results and skipped expressions. Formatting primitives are assumed. `ThorLifetime.argument` · `ThorLifetime.temporary` · `ThorLifetime.retained` · `ThorLifetime.exits` · `ThorOwnerInput.checked`

**Open obligations**

- `format-life/extent` Derive temporary escape and cleanup points for each argument position.
- `format-life/interaction` Preserve named ownership and temporary cleanup through branches, calls and returns.

### format-helpers

Apply the [formatting contracts](interpolation-formatting.md) for destination, capacity, length, custom formatters and error handling. Keep input evaluation separate from output writes. A view into caller storage stays borrowed.

**Reject the derivation if**  a formatter writes the wrong destination, violates capacity or length, or turns a borrowed result into an owner.

[Example](../README.md#formatting-helpers) · [formatting](../tests/test_formatting.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_services](../tests/test_translation_services.py)

**Odin replay** (`format-helpers/owned-buffer`)  Derive the capture, reserved builder, typed default spec, transfer, destruction, destination cleanup and imports from the complete source. Successful allocation and the meaning of the private buffer API are explicit assumptions. `ThorServiceInput.formatFile` · `ThorServices.agrees` · `ThorServiceInput.checked` · `ThorServiceInput.package_checked`

**Open obligations**

- `format-helpers/extent` Match every formatting helper signature and conversion to the native implementation.
- `format-helpers/interaction` Check caller context and allocation when a helper is nested in another interpolation.

### collection-build

Visit the source according to its iterator. Test the filter once per visit before producing output. Evaluate a kept map key before its value. Preserve sequence order, last value for repeated map keys and set deduplication. Evaluate each kept spread once. Checked allocation failure releases the construction buffer and panics. Elements remain shallow.

**Reject the derivation if**  a filter, source, key or value runs at the wrong time or yields different elements, order guarantees or cleanup.

[Example](../README.md#collection-comprehensions) · [evaluation_order](../tests/test_evaluation_order.py) · [comprehensions](../tests/test_comprehensions.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_library](../tests/test_translation_library.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_services](../tests/test_translation_services.py)

**Finite check**  Every filter subset of a three-element source, with map and spread traces.

**Odin replay** (`collection-build/loop`)  A filtered comprehension produces the kept values in order with successful storage operations. `ThorControl.source` · `ThorControl.build` · `ThorControl.finished` · `ThorControl.replay`

**Project replay** (`collection-build/range`)  One scoped integer comprehension over a literal half-open interval. Compare ordered results and final storage for a single arithmetic map without filtering. `ThorLibrary.RangeMap.run` · `ThorLibrary.range_finish` · `ThorFlow.body`

**Project replay** (`collection-build/slice`)  Slice builder with one selected scalar expression and a separate finalization step. `ThorLibrary.SliceMap.run` · `ThorLibrary.slice_finish`

**Model theorem** (`collection-build/compose`)  Nested guards and producers, including failures. This collector traverses a captured list. Live collection reads require a view and per-visit action. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorControl.finished`

**Model theorem** (`collection-build/transfer`)  Compose a stateful ordered comprehension with ownership transfer on success. The transfer operation and allocation behavior are parameters. `ThorControl.builder` · `ThorHelpers.transfer_builder`

**Project replay** (`collection-build/filled`)  For an invariant integer expression and a signed upper bound, the scoped slice builder evaluates the bound once and the body once per reached item. Empty ranges skip the expression. Final allocation and binding identities are assumed. `ThorLibrary.FilledRange.run` · `ThorLibrary.filled_finish` · `ThorLibrary.filled_empty`

**Odin replay** (`collection-build/captured-sequence`)  Check the complete emitted helper for an integer slice comprehension with literal factor. Bound each operand and product in a signed 64-bit int. Preserve each visit, multiplication, type witness, location, transfer and cleanup. `ThorServiceInput.collectionFile` · `ThorServices.iteration` · `ThorServiceInput.width` · `ThorServiceInput.fits` · `ThorServiceInput.portable` · `ThorServices.agrees` · `ThorServiceInput.checked` · `ThorServiceInput.package_checked`

**Open obligations**

- `collection-build/extent` Account for filtering, growth, element conversion and empty inputs.
- `collection-build/interaction` Compose early exits, partial construction and cleanup of owned elements.

### collection-set

`set[T]` requires valid homogeneous map keys. Duplicate insertion or absent removal preserves contents. Iteration order is unspecified. A copied header aliases the table. A nonmutating union, intersection, difference or symmetric difference produces an independent table with shallow keys. In-place operations must handle aliases. Deletion does not free borrowed keys.

**Reject the derivation if**  set membership, key lifetime, insertion, removal or alias behavior differs.

[Example](../README.md#sets) · [vet_set_ownership](../tests/test_vet_set_ownership.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_services](../tests/test_translation_services.py)

**Odin replay** (`collection-set/populate`)  Nonempty int literals including effectful duplicates, membership, count and destruction of the selected slot. Count and destruction are shared runtime operations. `ThorSets.source` · `ThorSets.populated` · `ThorSets.dedup` · `ThorSets.replay`

**Model theorem** (`collection-set/algebra`)  Pointwise union, intersection, difference and symmetric difference under arbitrary nested evaluations. Observations are by key, with no assumption about iteration order or allocation identity. `ThorSets.algebra` · `ThorSets.set_operation` · `ThorCompose.compose`

**Open obligations**

- `collection-set/extent` Relate key identity, duplicates and every set operator to the concrete container.
- `collection-set/interaction` Preserve ownership on replacement and removal through shallow aliases.

## Selection and optional results

### switch-result

Evaluate a runtime selector once or use true when omitted. Select the first matching arm. Evaluate only its results, left to right, preserving each contextual type and the number of results. Require coverage or a default. A diverging arm can fill any required positions because it cannot complete. A fabricated value missing from an exhaustive enum switch must trap.

**Reject the derivation if**  an arm supplies the wrong result positions, type, evaluation order or completion path.

[Example](../README.md#switch-expressions) · [switch_results](../tests/test_switch_results.py) · [switch_diverging](../tests/test_switch_diverging.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`switch-result/choice`)  An integer selector chooses one arm. Only the chosen value expression runs. `ThorControl.source` · `ThorControl.skip` · `ThorControl.replay`

**Project replay** (`switch-result/delivery`)  Implicit scalar returns and comparison classifiers inside a project with shared enclosing bindings. `ThorFlow.Body.render` · `ThorFlow.body`

**Odin replay** (`switch-result/saved-selector`)  Save the selector once and evaluate only the chosen result. The byte reader reconstructs comparison arms with literal integer results, a default and a single captured selector. `ThorTree.eval` · `ThorTree.nesting` · `ThorStructured.checked` · `ThorStructured.package_checked`

**Open obligations**

- `switch-result/extent` Check exhaustive coverage and type joins for every result shape.
- `switch-result/interaction` Route multi-value results through expression, assignment and return contexts.

### switch-skip

Only a switch supplying the entire right side of ordinary `=`, with optional parentheses, admits a bare `break` arm. Evaluate destination locations once before selection. That arm skips every store and continues after the assignment. It does not break a surrounding loop. Require exhaustiveness and reject fallthrough.

**Reject the derivation if**  a skipped assignment writes the target or evaluates an operand that must be skipped.

[Example](../README.md#switch-expressions) · [switch_results](../tests/test_switch_results.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_structured](../tests/test_translation_structured.py)

**Finite check**  48 traces combining four bounds, four exit choices and three values that trigger the jump. Compare both Lean interpreters and three native configurations with an independent event list.

**Odin replay** (`switch-skip/bypass`)  An already resolved destination is left unchanged by a break arm. `ThorControl.source` · `ThorControl.skip` · `ThorControl.replay`

**Model theorem** (`switch-skip/write`)  Select after evaluating the destination. A canceled arm skips the payload and store. Failed bounds stop before further tests. `ThorCompose.switchStore` · `ThorCompose.compose` · `ThorTranslation.first_match`

**Model theorem** (`switch-skip/mask`)  Capture all left places before the selected expression. A skipped assignment preserves the post-selection state for any number of aliased destinations. `ThorTree.assignTarget` · `ThorTree.capture` · `ThorTree.skip_stores`

**Open obligations**

- `switch-skip/extent` Establish the exact destinations and write mask selected by each arm.
- `switch-skip/interaction` Preserve skipped places in parallel assignments with aliasing and effects.

### switch-compare

A comparison case uses the saved selector as left operand of `<`, `<=`, `>`, `>=` or `!=`. Ordinary cases express equality. Use compatible typed comparisons and preserve first-match ordering with overlapping predicates. A comparison needs a value selector.

**Reject the derivation if**  the selector is reevaluated, a later comparison executes after a match or the first matching arm changes.

[Example](../README.md#comparison-switch-cases) · [switch_comparisons](../tests/test_switch_comparisons.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_sites](../tests/test_translation_sites.py) · [translation_program](../tests/test_translation_program.py) · [translation_nesting](../tests/test_translation_nesting.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_structured](../tests/test_translation_structured.py)

**Finite check**  All 49 integer pairs from −3 through 3 for each of the five comparison prefixes without a default and a three-arm expression with a default.

**Odin replay** (`switch-compare/tests`)  Integer statement and value switches. Prove selection of the first matching arm or default, including lazy grouped alternatives. Arm code is a continuation. Native type resolution is assumed. `ThorTranslation.first` · `ThorTranslation.comparison` · `ThorTranslation.first_match` · `ThorTranslation.preserves` · `ThorTranslation.validated` · `ThorTranslation.composed` · `ThorTranslation.nested`

**Whole-program replay** (`switch-compare/dispatch`)  Unary integer function, ordered comparison arms with literal thresholds and results, final default. Every possible integer argument is covered. `ThorProgram.dispatch` · `ThorProgram.dispatch_result` · `ThorProgram.function_call`

**Project replay** (`switch-compare/patterns`)  For every integer selector, the lowered ordered decision chain chooses the first matching arm or the default. Covers comparison alternatives and half-open ranges with literal bounds. The reader checks the single selector capture, unreachable validation switch, arm calls, formatter identities and promotion frame. Runtime formatting and promotion are assumed. `ThorFlow.Alternatives.lowered` · `ThorFlow.pattern_hit` · `ThorFlow.first_match`

**Odin replay** (`switch-compare/operands`)  For accepted interval, comparison switch, element, fixed index and slice pairs, related operand evaluations can use different private scalar variables. Preserve results, effects, stops, heap, saved spans and visible locals under related guards, continuations and cleanup. Operand simulation and reader fidelity are premises. `ThorTranslation.Operands` · `ThorTranslation.validated_sim` · `ThorTranslation.composed_sim` · `ThorTranslation.arms_action`

**Odin replay** (`switch-compare/first-match`)  Resolve each of six integer relations and use the saved selector on the left, with lazy ordered alternatives. The byte production uses relational arms and a final default. `ThorValues.predicate` · `ThorValues.matching` · `ThorTree.nesting` · `ThorStructured.checked`

**Open obligations**

- `switch-compare/extent` Check all mixed ranges, tag types, implicit comparisons and ordinary cases.
- `switch-compare/interaction` Compose matching order and break behavior with nested switch expressions.

### optional-panic

Postfix `or_panic` evaluates the optional operation once at its use. True or a nil error means success. Drop the status, retaining the other results in order. On failure panic with the original location and status information. A failure reached during required evaluation is a compilation error.

**Reject the derivation if**  the producer repeats, success panics or the failure reports a different site or payload.

[Example](../README.md#optional-results-with-or-panic) · [or_panic](../tests/test_or_panic.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`optional-panic/failure`)  An absent result with no fallback traps. The runtime status predicate is trusted. `ThorControl.source` · `ThorControl.lazy_defaults` · `ThorControl.replay`

**Project replay** (`optional-panic/status`)  Consume one status-bearing operation and bind the successful results or take the failure branch. `ThorLibrary.PanicResult.run` · `ThorLibrary.status_once`

**Model theorem** (`optional-panic/abort`)  Report the status at the resolved diagnostic site before trapping. The formatting of the message remains a runtime obligation. `ThorCompose.orPanic` · `ThorCompose.compose` · `ThorSemantics.no_unwind`

**Model theorem** (`optional-panic/abrupt-result`)  Given the resolved status convention and source site, preserve the failure event, trap versus required rejection and nonexecution of the consumer. `ThorTree.onFailure` · `ThorTree.results` · `ThorTree.nesting` · `ThorSteps.simulation`

**Open obligations**

- `optional-panic/extent` Check error encodings, panic location and tuple projection.
- `optional-panic/interaction` Compose a failing optional call with surrounding expressions and registered defers.

### optional-list

For `or_else` with multiple success results, require one contextual default per success position. Match each discarded position with `_`. On success evaluate no default. On failure evaluate kept defaults once, left to right. Preserve ownership of selected results. Discarding a result does not skip the operation itself.

**Reject the derivation if**  a result is discarded, reordered or evaluated on the wrong side of the status test.

[Example](../README.md#multiple-value-or-else-defaults) · [or_else_lists](../tests/test_or_else_lists.py) · [evaluation_order](../tests/test_evaluation_order.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_library](../tests/test_translation_library.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_structured](../tests/test_translation_structured.py)

**Finite check**  All eight discard masks for three success positions, including skipped arms.

**Odin replay** (`optional-list/lazy`)  Evaluate a single optional producer. Evaluate the kept fallback expressions in order only on a miss. `ThorControl.source` · `ThorControl.lazy_defaults` · `ThorControl.replay`

**Project replay** (`optional-list/results`)  One attempt. Keep the selected success slots or evaluate the corresponding defaults in order on failure. A discarded position contributes no evaluation. The shared environment decodes status and value identities. `ThorLibrary.Fallback.run` · `ThorLibrary.fallback` · `ThorFlow.body`

**Model theorem** (`optional-list/compose`)  A positional mask preserves discarded slots. Evaluate only kept defaults, on a miss and in order. A non-nil error is a failure even when its code is zero. `ThorCompose.fallback` · `ThorCompose.compose` · `ThorCompose.select_once`

**Model theorem** (`optional-list/kept-defaults`)  An ordered Boolean mask consumes each payload position. Only a failure evaluates fallback expressions, with the resolved kept arity checked. `ThorTree.payload` · `ThorTree.projection` · `ThorTree.results` · `ThorTree.nesting`

**Open obligations**

- `optional-list/extent` Check every fallback arity, conversion and blank destination.
- `optional-list/interaction` Preserve fallback lifetime and lazy side effects when nested in other expressions.

### optional-return

An `or_return` on an optional operation preserves Odin's early return. Evaluate the operation once. On success use the payload and continue. On failure return the tuple determined by the enclosing signature and named slots, skipping the consuming expression and executing reached defers.

**Reject the derivation if**  a status reaches the wrong return or jump target, skips cleanup or duplicates its producer.

[translation_passes](../tests/test_translation_passes.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`optional-return/propagation`)  Forwarding through an inherited Odin or_return site. The resolved signature supplies the failure tuple. No second call, success continuation or payload consumption on failure. `ThorControl.propagate` · `ThorControl.early` · `ThorControl.replay`

**Model theorem** (`optional-return/propagate`)  Propagate the resolved integer failure tuple from current named slots and status. Bypass the expression continuation and unwind reached defers. `ThorTree.onFailure` · `ThorTree.results` · `ThorTree.nesting` · `ThorSteps.simulation`

**Open obligations**

- `optional-return/extent` Match optional status conversion and actual target procedure.
- `optional-return/interaction` Preserve caller result slots and cleanup across propagated failure.

### expr-extrema

`min(..xs)` and `max(..xs)` evaluate their operands once in source order and reduce candidates using the supported ordering. A slice spread adds optional presence. No candidates gives zero and false. Fixed-array expansion alone gives a single value and rejects an empty array. Preserve native non-spread calls and the operation's element type.

**Reject the derivation if**  an empty input has the wrong status, ties select incorrectly or the result shape changes.

[Example](../README.md#spread-minimum-and-maximum) · [extrema](../tests/test_extrema.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`expr-extrema/reduction`)  The fixed-array result is a scalar. A slice returns the extremum and presence bit, including zero and false on a miss. `ThorExpr.source` · `ThorExpr.extrema` · `ThorExpr.replay` · `ThorExpr.empty_spread`

**Model theorem** (`expr-extrema/compose`)  Integer reductions over ordered operands, including an empty slice and a missing optional value. Floating-point comparisons require separate numeric semantics. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorExpr.extrema` · `ThorExpr.empty_spread`

**Odin replay** (`expr-extrema/ordered-inputs`)  Integer reductions preserve empty versus present results under nesting. Replay links a two-element fixed expansion with a typed first operand. The sequence library implementation is trusted. `ThorValues.operate` · `ThorValues.operators` · `ThorTree.nesting` · `ThorStructured.checked`

**Open obligations**

- `expr-extrema/extent` Prove mixed inputs, empty spreads and numeric boundary behavior.
- `expr-extrema/interaction` Preserve left-to-right captures when an operand mutates a spread source.

## Calls and compile-time evaluation

### call-default

Infer an omitted inline generic callback in the declaration environment using its earlier inputs. An explicit compatible callback replaces that default. Do not evaluate a default on an explicit-argument path. Preserve overload selection, argument names and the selected specialization across package boundaries.

**Reject the derivation if**  a supplied argument is replaced, a default runs when overridden, or a lifted expression captures another environment.

[Example](../README.md#generic-callback-defaults) · [defaults](../tests/test_defaults.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_calls](../tests/test_translation_calls.py)

**Odin replay** (`call-default/names`)  A noncapturing comparison callback is lifted. The omitted case supplies that helper and an explicit argument overrides it. `ThorResolve.source` · `ThorResolve.replay`

**Project replay** (`call-default/aliases`)  Exact unary overload selection after alias normalization, specialization and a supplied or default action. Candidate identities and dependent type witnesses are supplied. `ThorLink.applySite` · `ThorLink.aliases` · `ThorLink.specialize`

**Project replay** (`call-default/arguments`)  Paired call arguments, unique applicable candidate, slot order, default usage and variadic tail given candidate sets and instantiated types. Does not prove candidate completeness. `ThorDispatch.agrees` · `ThorDispatch.unique` · `ThorDispatch.identity` · `ThorDispatch.no_duplicate` · `ThorDispatch.ordered_tail`

**Project replay** (`call-default/ranking`)  Unique minimum conversion cost for equal-arity integer overloads, checked literal ranges and constrained substitutions. Other conversion families need their own ordering. `ThorDispatch.ranked` · `ThorDispatch.ranked_literal` · `ThorDispatch.minimum` · `ThorDispatch.ranked_resolution` · `ThorDispatch.determined`

**Project replay** (`call-default/comparator`)  An omitted comparator lifts a closed comparison with the inferred element type. An explicit comparator replaces it. `ThorLibrary.DefaultCall.run` · `ThorLibrary.default_once` · `ThorLibrary.comparator_default` · `ThorLibrary.explicit_replaces`

**Project replay** (`call-default/override`)  Link each lifted comparator to the declaring procedure and formal. An overridden parameter remains a dynamic callback even when another default has the same signature. `ThorLibrary.DefaultCall.run` · `ThorLibrary.default_once` · `ThorLibrary.explicit_replaces`

**Project replay** (`call-default/lifted`)  For a noncapturing slice comparator, the selected control positions recover the original signature, its lifted generic counterpart and the same return operands. The linked renderings and paired resolver separately check default insertion and explicit overrides. `ThorCertificate.callbackSites` · `ThorCertificate.comparator_sites` · `ThorCertificate.expansions`

**Odin replay** (`call-default/lifted-binding`)  Resolve an omitted generic unary identity default at the defining declaration. Check the fresh lifted helper, explicit or named override, forwarded targets and each use in the emitted file. The callback takes and returns the first argument type. `ThorCalls.matchArgs` · `ThorCalls.identity_at_dispatch` · `ThorCalls.every_edge` · `ThorCalls.no_reuse` · `ThorFrames.crossing` · `ThorCallInput.checked`

**Open obligations**

- `call-default/extent` Derive declaration environment, inserted arguments and specialization for all callback shapes.
- `call-default/interaction` Bind several lifted or explicit callbacks through named, positional and nested calls.

### call-type

Resolve an omitted dependent type parameter after its dependencies, in declaration order. Supply a type, never a runtime computation. Preserve an explicit valid type choice and check dependent uses against it. Report an unresolved or inconsistent dependency at compile time.

**Reject the derivation if**  an omitted type resolves before its dependencies or overrides an explicit type argument.

[Example](../README.md#dependent-type-parameter-defaults) · [readme_examples](../tests/test_readme_examples.py) · [pmap](../tests/test_pmap.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_calls](../tests/test_translation_calls.py) · [translation_frontend](../tests/test_translation_frontend.py) · [translation_dispatch](../tests/test_translation_dispatch.py) · [translation_graph](../tests/test_translation_graph.py) · [translation_bodies](../tests/test_translation_bodies.py) · [translation_composed](../tests/test_translation_composed.py)

**Odin replay** (`call-type/inference`)  A dependent result type is supplied explicitly for a unary callback after substituting the earlier generic input. `ThorResolve.source` · `ThorResolve.normalize` · `ThorResolve.unique` · `ThorResolve.replay`

**Project replay** (`call-type/aliases`)  Exact unary overload selection after alias normalization, specialization and a supplied or default action. Candidate identities and dependent type witnesses are supplied. `ThorLink.applySite` · `ThorLink.aliases` · `ThorLink.specialize`

**Odin replay** (`call-type/dependent-endomorphism`)  A checked unary callback supplies its single result type before dependent uses. Rebuild the type-only probes, wrapper argument order and explicit equal override for direct returns with a local operand. `ThorCalls.instanceOf` · `ThorCalls.inferred_result` · `ThorFrames.continuation` · `ThorCallInput.checked`

**Model theorem** (`call-type/overload-families`)  Given viable scored plans and conditional declaration identities, keep all and only maximum-score families in order with original substitutions. Does not establish scoring or inference correctness. `ThorFrontRank.rank` · `ThorFrontRank.maximum` · `ThorFrontRank.retained` · `ThorFrontRank.stable` · `ThorFrontRank.exactFamilies` · `ThorFrontRank.tied`

**Model theorem** (`call-type/scalar-weights`)  Numeric literal and exact scalar compatibility with production weights. Does not cover Odin conversion legality. `ThorFrontScore.score` · `ThorFrontScore.supported` · `ThorFrontScore.ordering` · `ThorFrontScore.typed`

**Model theorem** (`call-type/shape-inference`)  Extract first generic bindings through matching pointer, dynamic array and slice constructors, propagate results, require compatible arguments with named and positional arrangement. Argument grouping and constraints are checked separately. `ThorFrontInfer.bindings` · `ThorFrontInfer.installed` · `ThorFrontInfer.preserved` · `ThorFrontInfer.retained` · `ThorFrontInfer.first` · `ThorFrontInfer.extract` · `ThorFrontInfer.result` · `ThorFrontInfer.conflict` · `ThorFrontInfer.allViable` · `ThorFrontInfer.arity` · `ThorFrontInfer.conserved`

**Model theorem** (`call-type/dispatch`)  For fully selected signatures in the fragment, preserve every highest score tie with the derived argument order and substitution. Resolve group members at the declaration. Forward only agreed, resolved initializer types through later calls. Preserve open generic results for empty variadic plans without using them as local types. `ThorFrontDispatch.select` · `ThorFrontDispatch.concreteOutput` · `ThorFrontDispatch.checked` · `ThorFrontDispatch.ranking` · `ThorFrontDispatch.topScore` · `ThorFrontDispatch.bestOnly` · `ThorFrontDispatch.exactWinners` · `ThorFrontDispatch.viable` · `ThorFrontDispatch.disagree` · `ThorFrontDispatch.concreteLocal` · `ThorFrontDispatch.consensus` · `ThorFrontDispatch.forwarded` · `ThorFrontDispatch.initialized`

**Source replay** (`call-type/multi-file-replay`)  Source byte replay of the multi-file signature and nested call fragment. Each successful plan has an active visible target, a compatible substitution and no higher scoring viable competitor. File defaults and declaration overrides for lookup, resolved flat package directories, nested lexical blocks, branch and loop conditions, deferred calls and early returns and Boolean flags. No native totality claim. `ThorFrontRead.accepts` · `ThorFrontRead.separate` · `ThorFrontRead.origin` · `ThorFrontRead.linkedResult` · `ThorFrontRead.explicitVisibility` · `ThorFrontRead.inheritedVisibility` · `ThorFrontRead.exact` · `ThorFrontRead.unique` · `ThorFrontRead.changed` · `ThorFrontRead.linked` · `ThorFrontRead.certificate`

**Source replay** (`call-type/project-replay`)  From an entry directory and snapshot, compare the ordered path and activation report and all observed calls in the supported signature and block body fragment. Includes nested arguments, selected and wildcard imports, local precedence, ties and a prior consensus producer for each inferred argument. Assumes the snapshot is complete and faithfully represents production files. `ThorFrontGraph.accepts` · `ThorFrontGraph.dependencies` · `ThorFrontGraph.finite` · `ThorFrontGraph.origin` · `ThorFrontGraph.omitted` · `ThorFrontGraph.activeOnly` · `ThorFrontGraph.localFirst` · `ThorFrontGraph.promoted` · `ThorFrontGraph.allCalls` · `ThorFrontGraph.certificate` · `ThorFrontGraph.changed`

**Model theorem** (`call-type/argument-groups`)  Regroup supplied positional and named occurrences once, retain parameter order and cardinality, report omitted literal defaults at their declaration sites and distinguish element, named slice and spread arguments in variadic groups. No runtime evaluation theorem. `ThorFrontArguments.group` · `ThorFrontArguments.partitioned` · `ThorFrontArguments.grouped` · `ThorFrontArguments.packed` · `ThorFrontArguments.unusedDefault` · `ThorFrontArguments.supplied` · `ThorFrontArguments.variadic`

**Model theorem** (`call-type/instances`)  Scalar specialization graph. Each node comes from an admitted declaration and body derivation, with allowed int or i32 input. Dependent types query a concrete callback. Arbitrary finite paths preserve pure call restrictions including recursion. `ThorFrontInstances.Path` · `ThorFrontInstances.atInput` · `ThorFrontInstances.origin` · `ThorFrontInstances.instantiated` · `ThorFrontInstances.restricted` · `ThorFrontInstances.dependent` · `ThorFrontInstances.located` · `ThorFrontInstances.transitive` · `ThorFrontInstances.indirect`

**Source replay** (`call-type/native-instances`)  Bind the same graph to reconstructed Odin and frame agreement. Check executable scalar graph sites against native plans and callback argument links with int and i32 substitutions. Separately check saved local arguments in the block reader against native declaration offsets. Excludes arbitrary captures, non-scalar specializations, type-only queries and implementation totality. `ThorFrontSpecialize.paired` · `ThorFrontSpecialize.certificate` · `ThorFrontSpecialize.noWrongTarget` · `ThorFrontSpecialize.earlier` · `ThorFrontSpecialize.localCertificate` · `ThorFrontSpecialize.sameGraph` · `ThorFrontSpecialize.emitted`

**Model theorem** (`call-type/contextual-dispatch`)  Unique visible winner with highest applicable score, argument permutation, result substitution and body admission. Preserve enclosing bindings except at callee-bound names. Includes resolved type and value predicates, closed and caller-bound scalar arguments and the checked result-default binding. `ThorFrontApply.dispatch` · `ThorFrontApply.shadow` · `ThorFrontApply.inheritOther` · `ThorFrontApply.restricted` · `ThorFrontApply.declared` · `ThorFrontApply.supplied` · `ThorFrontApply.winner`

**Model theorem** (`call-type/typed-operands`)  Project typed local references, promoted field paths, record instantiations, enum members, casts, array, map and slice operations, operator trees and nested calls. Check intermediate types and source spans in native child order, including both conditional spellings. No execution order claim. `ThorFrontExpr.expr` · `ThorFrontExpr.fresh` · `ThorFrontExpr.fieldOrigin` · `ThorFrontExpr.declaredVariant` · `ThorFrontExpr.bothOperands` · `ThorFrontExpr.lexical` · `ThorFrontExpr.converted` · `ThorFrontExpr.alternatives`

**Model theorem** (`call-type/reachable-instances`)  Follow actual uses in checked bodies, once per procedure and substitution environment, starting with monomorphic procedures. Includes mutually recursive cycles. Mixed result lists preserve slot order and checked assignment arity counts discards. Each loop, header, block and switch arm checks local declaration identity and visibility. A successful traversal cannot stop at a partial graph. `ThorFrontBodies.walk` · `ThorFrontBodies.slotOrder` · `ThorFrontBodies.orderedReturn` · `ThorFrontBodies.callbackWrite` · `ThorFrontBodies.assignArity` · `ThorFrontBodies.typedBinding` · `ThorFrontBodies.iteratorBinding` · `ThorFrontBodies.restored` · `ThorFrontBodies.selectedFrame` · `ThorFrontBodies.conditionalFlow` · `ThorFrontBodies.evaluatedDefault` · `ThorFrontBodies.checked` · `ThorFrontBodies.mappedMember` · `ThorFrontBodies.checkedDefaults` · `ThorFrontBodies.checkedResults` · `ThorFrontBodies.invariant` · `ThorFrontBodies.exactKeys`

**Source replay** (`call-type/typed-project`)  Connect source package discovery and configuration to every reachable typed body. Compare all projected call plans, operator facts and the complete identifier link set to the native report. Compare indirect plans against derived parameter signatures and default expressions against substituted native values and spans. Excludes production totality and arbitrary defaults. `ThorFrontCompose.accepts` · `ThorFrontCompose.aligned` · `ThorFrontCompose.certificate` · `ThorFrontCompose.called` · `ThorFrontCompose.exactFacts` · `ThorFrontCompose.exactLinks` · `ThorFrontCompose.reportedDefaults` · `ThorFrontCompose.indirectPlan` · `ThorFrontCompose.selectedBody`

**Source replay** (`call-type/project-emission`)  Connect one active closed scalar file of a checked multi-file report to reconstructed Odin bytes and frame agreement, using an injective file renumbering. Includes paired named results, unary callback plans, lifted defaults and an exact R=int projection for the scalar reader. Limited to the shared int and i32 fragment. `ThorFrontJoin.joined` · `ThorFrontJoin.localOnly` · `ThorFrontJoin.faithful` · `ThorFrontJoin.fromRow` · `ThorFrontJoin.projectedQuery` · `ThorFrontJoin.fromQuery` · `ThorFrontJoin.sameFile`

**Model theorem** (`call-type/result-slots`)  Instantiate the ordered result list, preserving every label and position. Match explicit or forwarded returns by arity and compatible slot types. Does not establish control-flow coverage. `ThorFrontResults.instantiate` · `ThorFrontResults.slot` · `ThorFrontResults.ordered`

**Model theorem** (`call-type/callback-interfaces`)  Nested positional callback signatures, trailing variadics, pure functions, ordered results and forwarding. Writes preserve the static interface. A lifted default inherits type substitutions and starts with its own parameters and named results only. A supported trailing result query determines exactly one binding. No general closures or named indirect argument permutation. `ThorFrontCallable.invoke` · `ThorFrontCallable.child` · `ThorFrontCallable.replacement` · `ThorFrontCallable.preserves` · `ThorFrontCallable.operands` · `ThorFrontCallable.allPositions` · `ThorFrontCallable.spreadOnly` · `ThorFrontCallable.invocation` · `ThorFrontCallable.isolated` · `ThorFrontCallable.dependent`

**Model theorem** (`call-type/type-predicates`)  Exact type membership, negation, conjunction and disjunction on resolved type operands. Unresolved names cannot establish a negative condition. Includes integer and Boolean value guards on selected specializations. `ThorFrontWhere.eval` · `ThorFrontWhere.valueGuard` · `ThorFrontWhere.membership` · `ThorFrontWhere.exclusion` · `ThorFrontWhere.conjunction` · `ThorFrontWhere.disjunction`

**Source replay** (`call-type/scalar-constants`)  Evaluate checked signed 64-bit decimal arithmetic and Boolean expressions. Successful binary evaluation requires both children. A positive variable test requires its exact positive integer binding. No floating point, calls, bitwise operators or symbolic algebra. `ThorFrontConstant.eval` · `ThorFrontConstant.canonicalBinding` · `ThorFrontConstant.readBinding` · `ThorFrontConstant.children` · `ThorFrontConstant.positive`

**Source replay** (`call-type/callback-flow`)  Every normally completed or returned path of the projected statements is covered by successful analysis. Includes simultaneous writes, joins, lexical slots, nested loops, break, continue and return. A loop requires a checked post-fixed point. This is a may-set, with no feasibility or termination claim. `ThorFrontFlow.check` · `ThorFrontFlow.member` · `ThorFrontFlow.assigned` · `ThorFrontFlow.monotone` · `ThorFrontFlow.closed` · `ThorFrontFlow.continues` · `ThorFrontFlow.iterations` · `ThorFrontFlow.sound` · `ThorFrontFlow.covered`

**Source replay** (`call-type/callback-path`)  Given successful project replay and a selected finite call chain, propagate callback origins by formal slot across its direct and known indirect edges. Covers every completed abstract execution along that path. Excludes general closures, deferred callback invocation and agreement with arbitrary emitted Odin. `ThorFrontTargets.project` · `ThorFrontTargets.origin` · `ThorFrontTargets.substitutePath` · `ThorFrontTargets.chain` · `ThorFrontTargets.sound` · `ThorFrontTargets.projected`

**Source replay** (`call-type/structural-dispatch`)  An accepted typed nominal argument has the same declaration identity. For instantiated records the declaration and every argument label match and the component scores contribute recursively. For an otherwise identical record pattern a spelled scalar outranks its inferred binder. No global candidate completeness claim. `ThorFrontInfer.concrete` · `ThorFrontInfer.nominalMatch` · `ThorFrontInfer.sameRecord` · `ThorFrontInfer.sameArgument` · `ThorFrontInfer.specific`

**Source replay** (`call-type/structural-types`)  A successful lookup yields the unique route through the instantiated field table. Every promoted branch must finish. Record layout conversions require equal ordered field descriptors. Checked array component lists select valid positions and determine the scalar or fixed array result. `ThorFrontStructure.select` · `ThorFrontStructure.roundTrip` · `ThorFrontStructure.instantiated` · `ThorFrontStructure.routes` · `ThorFrontStructure.unique` · `ThorFrontStructure.compatible` · `ThorFrontStructure.components`

**Open obligations**

- `call-type/extent` Check dependency order, explicit overrides and invalid cycles for type defaults.
- `call-type/interaction` Compose omitted type parameters with overloaded higher-order calls.

### call-query

`result_type_of(call)` resolves and checks the call without evaluating its callee or arguments at runtime. One result yields its type. Multiple results yield an ordered record preserving declared output names and types under the documented result naming rules. Invalid arguments remain errors.

**Reject the derivation if**  a type query evaluates an argument, changes result arity or changes the identity or order of a named result.

[Example](../README.md#procedure-result-type-queries) · [evaluation_order](../tests/test_evaluation_order.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_calls](../tests/test_translation_calls.py)

**Odin replay** (`call-query/selection`)  A unary scalar result witness has no runtime effect. The actual argument is evaluated once, including when the generic name is shadowed at the call. `ThorResolve.source` · `ThorResolve.normalize` · `ThorResolve.unique` · `ThorResolve.replay`

**Project replay** (`call-query/results`)  Callback result fields in declaration order, expanded record inputs and unevaluated type uses. Replay covers the scalar and first-record forms of a dependent default. `ThorDispatch.queryResult` · `ThorDispatch.query_exact` · `ThorDispatch.single_result` · `ThorDispatch.no_result` · `ThorDispatch.packed` · `ThorDispatch.preserve_fields` · `ThorFlow.unevaluated_witness`

**Project replay** (`call-query/callback`)  Infer generics of a supplied callback from the query inputs. Distinguish type-only specialization from passing the actual callback and reject binders inferred solely from results. `ThorDispatch.call` · `ThorDispatch.callback_bound` · `ThorDispatch.instantiated_callback` · `ThorDispatch.query_exact` · `ThorFlow.unevaluated_witness`

**Odin replay** (`call-query/declared-slots`)  Derive the scalar or ordered named or positional pair for a static query on a scalar unary procedure. Check every result index in the Odin image. The query has no runtime frame. `ThorCallInput.request` · `ThorCallInput.query_static` · `ThorCallInput.checked`

**Open obligations**

- `call-query/extent` Resolve every queried call without executing any operand.
- `call-query/interaction` Compose multi-result names, generic inference and dependent defaults through imports.

### call-site

A `:>` metadata parameter gets the original caller expression or location. A helper invocation does not change the source identity. Reject explicit overrides, invalid references and incompatible callback conversions. Keep the metadata parameters visible to the native signature.

**Reject the derivation if**  an automatic argument can be overridden or captures generated code instead of the original call.

[Example](../README.md#automatic-caller-metadata) · [parameter_contracts](../tests/test_parameter_contracts.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_calls](../tests/test_translation_calls.py)

**Project replay** (`call-site/metadata`)  Capture earlier actuals, the original call and the call site for supplied, named and omitted arguments in the flat spelling grammar. Reject overrides of automatic parameters, and keep ordinary defaults overridable. The input-position mapping and source locations are supplied by the checked reader. `ThorFlow.CallerSite.run` · `ThorFlow.supplied_once` · `ThorDispatch.automatic_omitted`

**Odin replay** (`call-site/source-arguments`)  Recover the normalized expression, whole call or caller location from original offsets, supplied file path and enclosing procedure. Check the concrete automatic slot and inserted text even for nested calls. The file grammar does not consume the metadata in the body. `ThorCallInput.metadata` · `ThorFrames.continuation` · `ThorCallInput.checked`

**Open obligations**

- `call-site/extent` Recover exact caller text and location across overlays and multiline calls.
- `call-site/interaction` Preserve omitted metadata through inline, specialized and generated wrappers.

### fn-input

A `fn` requires valid inputs throughout their use. It must preserve borrowed storage, avoid external mutable state and admit only eligible transitive effects. Local scratch allocation and local mutation are allowed. Enforce the [checked function contract](fn-memory-safety.md) for each reachable specialization. A required check left incomplete rejects the checked build.

**Reject the derivation if**  borrowed storage is mutated, retained or released contrary to the input permission.

[Example](../README.md#pure-functions) · [fn_safety_guarantee](../tests/test_fn_safety_guarantee.py) · [pure_calls](../tests/test_pure_calls.py) · [readme_examples](../tests/test_readme_examples.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [translation_owners](../tests/test_translation_owners.py) · [translation_static](../tests/test_translation_static.py)

**Source replay** (`fn-input/borrow`)  Scalar, slice and supported collection effects under the function caller contract. `ThorEffects.readEntry` · `ThorEffects.replay` · `VetFn.safe_for_all_callers`

**Odin replay** (`fn-input/borrowed-boundary`)  Carry a borrowed region across a selected call edge without write or cleanup rights. Replay a flat integer slice including a view of a view. The caller supplies live storage. `ThorLive.borrow` · `ThorLive.borrowed` · `ThorLifetime.enter` · `ThorLifetime.roundtrip` · `ThorOwnerInput.checked`

**Odin replay** (`fn-input/same-invocation`)  Derive the pure clone safety obligation from the reached slot and actual live heap in the admitted ownership grammar. Check every forwarding depth under the same caller extent and projection. `ThorCheckedFn.SafeEdge` · `ThorCheckedFn.caller` · `ThorCheckedFn.reached` · `ThorCheckedFn.same_input` · `ThorCheckedFn.singleton` · `ThorLifetime.roundtrip`

**Open obligations**

- `fn-input/extent` Check all admitted input shapes under the valid-caller contract.
- `fn-input/interaction` Preserve alias and view restrictions through generics and runtime callbacks.

### fn-result

Every allocated result component must originate in an explicit fresh allocation, clone or proven owned return. Reject borrowing an input, a nonempty static literal or a local view as an owned result. Forward a whole proven owner without requiring an extra clone. Preserve independently releasable result occurrences and valid backing after defers, promotion and scratch destruction.

**Reject the derivation if**  a returned reference aliases an input or dead scratch allocation, or a proven transfer gains a second owner.

[Example](../README.md#pure-functions) · [extension_contracts](../tests/test_extension_contracts.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [scoped_owners](../tests/test_scoped_owners.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_owners](../tests/test_translation_owners.py)

**Odin replay** (`fn-result/promotion`)  Selected whole slice, promotion and cleanup in a one-input integer slice leaf with normalized boilerplate. `ThorEffects.lowered` · `ThorEffects.promoted_leaf`

**Model theorem** (`fn-result/clone`)  Promoting a tree preserves payloads and assigns distinct result generations. Cloning a valid live view copies exactly the observed subrange into a fresh root. The lowering proof assumes the resolved source operations. `ThorStorage.promote` · `ThorStorage.rebuild` · `ThorStorage.distinct` · `ThorStorage.clone_view` · `ThorStorage.replay`

**Project replay** (`fn-result/linked`)  Properties of resolved source outcomes carry to the target, including modeled clone, final-slot cleanup and a single scalar interpolation. The source safety proof is a premise. `ThorLink.Preserves` · `ThorLink.safety` · `ThorLink.project`

**Project replay** (`fn-result/calls`)  Resolve the exact pure integer slice clone body, parameter, result and scratch identity before using its all-valid-callers precondition. Runtime cloning and allocator contracts are assumed. `ThorSafety.effectOf` · `ThorSafety.calls_safe`

**Model theorem** (`fn-result/scratch`)  For a checked scratch exit, fresh logical generations preserve the result tree and exclude all scratch identities. Native allocation and graph extraction remain assumptions. `ThorContracts.Scratch.checkExit` · `ThorHelpers.isolated`

**Odin replay** (`fn-result/scratch-promotion`)  Final owned occurrences become consecutive independent result tickets. Check caller storage, forwarding and restored frames. File replay covers clone and forwarding bodies for []int. Arbitrary nested results, repeated occurrences and incompatible allocators are modeled separately. `ThorHandoff.send` · `ThorHandoff.all_live` · `ThorHandoff.at_most_once` · `ThorHandoff.transferred` · `ThorHandoff.invalidated` · `ThorHandoff.row_count` · `ThorHandoff.reserved` · `ThorHandoff.published` · `ThorHandoff.unchanged` · `ThorHandoff.present` · `ThorLifetime.one` · `ThorLifetime.chain` · `ThorLifetime.roundtrip` · `ThorLifetime.resume` · `ThorOwnerInput.checked`

**Open obligations**

- `fn-result/extent` Relate every promoted result component to an explicit allocation or forwarding source.
- `fn-result/interaction` Follow a returned owner through caller use, early exit and final release.

### fn-named

Discharge named allocation obligations on every normal exit by explicit cleanup, scoped cleanup or ownership transfer, even for unused bindings and unchecked builds. An unseen nested allocation in scratch does not acquire a separate named obligation solely because the outer table was named. Keep compiler-managed cleanup for anonymous temporaries.

**Reject the derivation if**  a reachable normal exit loses a named live allocation without a release or transfer.

[Example](../README.md#pure-functions) · [fn_named_owners](../tests/test_fn_named_owners.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_owners](../tests/test_translation_owners.py)

**Model theorem** (`fn-named/local`)  A resolved frame enumerates all live scratch generations, named obligations and outgoing whole roots in tree order. Reclaim only unnamed, unreturned roots. For recursive calls the body proof is a premise at every normal exit. `ThorContracts.Scratch.checkExit` · `ThorContracts.scratch` · `ThorContracts.recursive`

**Odin replay** (`fn-named/final-owner`)  Require every live named scratch owner in the supplied ledger to occur in the final returned tree. The file grammar derives a single owned result, directly or via one named binding. General ledger extraction remains open. `ThorHandoff.discharge` · `ThorHandoff.obligation` · `ThorHandoff.transferred` · `ThorHandoff.invalidated` · `ThorLifetime.resume` · `ThorOwnerInput.checked`

**Open obligations**

- `fn-named/extent` Prove cleanup of each named allocation on every normal edge.
- `fn-named/interaction` Track branch joins, runtime indices and overwritten aggregate slots through defer.

### fn-tail

For a result-bearing `fn`, a final value expression, including a value-producing switch, supplies the return under the declared result context. Preserve explicit early returns. Ordinary statements alone do not introduce a result. Reject a reachable fallthrough without the required results.

**Reject the derivation if**  an implicit tail changes evaluation, cleanup or result delivery, or a non-value statement gains a return.

[Example](../README.md#implicit-function-returns) · [implicit_returns](../tests/test_implicit_returns.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_structured](../tests/test_translation_structured.py)

**Odin replay** (`fn-tail/expression`)  One tail expression returns its value, including a comparison switch. `ThorControl.source` · `ThorControl.replay`

**Whole-program replay** (`fn-tail/emitted`)  The implicit switch result returns through the helper and the original procedure. Private scratch setup and cleanup are trusted. `ThorProgram.emitted` · `ThorProgram.function_call`

**Project replay** (`fn-tail/body`)  Implicit scalar returns and comparison classifiers inside a project with shared enclosing bindings. `ThorFlow.Body.render` · `ThorFlow.body`

**Model theorem** (`fn-tail/cleanup`)  Ordered results, early exits and a named slot with native or promoted delivery across nested defers. The allocated payload remains a separate storage obligation. `ThorCompose.Plan.run` · `ThorCompose.compose` · `ThorSemantics.native_snapshot` · `ThorSemantics.named_cleanup`

**Project replay** (`fn-tail/operands`)  A direct implicit integer result becomes an explicit return of the same operands. Under a shared evaluator it delivers one evaluation, including effects or a stop. Composed operations have separate body obligations. `ThorCertificate.agrees` · `ThorCertificate.tail_operands` · `ThorCertificate.tail_once`

**Odin replay** (`fn-tail/tail-delivery`)  A resolved final value, including a switch, lowers to explicit delivery. Reject missing or wrong-arity results on reachable fallthrough. The file reader checks integer tails with the exact validator text and the comparison switch scratch prelude. The pure runtime is trusted. `ThorSteps.returnCode` · `ThorSteps.save_order` · `ThorSteps.structure_preserved` · `ThorSteps.simulation` · `ThorStructured.checked`

**Open obligations**

- `fn-tail/extent` Classify all valid terminal expressions and reject non-value statements.
- `fn-tail/interaction` Compose implicit switches with returns, named results and promotion.

### fn-callback

A pure callback type carries its purity and ownership contract through aliases, generic substitution and forwarding. Require a compatible checked target. Guard a potentially nil call before dispatch. Proof of a finite target set must cover each alternative at the correct parameter position.

**Reject the derivation if**  a callback loses purity, null handling, dispatch identity or the declared argument and result contracts.

[Example](../README.md#pure-callback-types) · [pure_callbacks](../tests/test_pure_callbacks.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_resolution](../tests/test_translation_resolution.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_calls](../tests/test_translation_calls.py)

**Source replay** (`fn-callback/signature`)  Monomorphic direct target sites in the restricted file grammar. Explicit target bounds are assumptions. `ThorTypes.infer` · `ThorTypes.coverage` · `ThorEffects.replay`

**Odin replay** (`fn-callback/binding`)  The guarded unary call traps on nil. A present callback receives the evaluated scalar once. The native guard and inferred purity are trusted. `ThorResolve.source` · `ThorResolve.unique` · `ThorResolve.replay` · `ThorResolve.dispatch_arg` · `ThorResolve.nil_guard`

**Project replay** (`fn-callback/dispatch`)  Resolved unary integer callbacks with a nil guard, one actual argument and arbitrary smaller call tables. `ThorFlow.dispatch` · `ThorFlow.dispatch_once` · `ThorLink.calls`

**Project replay** (`fn-callback/specialization`)  Specialize the actual and formal callback independently. Positional matching retains convention and result identity. `ThorDispatch.call` · `ThorDispatch.selected_instances` · `ThorDispatch.instantiated_callback` · `ThorDispatch.resolved_call` · `ThorDispatch.positional_signature`

**Odin replay** (`fn-callback/identity-dispatch`)  Distinguish nil and incompatible, impure or alternate same-signature callbacks. The graph checks every admitted binding, the emitted pure callback guard and a trap on nil entry after argument evaluation. The pure runtime guard is trusted. `ThorCalls.bound` · `ThorCalls.identity_at_dispatch` · `ThorCalls.every_edge` · `ThorCalls.linked` · `ThorFrames.crossing` · `ThorFrames.null_guard` · `ThorFrames.recursion` · `ThorCallInput.checked`

**Open obligations**

- `fn-callback/extent` Check purity, nil traps and result contracts at every indirect target.
- `fn-callback/interaction` Compose aliases and callback tables with concrete generic specializations.

### fn-specialize

Substitute the concrete type and callback bindings before checking the body. Reusing a proof requires matching declarations, bindings and assumptions. Check loop back edges and recursive calls under an invariant that covers the unchanged inputs and all returning paths. A finite sample cannot justify arbitrary depth.

**Reject the derivation if**  a substitution is shared across incompatible instances or changes a bound, permission or reflected name.

[Example](../README.md#pure-functions) · [fn_source_proof](../tests/test_fn_source_proof.py) · [fn_composition](../tests/test_fn_composition.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_calls](../tests/test_translation_calls.py)

**Source replay** (`fn-specialize/layout`)  Concrete scalar and slice signature checks, state-preserving traversals and countdown tail recursion. `ThorTypes.layout` · `ThorRepeat.all_depths` · `ThorRepeat.countdown`

**Model theorem** (`fn-specialize/resolve`)  Exact instantiated scalar signatures and the purity requirement. This does not cover overload ranking by conversions. `ThorResolve.resolve` · `ThorResolve.normalize` · `ThorResolve.unique`

**Project replay** (`fn-specialize/calls`)  Equality at every call depth and specialization in a shared resolver. Native lexical resolution and unique private names are assumptions. `ThorLink.execute` · `ThorLink.calls`

**Model theorem** (`fn-specialize/recursive`)  Every selected route in every certified target of a resolved acyclic graph respects its concrete result convention and checked caller precondition. Includes type substitutions and callback target sets. `VetFn.admitGraph` · `VetFn.graph_floor` · `ThorContracts.specialization`

**Odin replay** (`fn-specialize/recursive-frames`)  Compare every prefix and infinite execution of the closed scalar graph with a compiled continuation table. Instances include the owner and chosen declaration, concrete input, callback, dependent type and ordered results. Check generic proc and monomorphic scalar fn bytes. Polymorphic fn is covered at the graph level only. `ThorCalls.elaborate` · `ThorCalls.complete` · `ThorCalls.exact_sites` · `ThorCalls.no_reuse` · `ThorCalls.every_edge` · `ThorCalls.linked` · `ThorFrames.selection` · `ThorFrames.crossing` · `ThorFrames.restore` · `ThorFrames.recursion` · `ThorFrames.shift` · `ThorFrames.repeats` · `ThorFrames.diverges` · `ThorCallInput.checked` · `ThorCallInput.package_checked`

**Open obligations**

- `fn-specialize/extent` Relate emitted specializations to distinct type, ownership and callback identities.
- `fn-specialize/interaction` Prove recursive summaries are reusable only under matching assumptions.

### phase-run

`#run` requires eligible host execution with known inputs and exactly one supported result for a value request. Reject disallowed effects, failure or an unsupported required materialization. Preserve value, type and ownership when rebuilding a result. Repeated runtime materializations must not share mutable backing by accident.

**Reject the derivation if**  a required computation is skipped or its effects, failure, serialized value or reconstructed storage changes.

[Example](../README.md#compile-time-execution) · [extension_contracts](../tests/test_extension_contracts.py) · [readme_examples](../tests/test_readme_examples.py) · [semantics](../tests/test_semantics.py) · [comptime_modes](../tests/test_comptime_modes.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_compute](../tests/test_translation_compute.py) · [translation_phase](../tests/test_translation_phase.py)

**Model theorem** (`phase-run/failure`)  Failed host execution of a selected scalar computation rejects the build. `ThorSemantics.stage` · `ThorSemantics.no_retry`

**Odin replay** (`phase-run/choice`)  Successful unary integer addition or multiplication with bounded literal inputs, and nested reconstruction of independent singleton rows. `ThorPhase.source` · `ThorPhase.choice` · `ThorPhase.replay`

**Project replay** (`phase-run/reconstruct`)  Literal integer rows with consecutive writes. A fresh owned result with the prescribed contents is reconstructed each time. `ThorEval.Reconstruction.run` · `ThorEval.fresh`

**Project replay** (`phase-run/arithmetic`)  Closed nonnegative integer formulas and a literal equality switch under four policies. Every intermediate must fit the signed 32-bit range. `ThorEval.Expr.valid` · `ThorEval.evaluate` · `ThorEval.portable`

**Project replay** (`phase-run/native`)  Explicit #run of a generic forwarding function at int with an identified pure scalar callback. Both full source declarations, the instance guard, input and result widths and the emitted literal are checked. The promotion and type validators are runtime assumptions. `ThorEval.nativeCalc` · `ThorEval.specialize` · `ThorEval.evaluate` · `ThorEval.portable` · `ThorEval.warm`

**Model theorem** (`phase-run/computation`)  Closed unary procedures on 32/64-bit targets with signed or unsigned 8–128-bit operations, conversions, counting loops, decreasing recursion, ordered enum choices, fixed arrays and records. Exact f32/f64 halving checks the sign and dyadic value. Complete normalized fixture ledgers with a source plan, separate from project replay. `ThorCompute.accepts` · `ThorCompute.decoded` · `ThorCompute.intermediates` · `ThorCompute.fold` · `ThorCompute.tag` · `ThorCompute.scaled` · `ThorCompute.replay` · `ThorCompute.recompute` · `ThorCompute.accepted`

**Model theorem** (`phase-run/snapshot`)  A helper fills a fresh integer row in order, snapshots it, and releases its own generation. Two caller reconstructions have separate generations and releasing the first preserves the second. `ThorPayload.snapshot` · `ThorPayload.stores` · `ThorPayload.filled` · `ThorPayload.serialized` · `ThorPayload.materialized` · `ThorPayload.independent`

**Odin replay** (`phase-run/closed-formulas`)  Read a closed literal call and derive each integer field from its bound argument using two interpretations. Check intermediate ranges and the exact folded call, type witness and helper bytes. `ThorFresh.Body.eval` · `ThorFresh.execute` · `ThorFresh.portable` · `ThorFresh.fields` · `ThorFresh.replay` · `ThorRunOutput.success` · `ThorRunInput.unit_checked` · `ThorRunInput.checked`

**Model theorem** (`phase-run/selected-failure`)  A selected explicit zero trap fails without retry. Reject successful output for failure, refusal or an unsupported result. Test the actual error span. `ThorFresh.interpret` · `ThorFresh.no_retry` · `ThorRunInput.diagnostic` · `ThorRunInput.checked`

**Odin replay** (`phase-run/owned-materialization`)  Check integer slice and nested singleton row reconstruction, indexed stores, disjoint root ranges on repeated materialization, and release independence in the heap model. `ThorFresh.restore` · `ThorFresh.separate` · `ThorFresh.row_release` · `ThorRunOutput.indexed` · `ThorRunOutput.written` · `ThorRunInput.checked`

**Open obligations**

- `phase-run/extent` Connect actual host helpers and serialized values to resolved expressions.
- `phase-run/interaction` Preserve identity and lifetime of nested owned results on every reconstruction.

### phase-policy

Required work survives all four modes. `required` omits optional folding. `normal` also folds eligible known-input functions except when suppressed by debug settings. `aggressive` extends eligibility to ordinary procedures. Only `override` may ignore `#runtime` barriers. All modes retain applicable type, effect and ownership checks. Follow the [eligibility rules](comptime-modes.md).

**Reject the derivation if**  the chosen evaluation phase conflicts with the active policy or an inactive computation runs.

[Example](../README.md#runtime-barriers-and-evaluation-modes) · [comptime_modes](../tests/test_comptime_modes.py) · [readme_examples](../tests/test_readme_examples.py) · [semantics](../tests/test_semantics.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_program](../tests/test_translation_program.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_compute](../tests/test_translation_compute.py) · [comptime_modes_tls](../tests/test_comptime_modes_tls.py) · [translation_phase](../tests/test_translation_phase.py) · [comptime_switch_order](../tests/test_comptime_switch_order.py)

**Finite check**  All 192 model combinations of mode, demand, function kind, eligibility, barrier and debug flag. Selected cases also exercise the compiler.

**Model theorem** (`phase-policy/required`)  Call scheduling with eligibility given. A mandatory call cannot be left for runtime. Execution requires eligibility and a permitted barrier policy. `ThorSemantics.selectPhase` · `ThorSemantics.mandatory` · `ThorSemantics.phase_guard`

**Odin replay** (`phase-policy/choice`)  Scalar execution versus residual calls under each evaluation mode with explicit runs and runtime barriers. `ThorPhase.source` · `ThorPhase.choice` · `ThorPhase.replay`

**Whole-program replay** (`phase-policy/target`)  For the classifier only, a literal input selects folding in eligible modes. A local binding stays at runtime. `ThorProgram.targetCall` · `ThorProgram.call_agrees`

**Project replay** (`phase-policy/expression`)  Closed nonnegative integer formulas and a literal equality switch under four policies. Every intermediate must fit the signed 32-bit range. `ThorEval.Expr.valid` · `ThorEval.evaluate` · `ThorEval.portable`

**Project replay** (`phase-policy/demand`)  Under #run and required constant expressions, nested fn calls have mandatory demand. The annotation preserves the input tokens, dependencies and value. The linked checker rejects a missing or extra demand. This covers closed, eligible, nonnegative integer formulas. `ThorEval.Expr.demanded` · `ThorEval.demand_identity`

**Project replay** (`phase-policy/modes`)  Nested closed calls propagate explicit demand, distinguish ordinary residual arguments from computable values, preserve independent folds and honor argument and callee runtime barriers in four modes. `ThorEval.phase` · `ThorEval.supplied` · `ThorEval.blocked_optional` · `ThorEval.evaluateIn` · `ThorEval.portableIn` · `ThorEval.demandIn`

**Odin replay** (`phase-policy/source-demand`)  Replay explicit calls, local constants, pure functions and runtime barriers from the source in four modes. Compare the decision table against an independent 192-case oracle. `ThorFresh.request` · `ThorFresh.required` · `ThorFresh.replay` · `ThorRunInput.checked`

**Open obligations**

- `phase-policy/extent` Prove eligibility, mandatory work and run-time barriers at every lowering site.
- `phase-policy/interaction` Preserve errors and skipped evaluations across nested calls in all compile-time modes.

### phase-switch

Resolve a `#switch` selector and chosen arm at compile time under the active configuration. Apply native `when` selection, including no semantic checking of inactive arms. Preserve visibility, result contexts and constant eligibility. Reject invalid active branches.

**Reject the derivation if**  an inactive compile-time alternative affects the emitted program or a selected case is omitted.

[Example](../README.md#compile-time-switches) · [switch_results](../tests/test_switch_results.py) · [rust_compiler](../tests/test_rust_compiler.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_phase](../tests/test_translation_phase.py) · [comptime_switch_order](../tests/test_comptime_switch_order.py)

**Odin replay** (`phase-switch/chosen`)  One integer literal case and one default under a literal selector. `ThorPhase.eval` · `ThorPhase.choice` · `ThorPhase.replay`

**Project replay** (`phase-switch/expression`)  Closed nonnegative integer formulas and a literal equality switch under four policies. Every intermediate must fit the signed 32-bit range. `ThorEval.Expr.valid` · `ThorEval.evaluate` · `ThorEval.portable`

**Odin replay** (`phase-switch/selected-leaf`)  One tested arm and one default per nested selector, in either order. Derive exactly one active site for integer and debug selectors. Compare every emitted guard, inactive placeholder and selected value. `ThorFresh.locate` · `ThorFresh.active` · `ThorFresh.inactive` · `ThorRunOutput.selected_once` · `ThorRunInput.checked`

**Odin replay** (`phase-switch/ordered-patterns`)  A comma-separated list of distinct integer patterns tests only the prefix ending at the first hit. Check the complete generated guard chain and its type witness. Exercise nonliteral matches separately in compiler tests. `ThorFresh.tests` · `ThorFresh.stop` · `ThorFresh.alternatives` · `ThorFresh.active` · `ThorRunInput.checked`

**Open obligations**

- `phase-switch/extent` Derive branch selection and type checking from actual configuration.
- `phase-switch/interaction` Exclude inactive arms and dependencies under nested compile-time selection.

### phase-cache

A reusable result must match the computation's observable inputs, including transitive code, bindings, target, flags and file semantics. A hit must agree with fresh evaluation on result and ownership. Never reuse an incompatible success to turn a required failure into success.

**Reject the derivation if**  reuse changes the result, diagnostics or observable effects after an input or dependency change.

[Example](../README.md#compile-time-execution) · [extension_contracts](../tests/test_extension_contracts.py) · [readme_examples](../tests/test_readme_examples.py) · [semantics](../tests/test_semantics.py) · [comptime_modes](../tests/test_comptime_modes.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_compute](../tests/test_translation_compute.py) · [rust_scalar_execution](../tests/test_rust_scalar_execution.py) · [translation_phase](../tests/test_translation_phase.py)

**Model theorem** (`phase-cache/substitution`)  Scalar substitution conditional on independently established agreement when selected. Cache keys and payload reconstruction remain outside the proof. `ThorSemantics.stage` · `ThorSemantics.cache_hit`

**Model theorem** (`phase-cache/validity`)  Lookup after insertion and key changes agrees with a deterministic cold result for a valid cache keyed by all inputs. Key construction, hashing and storage integrity are assumptions. `ThorPhase.fetch` · `ThorPhase.update` · `ThorPhase.invalidate` · `ThorPhase.hit` · `ThorPhase.warm`

**Project replay** (`phase-cache/recompute`)  Reuse requires matching mode, width, input tree and recomputed answer. The host cache implementation is tested separately. `ThorEval.reuse` · `ThorEval.warm`

**Model theorem** (`phase-cache/manifest`)  Replay requires a complete dependency and target manifest, schema, specialization, argument bytes with absence, and an independent recomputation of every typed result. Manifest discovery and the physical cache remain assumptions. `ThorPayload.reusable` · `ThorPayload.checked` · `ThorPayload.invalidate` · `ThorPayload.identical`

**Odin replay** (`phase-cache/canonical-packet`)  Every admitted folded value has a canonical packet. Even an identical key cannot certify different contents. Compare actual evaluation records, including arrays and owned rows, with canonical values. `ThorRunInput.packet` · `ThorReuse.valid` · `ThorReuse.invalid` · `ThorReuse.publishable` · `ThorRunInput.serialized` · `ThorRunInput.checked`

**Model theorem** (`phase-cache/interleavings`)  For every finite history of writes, interruptions, replacements and reads, checked reuse or independent derivation yields the fresh result. Applies to the checker model, independent of filesystem behavior. `ThorReuse.trace` · `ThorReuse.cold` · `ThorReuse.warm` · `ThorReuse.interleaved` · `ThorReuse.restored` · `ThorRunInput.unit_checked`

**Odin replay** (`phase-cache/transitive-inputs`)  Check all selected units, import rewrites and terminal resource observations for a closed chain of local packages. Include absence, target, mode, profile, tool identities and schema in structural input equality. `ThorRunPackage.check` · `ThorReuse.transitive` · `ThorReuse.observed` · `ThorRunPackage.wrappers` · `ThorRunPackage.invoked` · `ThorRunPackage.package_checked`

**Open obligations**

- `phase-cache/extent` Derive the full cache key and payload from transitive inputs and tool versions.
- `phase-cache/interaction` Prove warm and cold agreement under interrupted and concurrent publication.

## Ownership and permissions

### scope-owner

`x ~:= e` and `x ~:> e` schedule one shallow cleanup on reaching the binding. The marker can also touch the name. Capture the applicable allocator at initialization and clean the final binding with the [type-specific rules](scoped-owners.md). Reject known escaping views, conflicting release obligations and invalid initializers.

**Reject the derivation if**  a scoped binding cleans the wrong value, cleans it twice or loses cleanup on a reachable exit.

[Example](../README.md#scoped-owners) · [scoped_owners](../tests/test_scoped_owners.py) · [readme_examples](../tests/test_readme_examples.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [translation_passes](../tests/test_translation_passes.py) · [translation_composition](../tests/test_translation_composition.py) · [translation_library](../tests/test_translation_library.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_owners](../tests/test_translation_owners.py)

**Odin replay** (`scope-owner/order`)  Scope registrations with recognized allocator captures and normalized cleanup calls. `ThorSource.translate` · `ThorSource.automatic_order` · `OdinReplay.preservation`

**Odin replay** (`scope-owner/final`)  A single scoped owner uses its final live slot. Cleanup on a normal exit retires just that generation. Allocator identity binding is checked in the Odin grammar. `ThorStorage.deferred` · `ThorStorage.lexical` · `ThorStorage.last_owner` · `ThorStorage.cleanup_frame` · `ThorStorage.replay`

**Project replay** (`scope-owner/linking`)  Properties of resolved source outcomes carry to the target, including modeled clone, final-slot cleanup and a single scalar interpolation. The source safety proof is a premise. `ThorLink.Preserves` · `ThorLink.safety` · `ThorLink.project`

**Project replay** (`scope-owner/acquire`)  Reached shallow cleanup after a zero-argument producer or a supported range comprehension. The producer and allocator operations have shared semantics. `ThorLibrary.Acquire.run` · `ThorLibrary.acquire` · `ThorFlow.body`

**Model theorem** (`scope-owner/slot`)  At a normal cleanup point the final header supplies its own allocator or the allocator captured at construction. Assumes a correctly tracked slot. `ThorHelpers.finish` · `ThorHelpers.last_slot`

**Odin replay** (`scope-owner/captured-slot`)  Check saved allocator, address of final binding and deferred release for mutable and immutable scoped slices. Replay a file or a singleton package. The operational model also checks replacement before the pending release. `ThorLifetime.cleanup` · `ThorUnwind.pushed` · `ThorUnwind.stacked` · `ThorUnwind.deferred` · `ThorLifetime.exits` · `ThorLifetime.no_remainder` · `ThorOwnerInput.checked` · `ThorOwnerInput.package_checked`

**Open obligations**

- `scope-owner/extent` Cover each cleanup operation and replacement of the final binding.
- `scope-owner/interaction` Compose scoped owners, defers and early exits with allocator-specific release.

### contract-check

An explicit `@(contract={…})` obliges the annotated body, all direct and indirect callers and every admitted callback target. Check even an unused body. Bind paths and arguments to declarations before applying clauses. Check each normal exit after defers. An unresolved required obligation fails regular builds independently of vet.

**Reject the derivation if**  a declared claim is trusted without checking its body or any caller obligation.

[Example](../README.md#ownership-contracts) · [project_ownership_transfers](../tests/test_project_ownership_transfers.py) · [project_contract_composition](../tests/test_project_contract_composition.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py)

**Model theorem** (`contract-check/erasure`)  For a checked single-input effect path, erasing the annotation preserves the read and write addresses and the final logical heap. Requires full path and alias extraction and checked sibling effects. `ThorContracts.check` · `ThorContracts.erase`

**Odin replay** (`contract-check/clauses`)  Whole normalized source and emitted Odin ledgers for closed unary slice helpers. Check read, write, exclusive, take or consume, every call, access order, store payload and final release. Single integer buffer, successful allocation, no worker, names resolved. Separate fixture replay outside the project command. `ThorClause.accepted` · `ThorClause.simulation` · `ThorClause.replay`

**Odin replay** (`contract-check/body-and-call`)  Derive all normal exits before matching the attribute. Check selected caller effects and exact erasure for one top-level slice procedure and a closed main. Model every target in a supplied nonempty resolved callback set. Separate unmet cleanup from required errors. `ThorStatic.Sound` · `ThorDuties.branch` · `ThorDuties.every` · `ThorDuties.exact_path` · `ThorDuties.mismatch` · `ThorDuties.declaration` · `ThorDuties.target` · `ThorStatic.at_entry` · `ThorStatic.at_call` · `ThorStatic.decision` · `ThorStatic.diagnostic` · `ThorStatic.erase` · `ThorStatic.same_header` · `ThorStatic.preserved` · `ThorStaticInput.refused` · `ThorStaticInput.checked` · `ThorStaticInput.package_checked`

**Open obligations**

- `contract-check/extent` Derive every contract summary from both procedure body and actual arguments.
- `contract-check/interaction` Preserve accepted behavior after clause erasure across imports and indirect dispatch.

### contract-read

`.read(xs)` permits reads. Leave storage live and unchanged through this input. Do not assume that a separate compatible argument cannot alias it.

**Reject the derivation if**  the read path mutates or releases storage, or a separate compatible argument is incorrectly assumed disjoint.

[Example](../README.md#ownership-contracts) · [project_build_contracts](../tests/test_project_build_contracts.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-read/borrowed-input`)  The borrowed parameter may be read on every admitted exit. Reject a write through that parameter even when there is no call. `ThorDuties.canTouch` · `ThorDuties.read_only` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-read/extent` Preserve live storage and forbid mutation through this parameter.
- `contract-read/interaction` Distinguish writes through an independently authorized alias across calls.

### contract-write

`.write(xs)` allows reads and writes and requires writable live storage. Keep it live on return. Ordinary reads and writes may overlap unless a stronger clause applies.

**Reject the derivation if**  write access is obtained without the declared permission or exceeds the granted scope.

[Example](../README.md#ownership-contracts) · [project_build_contracts](../tests/test_project_build_contracts.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-write/mutable-borrow`)  Replay ordered integer writes and reads on a live mutable slice followed by caller cleanup. Ordinary overlapping inputs have an abstract entry check. `ThorStatic.access` · `ThorDuties.exact_path` · `ThorStatic.at_call` · `ThorStatic.preserved` · `ThorStaticInput.checked`

**Open obligations**

- `contract-write/extent` Require writable live storage and preserve the owner on return.
- `contract-write/interaction` Check writes through reborrowed views and aliases in nested calls.

### contract-exclusive

`.exclusive(xs)` grants exclusive access to the allocation of a flat slice. No other argument shares its allocation, even via a disjoint range. Finish competing borrows before entry. A returned view must reach its last use before conflicting owner access.

**Reject the derivation if**  a competing alias remains usable during an exclusive loan.

[Example](../README.md#ownership-contracts) · [project_ownership_flow](../tests/test_project_ownership_flow.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py)

**Model theorem** (`contract-exclusive/conflict`)  Conflicting borrow lineages given overlap and access facts. `VetOwnership.conflict` · `VetOwnership.exclusive_until_last_use`

**Model theorem** (`contract-exclusive/sibling`)  Exclusive and consuming arguments cannot share a backing slot with another actual, even on disjoint ranges. `ThorContracts.permits` · `ThorContracts.no_sibling`

**Odin replay** (`contract-exclusive/last-use`)  Exclude overlapping generations at entry. Check the order of owner and result uses in a direct exclusive return with no intermediate projection. Other loan sets are modeled at entry only. `ThorCaller.borrows` · `ThorDuties.exclusive` · `ThorCaller.last_use` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-exclusive/extent` Derive exclusivity of the whole backing allocation at entry.
- `contract-exclusive/interaction` Exclude every overlapping use until the end of the loan.

### contract-consume

`.consume(xs)` requires the whole owner and exactly one release. For owned rows release the rows before the table. All caller aliases expire on the consuming outcome. Returning the allocation instead does not satisfy this clause.

**Reject the derivation if**  a consumed owner survives on the wrong path or is released more than once.

[Example](../README.md#ownership-contracts) · [project_ownership_transfers](../tests/test_project_ownership_transfers.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-consume/unwind`)  Direct single-buffer release helpers including supported defers. `VetFlow.unwind` · `OdinReplay.preservation`

**Odin replay** (`contract-consume/normal-release`)  A whole slice is released once on unconditional normal exits, immediately or as the sole final defer. Reject a projected argument or a conflicting pending release. `ThorDuties.promise` · `ThorDuties.consumed` · `ThorDuties.handoff` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-consume/extent` Establish whole-owner provenance and exactly one release on each successful path.
- `contract-consume/interaction` Compose conditional consumption with nested owned rows and deferred cleanup.

### contract-take

`.take(data)` retires the caller's authority, including previous aliases. The recipient must release the owner, forward it as owned or transfer it to the specified destination. Reject borrowed arguments, outstanding competing cleanups and subsequent use of the old owner.

**Reject the derivation if**  a successful move leaves the sender usable or a failed move invalidates the original owner.

[Example](../README.md#ownership-contracts) · [project_ownership_transfers](../tests/test_project_ownership_transfers.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-take/transfer`)  Direct single-buffer identity transfer, including caller alias invalidation. `VetFlow.handoff` · `VetFlow.transfer_checked` · `OdinReplay.preservation`

**Odin replay** (`contract-take/whole-input`)  Require a live whole input, accounting for pending cleanup. Check release and direct owner handoff, including old aliases. `ThorDuties.entry` · `ThorDuties.handoff` · `ThorDuties.no_view_transfer` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-take/extent` Retire the original owner and every alias on transfer.
- `contract-take/interaction` Propagate guarded transfer to callers through nested helpers.

### contract-owns

`.owns(dst, data)` requires the corresponding take with the same guard. Move the owner into a writable empty caller slot or append it to an eligible row list. Require distinct compatible live storage. A failed insertion cannot establish the promised move.

**Reject the derivation if**  transferred storage is associated with the wrong destination or can outlive the destination's cleanup.

[Example](../README.md#ownership-contracts) · [project_ownership_transfers](../tests/test_project_ownership_transfers.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py)

**Model theorem** (`contract-owns/installation`)  A checked conditional row move on its selected outcome must use its declared available slot. The caller supplies destination availability. `ThorContracts.accepts` · `ThorContracts.installed`

**Odin replay** (`contract-owns/empty-slot`)  Move into a distinct empty caller slot and retire the original generation. Require matched guards on both clauses. Dynamic lists have separate implementation tests. `ThorStatic.inspect` · `ThorDuties.handoff` · `ThorDuties.guarded` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-owns/extent` Establish destination ownership with a matching take and guard.
- `contract-owns/interaction` Account for overwritten owners and failure before installation.

### contract-drain

`.drain(rows)` releases every independently owned row exactly once. The outer slice stays live with the caller, who must release or transfer it separately.

**Reject the derivation if**  draining leaves the wrong live children, invalidates unrelated storage or loses a required cleanup.

[Example](../README.md#ownership-contracts) · [project_contract_composition](../tests/test_project_contract_composition.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-drain/row-identity`)  Derive independent row slots from a full initialization loop and release them once in order before the caller releases the outer table. `ThorStatic.dropRows` · `ThorStatic.drained` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-drain/extent` Release each distinct owned row exactly once without releasing the outer slice.
- `contract-drain/interaction` Reject duplicate row ownership and incomplete drains across loops.

### contract-return-view

`.return_view(xs, …)` limits a borrow to listed origins. Keep every still-possible origin live and stable through the borrow's last use. Returning a view grants no release authority. Check each specified output, including named result paths, after substitution.

**Reject the derivation if**  a returned view has the wrong provenance, extent, permission or lifetime.

[Example](../README.md#ownership-contracts) · [project_ownership_flow](../tests/test_project_ownership_flow.py) · [project_contract_composition](../tests/test_project_contract_composition.py) · [readme_examples](../tests/test_readme_examples.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-return-view/obligation`)  Single-input slice helper returning a view to its caller. `VetReplay.Guarantee` · `VetFlow.callee_obligations` · `OdinReplay.preservation`

**Model theorem** (`contract-return-view/containment`)  A returned view must be contained in the declared origin, with its live epoch, type and permissions preserved or narrowed. `ThorContracts.contained` · `ThorContracts.returned_view`

**Odin replay** (`contract-return-view/result-borrow`)  Check the source of a flat borrowed result, including a suffix, and the caller lifetime. A projected result confers no release permission. `ThorStatic.effectOps` · `ThorStatic.erase` · `ThorStatic.same_header` · `ThorStatic.preserved` · `ThorStaticInput.checked`

**Open obligations**

- `contract-return-view/extent` Prove the result stays inside an allowed input origin with valid permissions.
- `contract-return-view/interaction` Track all possible origins through conditional returns and caller retention.

### contract-return-owned

`.return_owned` delivers a fresh whole allocation or an authorized whole take. Require independent ownership for independent result obligations and exactly one eventual release or further transfer per owner.

**Reject the derivation if**  a borrowed or already transferred value is accepted as an independent owner.

[Example](../README.md#ownership-contracts) · [project_contract_composition](../tests/test_project_contract_composition.py) · [fn_source_proof](../tests/test_fn_source_proof.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`contract-return-owned/handoff`)  Selected forwarded and fresh whole-buffer results at a reached call. `VetReplay.Guarantee` · `VetFlow.caller_preserved` · `OdinReplay.preservation`

**Odin replay** (`contract-return-owned/fresh-or-moved`)  Check a fresh integer slice or unchanged taken header. Check the selected caller ledger and its final release. `ThorStatic.erased` · `ThorDuties.no_view_transfer` · `ThorStatic.at_call` · `ThorStatic.same_header` · `ThorStaticInput.checked`

**Open obligations**

- `contract-return-owned/extent` Check a fresh whole allocation or explicitly permitted whole take.
- `contract-return-owned/interaction` Preserve disjointness and final cleanup through forwarding callers.

### contract-guard

Only take, consume and owns can be guarded by `if ok` or its negation on the declared Boolean outcome. Match guards on a paired move. On a false guard retain the original owner. Evidence about a different call, Boolean or overwritten flag does not determine this outcome.

**Reject the derivation if**  ownership changes on the wrong Boolean outcome or is justified by a different call's result.

[Example](../README.md#ownership-contracts) · [project_ownership_transfers](../tests/test_project_ownership_transfers.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py)

**Model theorem** (`contract-guard/branch`)  Conditional retirement with a supplied guard outcome and origin set. `VetOwnership.transfer` · `VetOwnership.transfer_exact`

**Model theorem** (`contract-guard/status`)  A guarded take into a specified destination preserves the original generation on failure and retires it on success while a fresh owner survives. `ThorContracts.matchesEnd` · `ThorContracts.conditional`

**Odin replay** (`contract-guard/status-paths`)  Evaluate the body for both Boolean inputs. Derive the observed status independently of the promised polarity. Follow the selected literal call through its corresponding cleanup branch. `ThorStaticParse.outcome` · `ThorDuties.guarded` · `ThorDuties.exact_path` · `ThorStatic.at_call` · `ThorStaticInput.checked`

**Open obligations**

- `contract-guard/extent` Bind success or failure to the correct Boolean result and polarity.
- `contract-guard/interaction` Propagate correlations through assignments, branch joins and early exits.

### contract-worker

A submitted job holds the specified loan or transferred owner. Require disjoint writable partitions, compatible readers and a checked target. A failed submission cannot count as a running job. End a loan only on the matching completion path. Preserve the [worker and shared ownership rules](ownership-composition.md).

**Reject the derivation if**  a worker escapes its join, loses cleanup or receives data outside its permitted lifetime.

[Example](../README.md#checked-workers) · [worker_contracts](../tests/test_worker_contracts.py) · [worker_composition](../tests/test_worker_composition.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_safety](../tests/test_translation_safety.py) · [translation_static](../tests/test_translation_static.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`contract-worker/lanes`)  Partition disjointness and join constraints for modeled jobs. `VetWorkers.InLane` · `VetWorkers.partition_disjoint` · `VetWorkers.no_early_join`

**Model theorem** (`contract-worker/frame`)  Outstanding workers sharing the argument origin permit only concurrent reads. Assumes a complete list of live jobs and correct join synchronization. `ThorContracts.permits` · `ThorContracts.worker_frame`

**Odin replay** (`contract-worker/split-and-wait`)  Replay the split, element update callback, matching wait and release. Check disjoint nonempty halves and compatible task sets. The library provides scheduling and synchronization. `ThorChecks.workers` · `ThorChecks.task_step` · `ThorChecks.joined` · `ThorStaticInput.partition` · `ThorStaticInput.checked`

**Model theorem** (`contract-worker/mailbox`)  For a matched one-shot channel, both wait orders and inline fallback preserve publication, callback count and reclamation. Cancelling before send invokes no action. Assume the stated synchronization interface. `ThorMailbox.advance` · `ThorMailbox.progress` · `ThorMailbox.remaining` · `ThorMailbox.possible` · `ThorMailbox.history` · `ThorMailbox.deliver` · `ThorMailbox.cancel`

**Model theorem** (`contract-worker/ring`)  Given positive capacity and matching job completion, arbitrary finite submissions and receives preserve the ordered deliveries and the first failing operation, including close with outstanding jobs. `ThorMailbox.slot` · `ThorMailbox.ring` · `ThorMailbox.vacant` · `ThorMailbox.fifo` · `ThorMailbox.inserted` · `ThorMailbox.removed` · `ThorMailbox.commands` · `ThorMailbox.queue`

**Open obligations**

- `contract-worker/extent` Check loan and transfer boundaries on every submitted job.
- `contract-worker/interaction` Account for partial startup, joins and shared read access through callbacks.

### contract-shared

Copying a handle retains the same ticket. Count each independently issued ticket once. A ticket can be closed once. Keep shared storage alive through valid strong references and guards. A weak handle alone cannot keep storage usable. Respect the active guard's read or write permission.

**Reject the derivation if**  a copied ticket is closed twice, a weak handle keeps storage live on its own or a guard grants the wrong access.

[Example](../README.md#checked-workers) · [shared_ownership](../tests/test_shared_ownership.py) · [project_ownership_advanced](../tests/test_project_ownership_advanced.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_static](../tests/test_translation_static.py)

**Model theorem** (`contract-shared/tickets`)  Modeled histories of separately issued tickets. `VetTickets.step` · `VetTickets.account` · `VetTickets.copied_ticket_closes_once`

**Odin replay** (`contract-shared/guard-trace`)  Require permission at each access and release. A complete single-cell trace ends with no tickets and exactly one payload destruction. Abstract ticket tests include weak references. `ThorChecks.tickets` · `ThorChecks.closed` · `ThorChecks.destruction` · `ThorStaticInput.checked`

**Open obligations**

- `contract-shared/extent` Derive ticket issue and retirement from real handle operations.
- `contract-shared/interaction` Preserve pinning, copying and last-release behavior under concurrent access.

## Numbers, directives and tool boundaries

### number-big

`Integer` represents an arbitrary-precision whole value and `Rational` an exact fraction. Resolve literal and operator types before evaluation. Preserve mathematical value and the [copy, temporary and deletion rules](arbitrary-precision.md) through conversions, runtime operations and compile-time reconstruction. Do not embed helper-process addresses.

**Reject the derivation if**  an exact value changes magnitude, sign, denominator, precision, allocation or release.

[Example](../README.md#arbitrary-precision-numbers) · [big_language](../tests/test_big_language.py) · [transpiler_boundaries](../tests/test_transpiler_boundaries.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_compute](../tests/test_translation_compute.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`number-big/digits`)  Exact multiply-add on arbitrary-size integers and addition of a finite decimal to a rational. Check nonzero static views, unique backing definitions, signed 63-bit limb magnitudes and canonical reduced fractions against both complete token streams. Assumes the declared runtime digit ABI. `ThorDigits.accepts` · `ThorDigits.nextDigit` · `ThorDigits.exactFraction` · `ThorDigits.reduced` · `ThorDigits.accepted`

**Project replay** (`number-big/mutation`)  Distinct local Integer slots and simple literal, clone or binary operands. Read all values before the first replacement. Numeric storage and successful library operations use a shared contract. This does not establish arbitrary aggregate ownership or allocation success. `ThorLibrary.NumberUpdate.run` · `ThorLibrary.snapshot_before_commit`

**Odin replay** (`number-big/literal-conversion`)  Compare positional decimal magnitude with left-to-right accumulation for a canonical nonnegative integer. Bind the original digits, result deletion and private runtime import. Native representation and allocation remain assumed. `ThorServiceInput.render` · `ThorServices.numeric` · `ThorServices.agrees` · `ThorServiceInput.checked` · `ThorServiceInput.package_checked`

**Open obligations**

- `number-big/extent` Prove exact arithmetic, normalization and conversions for all operators.
- `number-big/interaction` Preserve storage and cleanup through mixed runtime and compile-time expressions.

### attr-no-alloc

Check `@(no_alloc)` bodies and selected `#+vet no_alloc` files under the [allocation policy](no-alloc.md). Include transitive ordinary helper calls and allocation-capable builtins even if the current size is zero. Keep documented fatal-reporting exceptions separate. Reject a required allocation-free path that cannot be established.

**Reject the derivation if**  an allocating operation is admitted in a no-allocation context without the required exemption.

[Example](../README.md#allocation-free-contracts) · [no_alloc](../tests/test_no_alloc.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_library](../tests/test_translation_library.py) · [translation_static](../tests/test_translation_static.py)

**Project replay** (`attr-no-alloc/removal`)  Preserve the selected body while erasing a no_alloc procedure attribute or file directive. The allocation policy check itself is outside this theorem. `ThorLink.File.render` · `ThorLink.project`

**Odin replay** (`attr-no-alloc/reachable-costs`)  Require a closed region with no executed allocation, including recursive call graphs and assertion policy. Byte replay checks a direct allocation or borrow in one annotated body. `ThorChecks.noAlloc` · `ThorChecks.reachable` · `ThorChecks.allocation_free` · `ThorDuties.declaration` · `ThorStaticInput.checked`

**Open obligations**

- `attr-no-alloc/extent` Show every reachable call obeys the selected allocation policy.
- `attr-no-alloc/interaction` Preserve no-allocation restrictions through helpers and SDK specialization.

### attr-unused

`@(unused)` marks an intentionally unreferenced declaration. A qualifying use is an error, including after a warm cache hit. Preserve other attributes. It grants no exemption from type, ownership or effect checks.

**Reject the derivation if**  an actually used declaration passes as unused, or removing the attribute changes another check.

[Example](../README.md#unused-declaration-contracts) · [readme_examples](../tests/test_readme_examples.py) · [translation_workspace](../tests/test_translation_workspace.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`attr-unused/unreferenced-body`)  Require an unreferenced declaration to meet its body obligations. Erase its unused marker while retaining private. Reject a direct reference. `ThorDuties.validate` · `ThorDuties.declaration` · `ThorDuties.target` · `ThorStaticInput.checked`

**Open obligations**

- `attr-unused/extent` Bind unused advice to the intended declaration and actual reachable uses.
- `attr-unused/interaction` Preserve other attributes across insertion, erasure and repeat application.

### attr-ignore

`@(vet_ignore={…})` suppresses only named eligible advice at its declaration. It cannot suppress compulsory checks, manufacture proof or permit a fix to an ignored site. Resolve options contextually and reject malformed entries.

**Reject the derivation if**  an advice exemption suppresses a mandatory error, changes eligibility for unrelated edits or supplies safety evidence.

[Example](../README.md#local-vet-suppressions) · [vet_ignore_sets](../tests/test_vet_ignore_sets.py) · [readme_examples](../tests/test_readme_examples.py)

**Open obligations**

- `attr-ignore/extent` Suppress exactly eligible diagnostics for the selected declaration.
- `attr-ignore/interaction` Keep mandatory checks and unrelated fixes active in nested scopes.

### vet-verdict

For the selected executable report unsafe on a witnessed reachable violation, safe only with startup and complete relevant evidence, otherwise undetermined. A search stop cannot supply missing evidence. Independent proof may already cover the obligation. Keep leaks and cleanup stops separate. See the [verdict rules](lifetime-vet.md#checked-project-verdict).

**Reject the derivation if**  incomplete safety evidence is labeled safe or a reported unsafe trace is infeasible under the selected configuration.

[vet_certificates](../tests/test_vet_certificates.py) · [project_memory_verdict](../tests/test_project_memory_verdict.py)

**Model theorem** (`vet-verdict/outcomes`)  Decision given startup, witness, coverage and alternative evidence. `VetVerdict.decideProject` · `VetVerdict.safe_exact` · `VetVerdict.unsafe_exact` · `VetVerdict.exhausted`

**Open obligations**

- `vet-verdict/extent` Derive each verdict from actual reachable source operations and limits.
- `vet-verdict/interaction` Compose independently checked calls while preserving unknowns and separating leaks.

### vet-edit

`vet --apply` may change a declaration only with evidence for the edit across the relevant configurations. Preserve uncertain imports, aliases, existing attributes and behavior. Apply interdependent edits as one validated batch and require idempotence. A suggestion alone never establishes ownership.

**Reject the derivation if**  an edit changes a live declaration, an ignored site, another active configuration or the next identical apply.

[extension_contracts](../tests/test_extension_contracts.py) · [vet_declarations](../tests/test_vet_declarations.py)

**Open obligations**

- `vet-edit/extent` Prove each rewrite preserves public bindings and configuration-specific effects.
- `vet-edit/interaction` Compose edits without changing comments, other attributes or second-run behavior.

### tool-errors

Reject invalid active forms before executing a required computation that depends on them. Report the original source site and underlying cause. For unsaved editor input use current text and matching position units. A conservative refusal must be distinguishable from a witnessed failure.

**Reject the derivation if**  a required diagnostic disappears, moves to generated text or changes its source attribution.

[rust_compiler](../tests/test_rust_compiler.py) · [contract_tls](../tests/test_contract_tls.py) · [translation_library](../tests/test_translation_library.py)

**Open obligations**

- `tool-errors/extent` Preserve error kind and source location for rejected syntax and operations.
- `tool-errors/interaction` Keep diagnostics precise across helpers, inactive branches and source overlays.

## Library boundaries

### basic-import

Library helpers obey ordinary namespace and selection rules. The [basic API](../runtime/basic/README.md) defines overloads, defaults, return forms and allocation contracts. Importing a helper does not change the corresponding language operator.

**Reject the derivation if**  a basic symbol resolves to a different provider or brings unintended names into scope.

[Example](../README.md#importing-basic-helpers) · [readme_examples](../tests/test_readme_examples.py) · [basic](../tests/test_basic.py) · [translation_library](../tests/test_translation_library.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_services](../tests/test_translation_services.py)

**Project replay** (`basic-import/resolution`)  File-local calls and Boolean guards for modeled selected and wildcard exports. Both the source lookup and the private target qualifier must identify one package. Export lists and lexical scope classification are trusted. `ThorLibrary.resolves` · `ThorLibrary.unique` · `ThorLibrary.qualify` · `ThorLibrary.resolved_call` · `ThorFlow.imported_effect` · `ThorFlow.imported_guard`

**Model theorem** (`basic-import/provider`)  Match every resolved use to its original provider even for unchanged Odin fragments. Assume the two frontend environments and the layout and dispatch checks reported by project replay. `ThorNames.nativeContext` · `ThorNames.unchanged`

**Open obligations**

- `basic-import/extent` Check package identity and native helper selection for all import forms.
- `basic-import/interaction` Resolve conflicts and shadowing across files and transitive libraries.

### basic-map

Infer callbacks from data under the documented signature. `fmap` returns allocated mapped elements. `filter` evaluates its predicate once per element and keeps selected elements in source order. Copies of reference-like elements remain shallow unless the helper explicitly promises cloning.

**Reject the derivation if**  a mapped element or result field is lost, evaluated twice or assigned the wrong position.

[Example](../README.md#mapping-and-filtering) · [basic_extensions](../tests/test_basic_extensions.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-map/order`)  Successful map over values with a fixed element function. Shallow copies and callback resolution are assumed. `ThorCollections.mapped` · `ThorCollections.map_order`

**Model theorem** (`basic-map/stateful-iteration`)  Compare recursive visits with stateful output accumulation, including zero or many values per visit. An explicit error ends traversal before any later job. `ThorServices.visit` · `ThorServices.iteration` · `ThorServices.halt`

**Open obligations**

- `basic-map/extent` Match callback positions, result types and output ownership for each map variant.
- `basic-map/interaction` Preserve input immutability and partial output cleanup through nested maps.

### basic-pmap

`pmap` maps each job to the result position of the same index, including named multi-output records. Preserve callback selection and output ownership across the [documented input and execution modes](../runtime/parallel/README.md). Scheduling order is unspecified.

**Reject the derivation if**  a successful input lacks its result, a worker outlives its inputs or a partial launch leaks work or storage.

[Example](../README.md#parallel-mapping) · [pmap](../tests/test_pmap.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_library](../tests/test_translation_library.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-pmap/partition`)  Worker selection accounts for empty inputs, invalid requests, nested calls and unavailable work storage. The quotient/remainder split covers each input exactly once. Scheduling partitions caller and worker obligations under task allocation or thread creation failure. Native scheduling, capture validity and joins remain assumptions. `ThorParallel.owns` · `ThorParallel.next` · `ThorParallel.monotone` · `ThorParallel.finish` · `ThorParallel.disjoint` · `ThorParallel.cover` · `ThorParallel.fallback` · `ThorParallel.in_bounds` · `ThorParallel.count_bounds` · `ThorParallel.schedule`

**Model theorem** (`basic-pmap/workers`)  One execution and ordered retirement per projected worker. Reconstruction assumes every logical index completes once and a fixed result per job. Capture facts, allocator behavior and scheduling remain explicit premises. `ThorWorkers.history` · `ThorWorkers.lifecycle` · `ThorWorkers.completion` · `ThorWorkers.in_order`

**Model theorem** (`basic-pmap/schedule`)  Every maximal shuffle of the finite worker queues covers all job indices once. Each projected lifecycle is exact. Independent jobs return results in input order even after work storage, task storage or creation failure. Assume progressing native operations and terminating callbacks. `ThorSchedule.Run` · `ThorSchedule.progress` · `ThorSchedule.account` · `ThorSchedule.decreases` · `ThorSchedule.terminates` · `ThorSchedule.possible` · `ThorSchedule.drain` · `ThorSchedule.replay_sound` · `ThorSchedule.chunk` · `ThorSchedule.prefix_jobs` · `ThorSchedule.jobs` · `ThorSchedule.project` · `ThorSchedule.scheduled` · `ThorSchedule.local_history` · `ThorSchedule.outputs`

**Open obligations**

- `basic-pmap/extent` Match each job and named result to its input index, including fallback.
- `basic-pmap/interaction` Preserve joins and result ownership under every supported schedule and launch failure.

### basic-sort

`sorted` allocates a copy ordered by the supplied comparator or the default comparison. Preserve the input sequence. Do not infer a stable order among ties without a separate guarantee.

**Reject the derivation if**  the wrong comparator is selected or ordering, mutation or default evaluation differs.

[Example](../README.md#sorted-copies) · [readme_examples](../tests/test_readme_examples.py) · [defaults](../tests/test_defaults.py) · [translation_library](../tests/test_translation_library.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_certificate](../tests/test_translation_certificate.py) · [translation_services](../tests/test_translation_services.py)

**Project replay** (`basic-sort/selection`)  The one-argument sorted call must use the selected basic package and the corresponding generated default comparator. The comparison and sort implementations remain library assumptions. `ThorLibrary.Piece.valid` · `ThorLibrary.resolved` · `ThorFlow.imported_effect` · `ThorLink.project`

**Model theorem** (`basic-sort/copy`)  Check a proposed permutation against the comparator and preserve multiplicities. No stability guarantee or proof of the native sorting routine. `ThorCollections.orderedCopy` · `ThorCollections.sorted`

**Open obligations**

- `basic-sort/extent` Show each result is a permutation respecting the selected ordering relation.
- `basic-sort/interaction` Preserve input and shallow ownership through explicit comparator specialization.

### basic-arena

A scoped arena owns its backing blocks and management allocations. Release via the saved parent at scope exit. Storage dependent on that arena cannot be used after destruction. A shallow copy does not extend its lifetime.

**Reject the derivation if**  an arena dies before the last permitted use or retains storage beyond the specified cleanup.

[Example](../README.md#scoped-arenas) · [scoped_arena](../tests/test_scoped_arena.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-arena/destroy`)  Arena destruction removes exactly its generations. Allocation and arena membership are assumptions. `ThorCollections.destroy` · `ThorCollections.scoped_arena`

**Open obligations**

- `basic-arena/extent` Relate allocations and management storage to the correct arena identity.
- `basic-arena/interaction` Release every arena resource across failure, nested scopes and early exits.

### basic-clone

For a supported graph, deep cloning preserves reachable values, sharing, cycles and supported interior references in separate storage. Respect [clone and destruction boundaries](deepclone.md). Ordinary assignment remains shallow.

**Reject the derivation if**  a clone aliases mutable original storage, loses graph relationships or copies outside a view.

[Example](../README.md#deep-graph-copies) · [deepclone](../tests/test_deepclone.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-clone/graph`)  Supported graph edges preserve generation aliases and interior offsets along any finite path, including cycles. Assumes fresh relocation and complete edge extraction. `ThorCollections.cloned` · `ThorCollections.topology` · `ThorCollections.alias`

**Open obligations**

- `basic-clone/extent` Match copied graph topology to actual typed allocations and edges.
- `basic-clone/interaction` Preserve sharing and cycles under nested containers, failure and final cleanup.

### basic-hash

Hash supported logical values without allocation under the [basic API](../runtime/basic/README.md). Respect its algorithm, pointer and cycle restrictions. Hash equality alone does not establish value equality.

**Reject the derivation if**  chunking, key representation or equality changes the specified hash behavior.

[Example](../README.md#allocation-free-value-hashing) · [hash](../tests/test_hash.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-hash/chunks`)  Incremental folding of a canonical byte stream ignores chunk boundaries. Schema, byte selection and hash algorithms are supplied. `ThorCollections.reduce` · `ThorCollections.hash_chunks`

**Open obligations**

- `basic-hash/extent` Relate logical keys and canonical bytes to concrete hash routines.
- `basic-hash/interaction` Check nested records, padding and architecture-dependent representations.

### basic-zip

`zip` yields an allocation-free named structure-of-arrays view whose length is the shortest input. Each column borrows its corresponding backing storage with its original permissions.

**Reject the derivation if**  a zipped input is traversed outside its extent or results are paired with the wrong position.

[Example](../README.md#named-zip-views) · [readme_examples](../tests/test_readme_examples.py) · [basic](../tests/test_basic.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-zip/shortest`)  Two-column observation and length through the shorter column. Native view storage and permissions remain external. `ThorCollections.row` · `ThorCollections.zip` · `ThorCollections.shortest`

**Open obligations**

- `basic-zip/extent` Show subviews preserve origins and offsets up to the shortest length.
- `basic-zip/interaction` Preserve allocation freedom and alias permissions through mixed inputs.

### basic-reduce

Apply the [basic API](../runtime/basic/README.md) for printing, conversion, parsing, reductions and the remaining helpers. Preserve argument evaluation even when a reduction can decide early. An allocated conversion result is caller-owned. A borrowed view cannot outlive its input.

**Reject the derivation if**  the initial value, reduction order, empty behavior or callback effects differ.

[Example](../README.md#printing-conversion-and-reductions) · [basic](../tests/test_basic.py) · [readme_examples](../tests/test_readme_examples.py) · [translation_interfaces](../tests/test_translation_interfaces.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`basic-reduce/pieces`)  Left-to-right reduction without reassociation, with separate short-circuit Boolean identities for already evaluated arguments. `ThorCollections.reduce` · `ThorCollections.pieces` · `ThorCollections.short`

**Model theorem** (`basic-reduce/status`)  Check both optional status and value against a supplied parser. Conversion arithmetic remains in the SDK. `ThorCollections.parsed` · `ThorCollections.status`

**Open obligations**

- `basic-reduce/extent` Match each parse, reduction, conversion and print result to its library contract.
- `basic-reduce/interaction` Preserve evaluation order, errors and allocation behavior through nested helper calls.

## Emitter and toolchain boundaries

### emit-readonly

Only independently constructed constant slice data eligible for read-only storage may be shared. An existing view retains its original storage and lifetime.

**Reject the derivation if**  a read-only literal gains writable aliases or a mutable value is substituted with shared constant storage.

[readonly_literal_data](../tests/test_readonly_literal_data.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py)

**Odin replay** (`emit-readonly/decimal-data`)  For a selected integer slice literal at a checked declaration span, ordinary decimal elements are independent of existing storage. The output preserves the declaration except for the binding marker and required local or package storage attribute. `ThorOrigins.promoted` · `ThorOrigins.promotion`

**Open obligations**

- `emit-readonly/extent` Derive static eligibility and element layout from the actual initializer.
- `emit-readonly/interaction` Preserve ownership through generic constants, nested records and materialized results.

### emit-resources

A source-relative resource reference continues to denote the same resource after moving code into a generated directory or helper.

**Reject the derivation if**  a source-relative reference denotes a different resource or stale contents.

[rust_compiler](../tests/test_rust_compiler.py) · [migrate](../tests/test_migrate.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py)

**Odin replay** (`emit-resources/literal-rebase`)  For host-decoded simple literal resources, the selected operation and ordered nonempty relative path survive relocation. The host checks use spans, paths, and bytes before and after emission. `ThorOrigins.ordered` · `ThorOrigins.rebase` · `ThorOrigins.every_reference`

**Odin replay** (`emit-resources/package-inputs`)  Successful replay fixes the source-derived package plan and ordered paths for literal file, directory, hash and existence requests even if output or fresh suffixes vary. The host supplies the bytes and rechecks resource observations. `ThorPackage.check` · `ThorPackage.package_checked` · `ThorPackage.determines`

**Open obligations**

- `emit-resources/extent` Resolve actual source-relative paths and preserve resource identity.
- `emit-resources/interaction` Compose imported resources with overlays, constants and generic helpers.

### emit-private

An extracted helper reads the same bindings as its source. Introducing a helper cannot capture a user name, re-evaluate an operand, or change the target of an exit.

**Reject the derivation if**  a generated identifier captures a user declaration or a private helper changes observable state.

[branch_locations](../tests/test_branch_locations.py) · [translation_package](../tests/test_translation_package.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [index_general](../tests/test_index_general.py)

**Model theorem** (`emit-private/private`)  Typed scalar bindings after resolution. A fresh private write preserves all public observations. `ThorSemantics.assign` · `ThorSemantics.read_after_assign` · `ThorSemantics.private_temp`

**Odin replay** (`emit-private/package-private`)  In linked plans no source token has a generated prefix. Exact reconstruction checks generated capture names and the imported callee inside an extracted bound. This excludes arbitrary helper bodies. `ThorPackage.fresh` · `ThorPackage.frame` · `ThorPackage.disjoint`

**Project replay** (`emit-private/nested-helpers`)  Reconstruct the spelling and scope of nested expression helpers. Prove forwarding rules and an exact partition of untouched bytes and replacements for every successful edit sequence. `ThorExprEmission.render` · `ThorExprEmission.P.refValue` · `ThorExprEmission.passing` · `ThorExprEmission.nested` · `ThorExprEmission.partition` · `ThorExprEmission.complete`

**Project replay** (`emit-private/symbol-scan`)  Generate the capture module and prove its abstract insertion scan and relative argument numbering for every symbol stream. Assumes the visitor identifies the correct free uses and Rust implements the modeled primitives. `ThorExprNative.loop` · `ThorExprNative.installed` · `ThorExprNative.simulation` · `ThorExprNative.traversal` · `ThorExprNative.origin` · `ThorExprNative.firstNode` · `ThorExprNative.layoutOf` · `ThorExprNative.loaded` · `ThorExprNative.lowered` · `ThorExprNative.exact`

**Open obligations**

- `emit-private/extent` Map free variables to arguments, context, and reference captures.
- `emit-private/interaction` Prove helper freshness and exit targets under nested generated procedures.

### emit-conversion

A type substitution or conversion introduced for a checked generic body preserves the resolved source operation and does not introduce a runtime evaluation of a type witness.

**Reject the derivation if**  a conversion changes the selected type, grouping, bit representation, overflow or rounding rule.

[rust_checked_calls](../tests/test_rust_checked_calls.py) · [basic](../tests/test_basic.py) · [translation_structured](../tests/test_translation_structured.py)

**Model theorem** (`emit-conversion/dyadic`)  Round a signed finite dyadic to binary16, binary32 or binary64. Guard and sticky bits agree with comparing distances with ties to even, including carry at the maximum and the subnormal boundary. The exponent and format definitions are shared. `ThorValues.convert` · `ThorValues.rounding` · `ThorValues.even_tie` · `ThorValues.conversion` · `ThorTree.nesting`

**Open obligations**

- `emit-conversion/extent` Check actual typed widths and representation restrictions of each conversion.
- `emit-conversion/interaction` Preserve inferred and explicit conversions across generic and nominal boundaries.

### emit-assignment

When expanding a parallel assignment, capture the destinations before the right-hand values. Keep computed references and the order in which stores become visible.

**Reject the derivation if**  a destination is evaluated again, captured late, redirected by a later operand or written out of order.

[native_policy_projection](../tests/test_native_policy_projection.py) · [translation_structure](../tests/test_translation_structure.py) · [translation_input](../tests/test_translation_input.py) · [translation_evaluation](../tests/test_translation_evaluation.py) · [index_general](../tests/test_index_general.py)

**Finite check**  864 comparisons with a separate oracle across two evaluators, both bounds modes, two backing choices, three view offsets and both indices from -3 through 2. Compare the result or stop, call count and both arrays. Run all 96 in-range cases natively in checked, assertions-disabled and unchecked release builds.

**Odin replay** (`emit-assignment/typed-operands`)  An independent event pass checks every operand of every accepted place procedure against the visible slots and earlier signatures, including a call replacing a slice header. It checks target arity and permissions without deciding evaluation order. `ThorInput.checkedEvent` · `ThorInput.integer_sound` · `ThorInput.event_checked` · `ThorInput.operands_typed` · `ThorInput.destinations`

**Odin replay** (`emit-assignment/parallel-stores`)  Collecting addresses then values agrees with the target continuation schedule for every admitted arity. Commits use saved absolute cells, including after header replacement. Later overlapping writes win. The result composes through an operation list in the checked assignment grammar. `ThorEvaluation.parallel` · `ThorEvaluation.committed` · `ThorEvaluation.other_cell` · `ThorEvaluation.collected` · `ThorEvaluation.written` · `ThorEvaluation.assignment` · `ThorEvaluation.overlap` · `ThorEvaluation.rebind` · `ThorEvaluation.operation` · `ThorEvaluation.sequence`

**Project replay** (`emit-assignment/capture-frames`)  Convert nested computed keys to helper-local frames, recover all operand locations and preserve simultaneous destinations, RHS effects and overlapping writes in the evaluation model. `ThorExprCapture.close` · `ThorExprCapture.actual` · `ThorExprCapture.environment` · `ThorExprCapture.exactCode` · `ThorExprCapture.value` · `ThorExprCapture.address` · `ThorExprCapture.simultaneous`

**Open obligations**

- `emit-assignment/extent` Resolve indexed and projected destinations to the same places on both sides.
- `emit-assignment/interaction` Preserve aliasing when a later operand changes a previously captured base.

### emit-policy

Compiler-generated checking projections must preserve the source checking policy per file, procedure and statement. A synthetic operand used only for native type checking must not execute in the program.

**Reject the derivation if**  a checking-only value executes or a local override of assertion, bounds or type-assertion policy is lost.

[native_policy_projection](../tests/test_native_policy_projection.py) · [translation_static](../tests/test_translation_static.py)

**Odin replay** (`emit-policy/inherited-checks`)  Preserve each resolved effective setting and elide type-only operations and disabled assertion sites. Closed contract examples use only required operations for all flags. Scope overrides have model evidence. Check preflight switches against real emission profiles. `ThorStatic.project` · `ThorChecks.inherited` · `ThorStatic.policies` · `ThorStatic.required_steps` · `ThorStatic.preserved` · `ThorStaticInput.checked`

**Open obligations**

- `emit-policy/extent` Check inherited bounds flags and statement-level overrides in generated helpers.
- `emit-policy/interaction` Compose migrated files, user overrides and internal projections in the same package.

### emit-sdk

An adapted SDK package retains the original package identity, native operator semantics and native type identity across user and generated imports.

**Reject the derivation if**  a rewrite changes the selected collection, SDK identity, import target, exported symbol or helper signature.

[rust_sdk](../tests/test_rust_sdk.py) · [translation_input](../tests/test_translation_input.py) · [translation_package](../tests/test_translation_package.py)

**Odin replay** (`emit-sdk/overlay-origin`)  For two observed members of one source root relocated to one mirror root, equality and distinctness of their paths are preserved. The host still selects the roots, retrieves files, and resolves the import graph. `ThorOrigins.corresponds` · `ThorOrigins.suffix` · `ThorOrigins.sdk_identity`

**Open obligations**

- `emit-sdk/extent` Connect sparse mirror selection and native helper generation to source declarations.
- `emit-sdk/interaction` Preserve identity through transitive nominal type and package references.

### emit-tracing

Optional memory instrumentation respects existing hooks and the selected entry point. An ordinary build with tracking disabled must not install the debug hooks.

**Reject the derivation if**  tracking hooks change disabled builds, bypass existing hooks or attach to a different entry.

[memory_debug](../tests/test_memory_debug.py) · [rust_memory](../tests/test_rust_memory.py) · [translation_services](../tests/test_translation_services.py)

**Model theorem** (`emit-tracing/hook-selection`)  Select tracking hooks once for a retained non-naked entry. Payload text cannot change the chosen instrumentation. No entry hooks are required with both options off. Assume accurate attribute keys, active entry and native hook behavior. `ThorTrace.plan` · `ThorTrace.keys` · `ThorTrace.off` · `ThorTrace.once`

**Open obligations**

- `emit-tracing/extent` Check hook selection, initialization and source maps for each debug profile.
- `emit-tracing/interaction` Keep tests and user-installed hooks distinct from generated instrumentation.

### emit-certificate

Recording evidence must preserve generated application and library code. Saved replay must bind the actual input, configuration, emitted code and all admitted sites. Missing evidence cannot yield a verified verdict.

**Reject the derivation if**  an input, mode, output, operation or parent-child edge is missing, duplicated, stale or unexplained.

[translation_certificate](../tests/test_translation_certificate.py) · [translation_whole](../tests/test_translation_whole.py)

**Project replay** (`emit-certificate/controls`)  Saved checked-host translations require a whole-workspace derivation and all expected control sites in order. Source selection, byte decoding, positions, parsing and resolution remain host obligations. See the [certificate scope](validation/translation-certificates.md). `ThorCertificate.validate` · `ThorCertificate.complete` · `ThorCertificate.expansions` · `ThorCertificate.preserve`

**Project replay** (`emit-certificate/lifted`)  For a noncapturing slice comparator, the selected control positions recover the original signature, its lifted generic counterpart and the same return operands. The linked renderings and paired resolver separately check default insertion and explicit overrides. `ThorCertificate.callbackSites` · `ThorCertificate.comparator_sites` · `ThorCertificate.expansions`

**Project replay** (`emit-certificate/helpers`)  For the generated addition helper, compare all tested, written and read field names in order. Given the reflected layout predicates and the same per-field operation, both projections produce the same ordered writes. The host checks guards, layout discovery and the pinned runtime regions. `ThorCertificate.fieldPlan` · `ThorCertificate.field_operands` · `ThorCertificate.field_append`

**Project replay** (`emit-certificate/delivery`)  Match the complete ordered input to Odin, including native and excluded bytes, resources, target, tools and the closed list of library identities. Assume faithful enumeration and stable inputs during the host invocation. `ThorDelivery.Delivered` · `ThorDelivery.delivery` · `ThorDelivery.unique_call` · `ThorDelivery.injective` · `ThorWhole.changed`

**Project replay** (`emit-certificate/entry`)  Preserve the unique root entry and arbitrary finite sequences of modeled calls in a shared, closed program of scalar procedures. Every active file has an exact image and each reference has a provider. `ThorWhole.Program` · `ThorWhole.sequence` · `ThorWhole.program`

**Project replay** (`emit-certificate/phase-service`)  Compose a scalar #run binding, including an imported chain, with the single-capture decimal formatting service and exact deferred cleanup. Fresh evaluation and any checked cache input agree on the captured value. Assume the common renderer and runtime contracts. `ThorPipeline.Bound` · `ThorServices.formatted` · `ThorPipeline.result` · `ThorPipeline.composed`

**Project replay** (`emit-certificate/host-project`)  Derive the [whole-project judgment](validation/translation-input.md#check-a-whole-project) for the source-selected fragment on the actual Odin check inputs. Covers the linked subset, complete single-family packages and the specific cross-phase composition. Assumes the published host adapter and native contracts. `ThorWhole.Correct` · `ThorWhole.preservation` · `ThorWhole.sound` · `ThorWhole.consistent`

**Open obligations**

- `emit-certificate/extent` Cover all transformations and dependencies outside the current control schema.
- `emit-certificate/interaction` Compose saved proof steps across repeated specializations and generated libraries.
