# Stage 11A–11G — Sequence indexing and slicing

This is the first [hybrid pilot](translation-hybrid.md#first-milestone).
The release compiler now uses the generated read plan. Ordinary builds
need neither Lean nor an extra verification flag.

**Scope.** The [general indexing proofs](#general-indexing-results) cover
arbitrary nesting in a typed model. A separate theorem starts with Thor
source bytes, follows both parser caches and the resolver, and establishes
the generated file and read behavior for an input-checked direct-return
grammar. [Production tests](../../tests/test_translation_index_pilot.py)
compare actual parser responses, symbol choices, live helper bodies and
files delivered to Odin. The proof for all executions of the native
compiler on unrestricted Thor programs remains open.

## What should happen

```odin
package main
last :: proc(xs: []int) -> int { return xs[-1] }
main :: proc() {}
```

On a checked 64-bit host, calling `last` with any valid nonempty slice
must return its last element. An empty slice must trap. The call itself
is part of the proof even though this particular `main` does nothing.

For a general `base()[index()]` on a slice, save the header returned by
`base`, then evaluate `index` exactly once. Use the length and start of
the saved view. Read from the backing storage *after* the index effects.
If the index rebinds the original variable, the read still uses the old
view. A write to an element in that view remains visible. A trap or a
nonterminating operand prevents subsequent operations. Copying the syntax
of the base into a type query adds no evaluation in the target model.

For length `n`, the domain is `-n ≤ i < n`. Negative values become `n+i`.
The [runtime](../../runtime/sequence/sequence.odin) widens to `i128`
before addition. Its first guard permits `n` to support slice endpoints.
The final Odin subscript rejects `n`. This distinction matters for `xs[0]`
when `len(xs) == 0`. The unchecked claim covers in-range reads only.

## Evidence by stage

| Stage | Result | Boundary |
| --- | --- | --- |
| 11A. Types and scope | [ThorInput](../../proofs/ThorInput.lean) resolves declaration slots from source. [ThorIndexBridge.binding](../../proofs/ThorIndexBridge.lean) preserves resolution under injective renaming. The two equal-typed captures in `pick` remain distinct. | The closed file examples use one package, ordinary procedures, ASCII names and no native siblings. The external Odin parser and full Rust type resolver remain separate implementations. |
| 11B. Meaning | [ThorIndex](../../proofs/ThorIndex.lean) proves widening and narrowing, the last element, empty input, and state preservation. [ThorIndexBridge](../../proofs/ThorIndexBridge.lean) proves the result or trap for every signed offset in a live view and distinguishes both guard sites. The arithmetic proof covers signed inputs through `i128`. | The model assumes a live backing allocation through the read. The behavior of an invalid view is outside this rule. A bound or base can supply an infinite sequence of observations. That assumption does not prove termination of the compiler. |
| 11C. Construction | [ThorIndexPlan](../../proofs/ThorIndexPlan.lean) determines the save-base, save-index, load schedule. The instructions generate literal Rust fragments with origin slots, a saved length source, a location and a check switch. | Type witnesses use Odin's unevaluated type-query contract. The template assumes the supplied builtin and module names resolve as requested. |
| 11D. Composition | `ThorIndex.compose` proves equality for arbitrary nesting of the typed read constructor. Base actions can have arbitrary effects. `context` admits any following continuation. `compiled` connects to the earlier evaluation machine. | Nested expressions outside the read constructor are modeled as child actions. The theorem requires the children to realize those actions. |
| 11E. Production | The kernel compares the exact [handwritten wrapper](../../rust/src/index_read.rs) and [generated module](../../rust/src/index_plan.rs) to their restricted syntax. [ThorIndexDecode](../../proofs/ThorIndexDecode.lean) proves both directions of serialization, including the prologue and terminator. The wrapper proof covers ordering and either rendering failure. | The restricted syntax assumes the semantics of Rust formatting, error propagation, allocation, node reads and the fragment API. There is no verified general Rust frontend, optimizer or executable loader. |
| 11F. Bytes | `ThorIndexBridge.final_text` proves text append in a nonempty buffer for arbitrary child trees. [ThorIndexSource](../../proofs/ThorIndexSource.lean) proves agreement with the independent edit-list image for three complete files, across supported paths and salts. The compiler regression repeats this with real files. | The buffer proof models the text projection. The new inverse checks a restricted Odin grammar. Metadata, module lookup and the operating system are observed outside Lean. |
| 11G. Delivery | `ThorIndexBridge.package_model` joins the decoded schedule, handwritten source, input terms, resulting bytes, cache histories and call behavior. Successful publications with complete keys preserve the result under arbitrary ordering, misses and interrupted publications. | The parser record proof below discharges key separation. The publication proof below covers managed-path retries. The OS implementation and actual handoff still require refinement. |

The three complete inputs are `last` and the two choices of slice in
`pick :: proc(xs, ys: []int, i: int) -> int { return ys[i] }`.
`ThorIndexSource.same_image` proves agreement with `ThorIndexBytes.output`
for arbitrary path and salt strings. `ThorIndexSource.independent` proves
the separate `ThorInput.image` algorithm produces the same complete file
for every nonempty printable ASCII path without a double quote or backslash
and every 12-digit lowercase hexadecimal salt. `ThorIndexDelivery.exact_pair`
then proves that the full checker accepts exactly the reconstructed frontend
packet and that file delivery for the requested target name.

`ThorIndexBridge.runtime_source` extracts the actual `normalize_signed`
declaration from the repository. `guard_spelling` establishes that a
matching template must add the saved length for a negative index, honor
the local switch and allow the endpoint. `actual_guard` connects this
template to a checked read. A change to any of the three decisions has a
counterexample in `guard_changes`. The check uses a restricted grammar.
It assumes the selected declaration is active, resolves to the intended
overload and has the specified Odin primitive semantics. The matching
header, body and comments must be reviewed together when editing it.

## Source-to-file check

**Ahead of time.** [`ThorIndexDelivery.supported`](../../proofs/ThorIndexDelivery.lean)
decides the domain from the source bytes alone, before rendering. It
requires agreement on the site, declaration slots and typed result.
For every such input, `preserves` proves that the decoded plan constructs
a complete file, the Odin reader recovers the same typed return expression
and the read behaves identically under every modeled input and continuation.
It also proves uniqueness of the packet and delivery for `validate`.
The stricter `accepts` check adds independent edit-list regeneration.
For the three closed sources, `pilot` and `exact_pair` discharge the input
and regeneration checks ahead of time. The proof proceeds in four parts.

1. [Source](../../proofs/ThorIndexSource.lean) uses `ThorInput.derive`,
   resolves the return expression, computes both edit boundaries, and derives
   source locations, capture names and helper arguments. It runs the decoded
   shipping plan. The two source intervals on either side of the replacement
   and the procedure header stay byte-for-byte intact.
2. [Route](../../proofs/ThorIndexRoute.lean) gets the parameter spans,
   declaration types, expression roles and bounds settings separately from
   the frontend packet. It looks up the actual source names in declaration
   order and applies the nearest setting first. It independently recovers
   the packet from the source. An operand span pointing to its own declaration
   can pass spelling and slot checks, but fails this position check.
   The ordered conjunction
   selecting a value read also renders the Rust predicate. The kernel checks
   the exact dispatch and mode excerpts, the exported overload lists, the
   competing normalization constraints and the `slice_element` declaration.
3. [Odin](../../proofs/ThorIndexOdin.lean) checks a restricted file grammar
   with an unchanged header and an exact helper shape. It parses the header
   in Odin mode, extracts the actual arguments from the call bytes, checks
   the type witness and resolves the arguments against the parsed formals.
   Replacing `ys` with `xs` in both the call and its witness still produces a
   well-typed call. The inverse recovers slot zero instead of slot one, and
   comparison with the source fails.
4. [Delivery](../../proofs/ThorIndexDelivery.lean) joins the two source
   readings, the target reading, the runtime guard and the cache model.
   `handoff` applies to any accepted observation. It requires a complete
   byte comparison, including the active filename, and agreement with the
   separate Stage 10 edit-list reader. An arbitrary cache history in the
   model leads to the same file. A changed observed file fails even if it
   arrived with a plausible cache key or certificate.

**At the process boundary.** The [adapter](../../tools/translation_index.py)
compares the current input, `thor ast`, project manifest, active files,
runtime collection, source-map origins, expansion, capture regions and any
saved certificate. It derives the private salt from the canonical source
path. It passes the original and generated contents into Lean. The POSIX
[test observer](../../tests/index_odin_observer.py) saves the actual Odin
arguments and package bytes immediately before executing Odin. The tests
compare those bytes against the published output, then replay each distinct
observation. The parser hit counter distinguishes a warm build from a second
miss. The test also uses an uninstrumented no-cache translation.

**Repeat on a saved file.** From the checkout, use a fresh source directory
containing the `last` example above as `main.thor`. Use a separate output
directory. Only the final command runs the proof.

```sh
thor transpile /path/to/pilot --output-dir /path/to/output
python3 -m tools.translation_index /path/to/pilot/main.thor /path/to/output
```

This developer check reads the saved translation without running the
program. It also accepts `transpile --certificate` output. It does not
retroactively observe a backend process. To repeat the build and run
observations use `test_production_handoff` below. Ordinary Thor commands
and the existing `verify-translation --whole` behavior are unchanged.

The current file grammar uses a single ASCII source, ordinary value
parameters of type `[]int` or `int`, one procedure returning an indexed
element and an empty `main`. The index is an integer parameter or a
contiguous negative decimal literal with one to nine digits and no leading
zero. For example, `xs[-17]` is in scope and `xs[- 17]` is outside it.
Use a printable, unescaped ASCII path and the default checked host profile. Calls, computed bases, mutable captures,
directives, writes, other storage types and arbitrary sibling files remain
outside this file theorem. The broader expression machine and execution
tests cover some of those cases separately. A refusal by this check alone
does not diagnose an incorrect program.

## From input tokens through both parser caches

[ThorIndexProduction.closed](../../proofs/ThorIndexProduction.lean) constructs
the output for each of the three files. It quantifies over every modeled
cache history, bucket function, fixed-width digest, path, salt and following
continuation. It requires no certificate, matching output, choice of
parameter or assumption of a successful modeled parse.

1. [Rows](../../proofs/ThorIndexRows.lean) scans the original bytes and
   builds the node table for grouped integer and slice parameters. It computes
   declaration groups, preorder parents, uses and field spans from the
   tokens. [Frontend](../../proofs/ThorIndexFrontend.lean) resolves equal
   spans in insertion order, preferring descendants and excluding the
   owner. The test compares every row of this projection with `thor ast`
   on the three original files and three variants with different names,
   whitespace, literal widths and parameter groups.
2. [Cache](../../proofs/ThorIndexCache.lean) models the
   [Rust record routines](../../rust/src/parse_record.rs). Each record
   contains the schema, parser context and source in that order, with
   separate little-endian 64-bit lengths. It ends in the payload and
   a checksum. A record from a different request cannot yield a hit,
   even if the bucket and checksum functions always collide. The store
   contains completed writes by a deterministic producer. Evictions and
   failed writes are allowed. This result concerns entries reachable
   under that model. It gives no guarantee for arbitrary file edits.
3. Raw hits and misses apply the same decoder to the same parser stdout.
   Normalized hits take a different path.
   [Arena](../../proofs/ThorIndexArena.lean) encodes and independently
   reads the node table, including variable-length integers, interned
   strings, default metadata, field spans, parents and numeric links.
   For the three inputs the kernel checks a full table round trip.
   Tests also compare it with the exact node prefix of the physical cache
   payload. The remaining file metadata, embedded protocol and override
   tables are outside that binary grammar.
4. [Dispatch](../../proofs/ThorIndexDispatch.lean) models the earlier exits
   in `access` before the slice-read call. It computes the bound,
   storage and return arity from the roles. The grammar fixes a direct
   by-value return with no enclosing assignment, address capture, native
   override, migration or constant context. `issue` uses restored indices
   directly. It does not ask the independent token projection to select
   the slot. The kernel also compares the complete source interval from
   the start of `access` through the slice call, the associated helper
   text, the span tie breaker and the record framing functions with
   the checkout. These syntax comparisons detect drift. The meanings of
   Rust operations and the compiler query API still come from the model.

`ThorIndexProduction.composed` adds the raw protocol boundary. It requires
the cold frontend's decoded projection for the current input to equal the
token-derived rows. No other file's parse or cache contents need to be
predicted. The result then follows for cold, raw, normalized and
cache-disabled paths. The current regression checks the cold agreement
on observed runs. It is an assumption for an arbitrary invocation of the
external parser.

**Cache compatibility.** The old raw format checked the payload but did
not record which input produced it. A valid record for `xs[i]` placed at
the key for `ys[i]` returned the earlier identifier. The new format checks
the exact request on both paths. Legacy entries cause a one-time reparse.
No manual cache clearing or new compiler option is needed.

## From the external parser to publication

[ThorIndexPublish.delivered](../../proofs/ThorIndexPublish.lean) starts with
the original bytes of any of the three files, two modeled caches and a
history of previous publications. It constructs the package file, rules out
stale siblings in its managed Odin namespace and interprets the resulting
read. It needs no assumption that the model parsed successfully, picked the
right slice or emitted the expected file.

1. [External](../../proofs/ThorIndexExternal.lean) independently tokenizes
   the bytes, builds a tree and walks it in preorder. The visitor assigns
   parents before visiting children. The parser exports declaration
   separators separately. Only the adapter attaches them to declarations.
2. [Protocol](../../proofs/ThorIndexProtocol.lean) reads the full compact
   reply for this fragment, including absent spans, default flags and the
   empty sections after the nodes. It checks the worker's little-endian
   length and status for one delimited reply. It rejects duplicate keys and
   sorts the role and list maps. The canonical encoder and reader agree on
   the three files. The native process can emit keys in another order.
   [Replay](../../proofs/ThorIndexReplay.lean) permits different response
   bytes even at the same cache key. Each completed record for this request
   and its cold reply must decode to the same source-derived tree. Records
   for other requests need no such premise. The proof uses exact request
   separation even when every bucket collides.
3. [Resolve](../../proofs/ThorIndexResolve.lean) looks up uses in enclosing
   scopes. It distinguishes the field, name node, ordinal within the field,
   annotation and flattened slot. In `pick` the two slices share a field
   and type. Their ordinals are 0 and 1. The integer index is in another
   field at ordinal 0 and slot 2. The result agrees with the independent
   route for the three inputs. The memo lemma concerns answers produced
   from one fixed graph, including missing symbols.
4. [State](../../proofs/ThorIndexState.lean) collects distinct by-value
   captures in encounter order. It reserves the helper under the block,
   prefix and span-derived name, renders through the capture frame, restores
   the previous stack and registers the sequence import. Reusing the
   completed helper preserves the state. The model rejects a request for
   an unfinished body. This path starts with an empty file-local state.
5. [Publish](../../proofs/ThorIndexPublish.lean) treats the generated
   manifest as the set of owned paths. Before changing any file the writer
   records both requested and obsolete names. It drops the obsolete names
   only after cleanup. A mask over paths covers any interruption between
   these operations, including repeated failures with different output
   sets. The next successful publication has the requested contents and
   ownership. Unrequested paths outside the writer's ownership are
   preserved. The prior order could forget a live output on failure.
   `lost_on_early_commit` demonstrates the problem.

**Native checks.** The test submits all six sources to the standalone
parser and to a single worker. Lean reads the twelve replies before JSON
normalization. The [Rust observer](../../rust/examples/index_observer.rs)
uses the production `Source::from_frontend` adapter, resolver and lowerer.
It compares repeated queries and reversed query order, checks lowering
with and without prior queries, and compares the text with project output.
Lean compares observed operand identities, annotations and integer values
with its own resolution. The test also reverses map order deliberately.
The publication regression forces two map write failures, retires another
source during the failures and restores one with changed contents before
retrying. It checks the actual directory and the manifest.

## General indexing results

The following five obligations extend the original twenty-one. They address
different questions about indexing. The machine-readable inventory still
lists open obligations for the full source language.

| Obligation | What Lean checks | Where the proof starts |
| --- | --- | --- |
| `source-admission` | [ThorIndexGeneral](../../proofs/ThorIndexGeneral.lean) derives the modeled output, managed directory contents and read behavior for every input accepted by `admit`. It proves that searching a scope chain agrees with looking up the name in a flattened lexical environment. | A direct return in the file grammar above. Admission checks only source-derived facts, including the recognized declarations, parser round trip, symbol identities and cache representation. |
| `operand-policy` | [ThorIndexProgram](../../proofs/ThorIndexProgram.lean) generates [the Rust policy](../../rust/src/index_policy.rs) for address propagation, capture of unsigned calls, bound order and normalization spelling. An inner key or endpoint stays a value even if the enclosing access needs a writable address. | Rust identifies the base edge, parameter type, call syntax, storage class and enclosing operation. |
| `typed-nesting` | [ThorIndexExpressions](../../proofs/ThorIndexExpressions.lean) proves equal outcomes for arbitrary typed combinations of reads, addresses, reslicing and sequencing. Parallel writes save all destinations and values before committing in order. The proof covers early exits and divergence. | Source and target share the interpretation of leaf operations. The enclosing translation supplies the corresponding views and permissions. |
| `branch-rendering` | [ThorIndexRendering](../../proofs/ThorIndexRendering.lean) proves that the normalized live helper body matches the independent grammar and executes like the typed operation. For a slice read the general body agrees with the optimized emitter. | Concrete capture expressions, storage choice, helper name, locations and mode are inputs. This checks the selected body, including bound definitions and uses. It assumes correct enclosing captures, inactive arms and type witnesses. |
| `storage-limits` | [ThorIndexStorage](../../proofs/ThorIndexStorage.lean) proves checked narrowing for signed and unsigned inputs through 128 bits, exact lengths, read-only propagation, stale-root rejection and UTF-8 byte reads. A failing key retains its own mode and a failing write stops the remaining writes. | The supplied region covers the live extent and the view models the correct backing bytes. Maps, enum keys, pointers and migrated files bypass the signed read route. Native operations on these keys retain their backend contract. |

The two frontend models now build rows for any number of grouped integer
and slice parameters within this grammar. For example, the regression
below chooses the third slice and the second integer. It distinguishes
parameter positions from ordinals inside each group.

```odin
package main
pick :: proc(i, j: int, a, b, c: []int, d: []int) -> int { return c[j] }
main :: proc() {}
```

`ThorIndexGeneral.accepted` relates the stateful model to the direct edit
model for any admitted source. `alternate` also handles a different raw
JSON ordering, given a valid cache history and a matching cold response.
`delivered` follows publication through arbitrary earlier interruptions
under the managed-directory assumptions. None of these three theorems
requires a successful comparison to the output as a premise.

The replay separately checks 20 live helper bodies across ten operations
with local bounds checks enabled and disabled. It rejects 14 mutations,
including reordered, duplicated and missing operands, mixed locations,
a changed checking flag and loss of the address operation. The
[execution regressions](../../tests/test_index_general.py) include a key
read from a temporary array on the left of an assignment, a slice rebound
by an unsigned bound and overlapping writes. A valid unchecked execution
is tested separately from checked out-of-range traps.

### December 16 build measurements

The same Apple Silicon Mac ran the starting release and the tested release
in alternating order. Each pair used identical inputs and independent
temporary cache and output directories. A cold build started with an empty
project cache, followed immediately by the warm build. Both reused the
installed toolchain. Each cell gives median milliseconds. Other validation
ran concurrently, so small timing differences include machine noise.

| Program | Pairs | Cold before → after | Change | Warm before → after | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| `last` | 16 | 155.05 → 155.65 | +0.39% | 153.19 → 154.69 | +0.99% |
| `slice_access` | 16 | 271.67 → 273.91 | +0.83% | 267.17 → 275.07 | +2.96% |
| 96 read helpers | 16 | 193.72 → 193.58 | −0.07% | 177.49 → 168.58 | −5.02% |
| `demo` | 10 | 12,824.75 → 12,930.06 | +0.82% | 1,275.03 → 1,244.47 | −2.40% |

All eight comparisons met the 5% overhead target. Every generated Odin
file in these workloads matched the starting compiler byte for byte.
The two corrected cases are separate regression programs.


## Production boundaries

- The grammar above is restricted. The three original inputs have closed
  model proofs. All six inputs pass the general source admission check.
  The parser, JSON library, native resolver and general Rust control flow
  have no universal refinement proof. Response equality for a future
  external invocation still needs evidence.
- [Project selection](../../rust/src/project.rs) and
  [per-file lowering](../../rust/src/filelowering.rs) supply active files,
  compiler settings, fresh names, module roots and pass order.
  [Lower::render_inner](../../rust/src/lower.rs) must reach this branch
  with the appropriate state. The observer selects the normal support name
  for an empty collection map. Nonempty enclosing frames, other helper
  variants, name collisions, arbitrary closure conversion and other cache
  metadata remain outside this model.
- Publication assumes a fresh or continuously managed destination, stable
  distinct paths, one writer at a time, readable manifests and atomic
  replacement of individual files. No claim is made about a partially
  written package being runnable, recovery of an orphan left by an older
  compiler, durability after power loss, unrelated edits or a competing
  writer. The OS, process transport, Rust and Odin toolchains, runtime
  selection and Odin execution remain trusted. The backend observer tests
  which files actually reach Odin.


## Maintaining the pilot

Use Lean 4.37.0 for the proof and replay steps, as pinned in
[the translation workflow](../../.github/workflows/translation.yml).
The proof check reads the Rust and Odin files from the same checkout.

```sh
python3 tools/build_compiler.py
python3 tools/check_semantics.py --rule index-sequence
python3 tools/test_compiler.py --match '^tests\.test_(translation_index_pilot|index_general)\.'
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
```

After changing `ThorIndexPlan.rust` or `ThorIndexProgram.rust`, run
`python3 tools/check_vet_proof.py --write-index` and review the generated
diff. Rebuild the compiler, update the reviewed cases and rerun the audit.
Generation does not certify a changed plan. The decoder, source
comparison, semantics proof and regression tests are separate gates.
Keep the embedded Rust files and the sequence runtime LF-terminated so the
source theorem checks the same text across checkouts. The excerpt offsets
are character offsets in `access.rs` and `ast.rs`. Review the surrounding
code before updating them.

The [tests](../../tests/test_translation_index_pilot.py) exercise dynamic
reads, a shadowed `len`, extreme `i128` inputs, implicit and explicit modes,
altered guards, wrong length,
same-typed binding swaps, changed tokens, repeated and reversed operands,
stale inputs and concurrent builds. The proof contains additional negative
trace examples for lost cleanup and early exits. See the
[progress log](translation-progress.md) for the tested revision and timings.

**Next proof boundary.** Connect the native parser and Rust implementation
to the restricted operations for arbitrary executions. Extend the source
grammar beyond the direct-return fragment, accounting for surrounding
expressions, helper variants and project selection. Keep native replay and
universal proof results separate.

## Pilot review on Apple Silicon

The original twenty-one pilot inventory entries are obligations scoped to the read path.
The count below is by obligation, since the size of a Lean declaration is
a poor measure of engineering effort.

| Reuse | Entries | What was reused |
| --- | --- | --- |
| Already proved unchanged | 0 new entries | Existing bounds, narrowing, location, capture and evaluation-order results remain registered under their original IDs. |
| Adapted | 2 | `signed-plan` imports the earlier evaluation and heap machines. `signed-files` derives source slots and target images with the independent reader. |
| New | 3 | `signed-emitter`, `signed-serialization` and `signed-composition` connect the generated and handwritten modules, buffer semantics, and modeled delivery. |
| Follow-up | 4 | `signed-input`, `signed-dispatch`, `signed-inverse` and `signed-handoff` join original bytes and observed compiler output. |
| Frontend and caches | 6 | `signed-roles`, `signed-rows`, `signed-gates`, `signed-records`, `signed-arena` and `signed-production` join the two parser paths to dispatch and delivery. |
| Native comparisons and publication | 6 | `signed-external`, `signed-protocol`, `signed-resolver`, `signed-state`, `signed-publication` and `signed-raw-equivalence` cover the restricted model and native checks described above. |

The highest-cost shared work is the representation of production code,
stateful rendering and the byte boundary. The rule-specific work is the
saved slice, signed bound and two checks. These were developed together,
so there is no independent engineering-time measurement for either.
Measure those times separately on a second rule before extrapolating.
An early return through `defer` would test a different kind of control
transfer. It remains outside this indexing pilot.

The first design embedded a generated Rust expression with `include!`.
The existing case inventory reviews complete modules, so the final design
uses a standalone module and named fields. Verifying all of the existing
Rust dispatcher directly would require the resolver, type classification,
mutable emitter state and its early exits. The restricted interpreter now covers the
earlier gates as well as the final predicate. The general derivation of those
facts is still open.

### Original build measurements

The comparison uses the same local compiler checkout, SDK, ordinary
`build` command and target on macOS ARM64. The reference binary was
saved immediately before the implementation change. Each pair alternated
which compiler ran first. Cold starts with an empty project cache and output
directory. Warm repeats the command with both retained. Shared SDK and OS
caches were left in place. Timings include the Odin backend. The numbers
in parentheses are observed minima and maxima, in milliseconds.

| Program | Cache | Before, median (range) | After, median (range) | Change | Peak RSS before / after, MiB |
| --- | --- | ---: | ---: | ---: | ---: |
| `last` | Cold | 154.15 (150.50–170.85) | 155.77 (151.50–164.18) | +1.05% | 160.1 / 158.2 |
| `last` | Warm | 152.20 (147.31–160.93) | 153.78 (147.06–176.84) | +1.04% | 158.7 / 159.0 |
| `slice_access` | Cold | 268.51 (257.72–283.05) | 268.62 (259.51–328.71) | +0.04% | 311.3 / 311.2 |
| `slice_access` | Warm | 262.99 (251.96–273.32) | 261.32 (251.10–277.62) | −0.64% | 311.3 / 313.5 |
| 96 procedures | Cold | 177.91 (173.33–181.60) | 175.77 (172.68–185.94) | −1.20% | 195.4 / 195.5 |
| 96 procedures | Warm | 162.00 (158.55–168.27) | 159.43 (156.51–167.29) | −1.59% | 194.7 / 195.2 |
| `demo` | Cold | 12,333.68 (12,089.27–12,843.27) | 12,078.51 (11,960.22–12,254.15) | −2.07% | 593.5 / 593.0 |
| `demo` | Warm | 1,197.49 (1,131.19–1,213.13) | 1,145.84 (1,103.89–1,222.82) | −4.31% | 590.6 / 591.9 |

There were 12 pairs per cache condition for each of the first three
programs and six for `demo`. Each synthetic procedure returned
`xs[i] + xs[-1]`. All eight median comparisons met the 5% target.
These ranges overlap, so the measurements give little reason to infer
a lasting speedup. All relative Odin output paths and their contents
matched across the 168 builds. Peak RSS is the largest observation of
two additional runs per cell reported by macOS `/usr/bin/time -l`.
The native compiler grew from 15,498,096 to 15,498,240 bytes (+144).
No compiler or vet search budget changed.

The release binaries had SHA-256 digests
`c71fe484235282550b27c14f440c4e8334800f4c54140c03029609dae1b41a29`
and `d694e7967dba3e7b52bfbd28b1c367219c4230cac3a3b415e966faaee0f2ca7c`.
The local validation directory preserves the timings, output digests,
compiler logs, tool versions and test results.

### Original proof cost

The workflow's proof command took 114.87 s locally with Lean 4.37.0.
It audited 25,281 declarations including 10,966 theorems across the
repository and checked the generated artifacts. A separate run with
`--compiler` took 256.86 s and also passed all 405 compiler comparisons.
Both ran alongside compiler tests. Neither is part of ordinary builds.
Lean 4.36.0 exceeded the
existing 180 s per-file limit on `ThorIndexBytes.lean`. The same module
checked in 12.25 s with Lean 4.37.0, using precompiled dependencies.
These are local measurements of the workflow commands. No hosted job
or Windows run is included.

