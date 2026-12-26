# Core 8.13b · Composition of resolved programs

[Roadmap](translation-core.md#813--whole-language-composition) ·
[Checkpoint](translation-progress.md) ·
[Lean cases](../../tests/translation_composite.lean) ·
[Native and generated tests](../../tests/test_translation_composite.py)

[Reading the B12 result](translation-813.md#reading-the-b12-result) describes
the later proof from file images. This page records the earlier boundary
that starts with a resolved program.

## The guarantee

For any finite nesting of the operations in this model, choosing the
source configuration and resolved program determines whether translation
succeeds. On success the translated image has the same public call
interface, permitted inputs and observations as the source. The result
holds at every loop and call depth. In particular, it covers programs that
never finish. The proof places no fixed bound on these depths.

The source here is a list of resolved files and a direct entry call. A
file supplies a conditional declaration tree. Each declaration supplies a
key, location, contextual uses, staging plan and a function that constructs
a typed procedure from the staged values. The target is a compiled
instruction graph and an entry plan. The theorem does **not** take a
Rust parse tree, successful compiler execution or comparison of two runs
as proof of correctness.

* [`valid`, `correct` and `rejection`](../../proofs/ThorCompositeBehavior.lean)
  instantiate the shared behavior contract. Validity requires successful
  source selection, distinct selected keys, reviewed uses, available
  staged results or legal residuals, and an accepted entry. The output
  checker resolves the emitted routine and checks prepared moves. The
  source checks names, omitted arguments and metadata. An invalid entry
  cannot become valid through a cache hit.
* [`whole`](../../proofs/ThorCompositeEvidence.lean) chooses **one**
  image before quantifying over all modeled cache histories and starting
  reconstruction pools. The ordered job list, each materialized value and
  the addresses allocated to repeated results are observable. Equal
  values at different positions cannot justify reusing a backing range.
* [`allLevels` and `nested`](../../proofs/ThorCompositeMachine.lean)
  allow an operand to run another program. At each level the entire
  procedure graph can recurse or invoke runtime callbacks. A deeper
  observation can advance a suspended inner operation. An operation that
  already settled keeps the same result and state. Target and source
  have identical event and storage prefixes even at suspended depths.
  The [history law](../../proofs/ThorInvokeHistory.lean) turns this into
  agreement on completion, traps and divergence.

## What crosses each interface

The following groups cover the 30 requirements assigned to 8.13b in
[the ledger](../../tools/translation_assumptions.py). The last column
records where a production instance still has to supply information.

| Requirements | Established within the model | Remaining production input |
| --- | --- | --- |
| `intent.behavior`, `dispatch.all` | [Selection](../../proofs/ThorCompositeSelection.lean) preserves ordered occurrences, checks dialect and procedure roles and rejects any supplied use with an unreviewed plan. [Assembly](../../proofs/ThorCompositeAssembly.lean) commutes with selection, staging and lowering. | Exhaustive extraction of uses and construction of the corresponding bodies from the same source. A rule receipt alone does not give its meaning. |
| `binding.names`, `binding.calls`, `binding.callbacks`, `dispatch.calls` | [Project ports](../../proofs/ThorCompositeProject.lean) agree on admission, registry and installed specializations. Runtime calls use live arguments and storage. Calls in procedure bodies may be indirect. | Resolved requests, candidate sets, signatures, callback identity and capture metadata. Imported ports run the scalar project engine. |
| `types.layout`, `types.storage`, `runtime.ownership`, `dispatch.places` | [Storage](../../proofs/ThorCompositeStorage.lean) constructs an injective root map and heap image. It checks generation order, live rights and store sizes before replaying overlapping writes. A dead newest generation cannot fall through to an old one. | The actual layout and generation tickets, including all retired slots. Supplied storage metadata must describe the native allocations. |
| `static.local`, `dispatch.local`, `types.values`, `dispatch.scalar` | [The declaration client](../../proofs/ThorCompositeClients.lean) derives expression links from the actual lowered graph, with canonical typed operations. It passes the result through an arbitrary region and pending cleanups. | Source boundaries, admitted bindings and access facts, initializer checks, operand decoding and runtime binding environment. This is a separate local theorem. |
| `dispatch.expressions`, `dispatch.flow` | Expressions and control flow run inside both recursive engines. A suspended observation leaves pending defers intact. A settled failure releases captures in reverse order. | The statement builder, expression choices and the original, correctly ordered cleanup registrations. |
| `static.effects`, `static.contracts` | A demanded project job with an invalid permission graph is rejected. Every registered target in an admitted port has the checked contract, promotion choice and reviewed exits. | Complete effects, paths, contracts and shape data for real procedures. The arbitrary resolved outer graph does not derive these facts by parsing its body. |
| `host.demand`, `host.execution`, `host.material` | [Phase replay](../../proofs/ThorCompositeStage.lean) derives permission preflight and the cache invariant. Bad candidates, bypasses and eviction preserve the source answer. Reconstruction threads the pool in request order. | Plans, readiness, resource choices and key meanings for the given workspace. A history is a sequence of modeled reads and commits for that environment. A changed input must affect the key or the environment. |
| `runtime.format`, `runtime.numeric`, `runtime.collections`, `runtime.libraries`, `workers.schedule`, `workers.shared` | [Helper instructions](translation-helpers.md) run as operands in the same graph as calls, stores and printed expressions. The earlier arithmetic, allocation and completed schedule laws apply. | Library meanings, native representations, callback independence, scratch isolation, allocator behavior and worker completion under the helper contracts. |
| `printing.text`, `printing.names`, `printing.origins` | [Token recovery](../../proofs/ThorCompositePrint.lean), selected byte substitution, file and name checks, and strict delivery below. | Actual emission plans, symbol inputs and the mapping from source operations to required marked regions. |

## Two different checks on emitted Odin

[Publication](../../proofs/ThorCompositePublication.lean) permits replacing
any subset of modeled printed instructions with independently parsed Odin
fragments. It checks every offered fragment, including duplicate and
unexecuted entries. A missing entry leaves the modeled instruction in
place. The separate `located` theorem checks the file, byte interval,
retained origins and symbol view given the earlier print checks.

[Strict delivery](../../proofs/ThorCompositeDelivery.lean) instead uses a
finite sequence of required regions. Each position identifies a directory,
file, byte range, source origin, cleanup order and expression. The checker
enumerates **all** output marks of the designated kind. It rejects repeated
file names within a directory, empty or overlapping regions, omissions,
extras, swaps, parse failures and altered operands or cleanup order.
The source program references only positions within this sequence.
The corresponding target instruction receives an integer position and
executes the recovered bytes. There is no fallback to the expression tree.
The proof composes this engine with helpers, project ports, stores and
arbitrarily nested calls. It proves equality of histories for every graph
over those operations, conditional on the file check.

The two theorems have different inputs. Strict delivery covers the
supported `defer delete(...)` and `return` fragment syntax. It does not
yet derive the required positions from every resolved body, serialize
every instruction or check unmarked Odin as a complete executable program.

## What would close the full criterion

1. Construct the occurrence list, procedure bodies, permission graph and
   staging plan together from the same parsed input. Show that erasing
   these derivations gives the intended source meaning for each rule.
2. Derive frame layouts, ownership tickets, library adapters and callback
   effects from those bodies. Connect the local theorem at every binding
   site and preserve the evidence as each activation mutates storage.
3. Generate the required slot sequence from the selected bodies. Connect
   the whole-image and strict-file theorems for that same program, extending
   the decoder beyond the current return fragments. Establish the file,
   name and origin checks for actual delivered output.

These are still composition obligations. Availability for **all** valid
requests, actual cache histories and native delivery belong to 8.13c.
The independent implementation and dependency audit belongs to 8.13d.
No universal theorem or production rule promotion follows from the number
of checked models or examples.

## Reproduce

```sh
python3 tools/build_compiler.py
python3 -m unittest tests.test_translation_composite
python3 -m unittest tests.test_translation_composition.Composition.test_dormant_support
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/check_semantics.py
python3 tools/translation_gate.py check
```

The generated tests vary the two observation indices independently and
compare both engines against explicit expected states. Native tests
compare emitted code with and without caching and verify observable
results on two versions of a multi-file program in all three build modes.
The dependency tests remove one required theorem at a time. Detecting
missing dependencies protects against accidental proof weakening.
