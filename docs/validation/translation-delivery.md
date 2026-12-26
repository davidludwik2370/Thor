# Core 8.12g · Physical inputs, caches and Odin handoff

[Roadmap](translation-core.md#812--production-correspondence) ·
[Production requirements](translation-correspondence.md) ·
[Executable Lean cases](../../tests/translation_delivery.lean) ·
[Native comparisons](../../tests/test_translation_delivery.py)

A generic `#run` that doubles 6 must still return 12 if a cached request
for 5 occupies the slot for 6. A package that prints 4 must still print
4 after a rebuild. If an unexpected Odin initializer in the output
directory could change that answer, Thor now stops before launching
the backend and identifies the file. It leaves the extra file in place.

## What the proof says

[ThorShipBoundary](../../proofs/ThorShipBoundary.lean) starts with a
normalized invocation, physical observations, a producer of rendered
fragments and a prior publication state. `cold` proves equivalence to
fresh evaluation of the same producer. `delivered` relates the published
files to the [8.12f reader](translation-serialization.md) and the selected
native command. `enters` checks the executable and the selected environment
observations for a cache hit or recomputation. These results are quantified
over histories. The finite examples exercise the implementation and are
not premises of the theorems.

| Production requirement | Checked relationship | Native evidence |
| --- | --- | --- |
| `selection.request` | [Request](../../proofs/ThorShipInput.lean) derives ordinary host or explicit OS/architecture, test mode and overlay policy. [Collection lookup](../../proofs/ThorShipRecords.lean) proves reverse search agrees with final insertion. | [CLI](../../rust/src/cli.rs) rejects repeated target flags. Repeated collection names resolve consistently for the entry and imports. Tests reverse the bindings. |
| `selection.files` | Directory binding, enumeration and reads give exactly the selected entries. Duplicate keys fail. Overlay replacement precedes header traversal. A successful walk includes precisely the reachable packages. A checked [initialization schedule](../../proofs/ThorShipSupport.lean) includes each package once, after its dependencies. | Native tests cover an unsaved replacement, a missing resource, timestamp-preserving edits and a dependency reached twice. |
| `selection.sdk` | The support projection filters test files. In the tab-policy view the original Odin bytes start immediately after the directive. Ordinary views preserve the bytes from offset zero. | [Runtime views](../../rust/src/runtimeview.rs) compare materialized package membership, links and copies. The observer reads a real runtime package at launch. The SDK suites exercise native files, mirrors, overlays and maps. |
| `cache.front` | A parser packet must have the right request and decoder result. A restored snapshot followed by a successful frontend load gets the same binding answers as a cold batch. Cache layers use distinct keys. | Parser, resolver, permission, lifetime and SDK reuse suites. |
| `cache.host` | [Adaptive reads](../../proofs/ThorShipReads.lean) record answers, including missing files, bindings, directory contents, tools and environment. Replaying equal answers preserves both the result and subsequent reads. An I/O failure does not count as an observed absence. | [Input tracking](../../rust/src/evaluationinputs.rs) keeps stronger observations across repeated reads. [Identity reuse](../../rust/src/evaluationcachekey.rs) distinguishes the Thor installation as well as Odin. |
| `cache.storage` | [Store histories](../../proofs/ThorShipStore.lean) cover complete and incomplete writes, eviction, interruption, clearing and displacement. Success implies origin in a completed computation at the requested key. The namespace, key and payload can be separated unambiguously before hashing. | [Record validation](../../rust/src/evaluationcache.rs) binds all three fields. Metadata in the previous format misses. Portable evaluation results retain their format. Tests include displaced, relabeled, truncated and legacy packets. |
| `delivery.outputs` | [Publication](../../proofs/ThorShipPublish.lean) preserves all requested bytes under unique output names. With a complete observed listing, a passing check excludes any extra source in scope. An interrupted managed history can be retried. Unowned extras survive and fail the check. | [Directory checks](../../rust/src/delivery.rs) inspect the package after obsolete entries retire. A nonblocking Unix reservation covers publication and handoff. Native tests check failure, retry, hard links, competing publishers and preservation of unrelated files. |
| `delivery.handoff` | [Routing](../../proofs/ThorShipPlan.lean) derives the Rust verb and output policy. [Command formation](../../proofs/ThorShipCall.lean) preserves ordered arguments, effective flags, environment overrides and retry behavior. Transpile has no backend call. | The observer records manifest, generated files, maps, runtime bytes, arguments and environment immediately before invoking real Odin. Debug program identity is added after linking. Mutating the target, arguments or routing table must fail comparison. |

## Assumptions and remaining work

The read model takes a stable world for one invocation. It assumes regular
files, a complete listing for inspected packages, stable path bindings,
atomic replacement and cooperating writers on Unix. Interruption is between
filesystem operations. Power loss, independently modified files during
handoff and Windows sharing semantics fall outside this result. A directory
reservation is per destination. Use distinct `--output-dir` values for
simultaneous builds of the same project.

The producer must obtain **every** relevant input through the modeled
reads or the request identity. An arbitrary omitted read cannot be
recovered by a cache proof. The history starts with an empty or justified
store. Checksums assume distinct relevant inputs have distinct digests.
They detect accidental corruption and do not prove the origin of arbitrary
externally supplied records.

The model starts after argument normalization and uses a finite set of
available roots. It checks ordinary OS/architecture targets, selected
environment keys, effective flags, support views and proposed dependency
orders. Proving the native launcher, every filesystem and SDK adapter,
per-file policy, collection and mirror construction, the full cache key
builders, lowerer, map/manifest encoding and all backend invocation paths
produce those inputs remains open. The schedule check establishes package
dependency order. Tie breaking and the order of individual initializers
inside Odin remain with the backend. The generated Rust table is checked
byte for byte. Rust compilation and the operating system remain trusted.

These results discharge no additional universal translation obligations
by themselves. [8.12h](translation-driver.md) carries these assumptions into
the driver proof. Directory checks cover packages. For a single file
opened with `-file`, the entry itself is the input. Sibling sources are
outside its scope. Imported packages still require an exact listing.

## Recheck locally

```sh
python3 tools/build_compiler.py
python3 tools/test_compiler.py --match '^tests\.test_translation_delivery\.'
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/translation_gate.py check
```

Use `python3 tools/check_vet_proof.py --write-delivery` to regenerate
[the Rust routing functions](../../rust/src/delivery_plan.rs) after
changing the Lean plan. The release checks include the delivery suite.
