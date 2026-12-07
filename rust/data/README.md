# Reviewed allocation-free I/O snapshot

`noalloc-io-sdk.json` pins the source assumptions used by the maintained Rust
allocation checker. The Python compiler is frozen separately; new reviews and
proof fixes belong in Rust. The snapshot describes Odin SDK
revision `8169255b97b85d6a08691d99764f51fb01f92b5a` and Thor's basic/format bridge.

This is not an allowlist of allocation-free procedures. The checker only uses
summaries for individually reviewed operations and proven stream targets/modes.
All other calls still undergo the ordinary effect analysis. A familiar name in
a collection override does not inherit a summary.

Before changing fingerprints, inspect every changed execution and explicit
failure path covered by a summary. In particular, review native standard-file
backends, buffer initialization/read/write/flush, `fmt`'s temporary storage,
its width/precision/argument-count checks, reflective formatting, formatter
registration, and `basic.print`'s owned-number conversion path. Add regression
coverage for changed effects before updating the snapshot. Do not automatically
refresh hashes to make a rejected SDK pass.

The full non-test `base`/`core` source tree is hashed without loading its syntax,
including added files that could introduce initialization hooks. Actual loaded
source overlays participate too. Hashes are checked once per I/O proof; projects
without allocation contracts do not read this data. The program graph separately
rejects mutable user-formatter registries and replacement or escape of native
standard-file callback metadata.

Reviewed native boundaries currently cover macOS and Linux. Windows remains
unreviewed and receives a proof error. This pass changes no emitted I/O code,
procedure signature, allocator, or application runtime policy. See
[the contract documentation](../../docs/no-alloc.md#input-and-output).

## Instruction leaves

`noalloc-instructions.json` is a finite exact-link catalog generated offline by
`tools/generate_no_alloc_instruction_catalog.py`. It records resolved LLVM
memory properties and the SDK files containing each declaration. Native
CPU/math/argument-memory operations are eligible only after excluding explicit
side-effect intrinsics. Memory properties alone are insufficient for TLS,
coroutines, managed runtimes or instrumentation; these are excluded. Entries
also require the complete pinned SDK fingerprint at use time. Ordinary wrapper
bodies, argument producers, callbacks and cleanup operations remain checked.
Catalog generation is not part of compilation, installation, or a normal test
run. Its generator records the LLVM version and source hash for review.

## Checked project startup and output

`memory-startup.json` binds the standard-package startup assumptions of
`thor vet` to the Odin 8169255 and 537fac5 SDKs and the bundled Thor
runtime sources. The reviewed native target families are Darwin and Linux on
amd64 and arm64. The package sets are the union of the source directories in
Odin's dependency exports for a Thor executable importing `thor:basic` on
those targets, including the built-in package sources. The exports contained
no additional loaded assets. An independent call contract is required for each
operation. Importing thread types, for example, grants no contract to start a
thread.

The startup contract covers the default allocator, runtime arguments and their
finalization, standard file handles, temporary arena cleanup, page-size
initialization and the SDK and Thor big-number registrations. The I/O contracts
use the original standard handles and formatter registry. Application changes
to that state, unknown initializers, unmodeled callbacks, SDK overlays, custom
defines, and unsupported targets prevent a conclusive verdict.

Before updating these hashes, regenerate dependency exports, review any new
or changed initialization/finalization and I/O paths and rerun the positive and
negative contract tests. Each directory digest hashes sorted source filenames
followed by a NUL and the binary SHA-256 of the file with CRLF normalized.
The inventory includes Odin, Thor and assembly sources with extensions
`.odin`, `.thor`, `.s` and `.asm`. Added, renamed and removed files affect
the digest. System calls and the host ABI are trusted under their documented
contracts.
