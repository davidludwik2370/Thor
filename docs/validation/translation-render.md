# Core 8.12e · Choosing and executing transformations

[Roadmap](translation-core.md#812--production-correspondence) ·
[Requirements](translation-correspondence.md) ·
[Kernel examples](../../tests/translation_render.lean) ·
[Production tests](../../tests/test_translation_render.py)

## What ordinary builds use

[ThorRenderPlan](../../proofs/ThorRenderPlan.lean) lists the 28 early and
29 typed probes in [Lower::render_inner](../../rust/src/lower.rs). A probe
is a chance to apply a transformation. For example, a call can need default
arguments, spread extrema, a checked callback or a formatting diagnostic.
Eligibility alone does not select a winner. Each block can decline, return
code (including an empty replacement), or report an error.

The plan compiles each row into ordered short-circuit tests on the syntax
tag, operator, dialect and whether the destination needs an ordinary Odin
type diagnostic. The last test is available only after all early probes
decline. The [generated Rust](../../rust/src/render_plan.rs) expands those
tests around labelled blocks in the existing function. This introduces no
interpreter, allocation of a dispatch table or extra build flag. Regenerate
it with `python3 tools/check_vet_proof.py --write-render`.

The `installed` theorem checks the entire generated file against the Lean
printer. The review also checks the phase operands and the order and identity
of all blocks at the use site. The Rust syntax inventory parses the contents
of each block, including nested expressions and early exits. An opaque block
or an unclassified label fails review.

## The precise guarantee

* [ThorRenderSteps](../../proofs/ThorRenderSteps.lean) interprets the
  compiled guards and relates them to filtering the source rows. It proves
  equality of both the result and the final state for arbitrary handlers,
  including stateful declines. Only a fully declined prefix can reach the
  next probe. Either kind of terminal result skips the suffix. The same
  statement holds at every finite nesting depth, even on re-entry with
  changed state and when the ordinary fallback renders children. The depth
  boundary is supplied explicitly. This does not prove termination.
* [ThorRenderBoundary](../../proofs/ThorRenderBoundary.lean) ties those
  decisions to each indexed occurrence in an active file with a successful
  8.12d derivation and local scan. Both sides receive the same ordered
  specialization results. Given the same implementation of the dynamic
  blocks at this interface, compiling and executing the resulting modeled
  expressions preserves both the compiler state and the runtime observation.
  The checker distinguishes missing evidence from a mandatory diagnostic.
  Separate results show when the scalar path is independent of the general
  renderer and when it must delegate with the original inputs.
* [ThorRenderBindings](../../proofs/ThorRenderBindings.lean) derives
  mixed-result origins including skipped positions, preserves capture
  order for multiple owners of one argument and proves reverse restoration
  for any prior map. Planning failure leaves the map alone. In Rust,
  validation now finishes before the first capture is installed and a
  failed plan clears its in-progress flag. Previously a retry could see
  stale captures or skip planning.
* [ThorRenderExecution](../../proofs/ThorRenderExecution.lean) composes
  modeled calls, checked operands, helpers and scoped releases. Each step
  receives the preceding world and result, a branch evaluates only its
  selected continuation, and cleanup runs in reverse order on normal and
  early exits. A suspended or divergent prefix keeps its world. This
  specialization also preserves typed destination capture, conversion
  and assignment, and connects the same completed worker history to
  ordered results and disjoint state updates.
* [ThorRenderHost](../../proofs/ThorRenderHost.lean) connects project
  admission and helper replay to an ordered stream of materializations.
  An error or pending computation ends the prefix. Residual calls need no
  value. Each constructor uses the current pool, even for a repeated site.
  Reads reconstruct the frozen value and the allocated blocks stay
  disjoint across any intervening appended blocks. The expanded stream is
  a model of repeated uses. It does not predict how often runtime control
  flow will reach a particular use.

## Remaining production work

These are the sixteen 8.12e requirements. Each row distinguishes the model
result from what still needs a native implementation argument. The earlier
437 scoped results and 189 open obligations retain their original status.

| Requirement | Evidence used here | Remaining boundary |
| --- | --- | --- |
| `dispatch.scalar` | Closed pilot and exact fallback arguments | Driver and filesystem preconditions outside that pilot |
| `dispatch.local` | Slot mapping, atomic capture and restoration | Discovering the correct allocator through every native alias and result path |
| `dispatch.expressions` | Generated gates, ordered value passing and lazy branch selection | Concrete conversions, overloaded operator choice and every handler body |
| `dispatch.places` | Checked assignment with helper operands, including failed writes | Building the right address representation from arbitrary Rust syntax |
| `dispatch.flow` | Prior loop histories, selected continuations and cleanup stacks | Recovering all native jumps and deferred actions from emitted control flow |
| `dispatch.calls` | Call histories in the current world with prior argument and frame semantics | All Rust candidate, callback, default and specialization worklists |
| `host.demand` | Ordered demand and project preparation | Completeness of native request discovery and resource snapshots |
| `host.execution` | Modeled attempts, readiness, refusal, interruption and cache replay | Actual subprocess, deadlines and host effects |
| `host.material` | Valid snapshots, reconstruction, repeated ownership and prefix failure | Native serialization and matching every dynamic use to a request |
| `runtime.collections` | Collection loop instructions and nested operands | All generated container layouts, key policies and failure paths |
| `runtime.format` | Ordered fields and buffer instructions | The full native formatter and exact encodings for all conversions |
| `runtime.numeric` | Integer and rational operations and faults | Representation, rounding, allocation and native numeric routines |
| `runtime.libraries` | Helper instruction linkage in earlier composed programs | Every bundled library implementation and generated specialization |
| `runtime.ownership` | Ordered allocator capture, unwind and fresh backing | Concrete promotion, traversal, relocation and allocator behavior |
| `workers.schedule` | Job uniqueness and output order in a completed schedule | Mapping actual thread creation, fallback and join behavior to that schedule |
| `workers.shared` | Updates to injectively assigned slots on that same schedule | Deriving separation from arbitrary native callbacks and proving synchronization |

In particular, the native handler that decides what to do **inside** a
matched block could still produce the wrong operation. Generating the gates
and proving the interpreter does not discharge that premise. The Rust
compiler, its macro expansion semantics and the Odin toolchain remain
trusted. The next serialization step must preserve this boundary and link
the selected instructions to the emitted Odin. Full production correspondence
and the whole-language theorem remain open.

## Regression checks

The release suite compiles the generated macros in a separate Rust harness
and compares their traces with Lean for every current syntax tag, one
unknown tag, eight operators or control spellings, both dialects and both
protection states. It separately stops each of the 57 probes once with
success and once with failure. Mutations invert protection, remove the
dialect guard, substitute a different call rule and duplicate an interval
probe. Other checks exercise nested re-entry, repeated captures, reversed
undo order, materialization, failed prefixes and malformed dispatch blocks.

Ordinary compiler fixtures use checked builds, disabled assertions and
unchecked release flags. Their verdicts come from output comparisons and
explicit failures. A Rust unit test also retries the same failed declaration
on the same renderer with an existing outer capture.

## Rechecking locally

Run from the repository root with the pinned Lean version, Rust and Odin.

```sh
python3 tools/build_compiler.py
cargo test --release --locked --offline --manifest-path rust/Cargo.toml --lib
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/test_compiler.py --match '^tests\.test_translation_render\.'
python3 tools/translation_scope.py
python3 tools/translation_gate.py check
```

Changing the plan requires reviewing both the generated file and the
mapping between labels and language rules. The witness inventory tracks
the contents of the blocks separately from their source coordinates.
