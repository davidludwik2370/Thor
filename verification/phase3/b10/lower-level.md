# Lower-level route to the Step B handoff

[Tracker](../step-b-progress.md) · [Previous trial](extraction.md) · [User guarantee](../audit/UserGuarantee.lean)

**Conclusion.** Keep the lower-level checks for individual transformations.
They cut out much Rust frontend work for those checks. This route does
not close strict B10.2 or B10.3. [Decision and next options](#5-decision).

Time box on this Mac, 2026-12-26, 02:53 to 06:53 UTC at most.
Test the same Rust parser and vet code against a lower-level model and
then an effectful path. Distinguish source identity, loading, symbolic
execution and proof. Preserve the strict theorem and its assumptions.

## 1. Model selection

* Start with the actual LLVM bitcode passed to the Rust linker when
  available. The normal release profile uses ThinLTO and one codegen
  unit. This avoids translating Rust syntax and lifetimes again.
* Exercise that code with [SAW](https://saw.galois.com/intro/IntroToSAW.html).
  Its LLVM simulator can check postconditions, including over symbolic
  arguments. A solver result here is separate from the Lean kernel.
  A loop over symbolic input can require additional proof machinery.
* Compare the required operations against the [Vellvm release](https://github.com/vellvm/vellvm/releases/tag/3.0.20260707)
  as a second, mechanized semantics. This is a source inspection, not
  a Rocq build. [Lean LLVM](https://github.com/GaloisInc/lean-llvm)
  provides bindings. Those alone do not give execution rules.
* The local configuration used macOS arm64, stable rustc 1.89.0 (29483883e),
  LLVM 20.1.7, LLVM utilities 20.1.8, [SAW 1.6](https://github.com/GaloisInc/saw-script/releases/tag/v1.6)
  (68eed5f, arm64 macOS release with solvers). The downloaded archive
  matched its published SHA-256. No project data was uploaded.

## 2. What the normal release produced

[All 380 inputs](../../part_c/review.json) matched before and after the
trial. With an empty disposable Cargo target directory and offline
dependency resolution, the [usual release build](../../../tools/build_compiler.py)
finished in 4m34s. Version output was Thor 0.41.12. The sole object in
the Thor library archive was LLVM bitcode. LLVM's verifier accepted it.
That check concerns the structure of the IR, not program behavior.

I replayed the two rustc jobs from Cargo's verbose output with separate
output directories. Adding `--emit=llvm-bc` changed the build-script
binary. I therefore tested retaining intermediates with `-C save-temps`.
The latter reproduced the ordinary script binary exactly. For the Thor
executable all 17 Mach-O sections, including machine code, matched.
Of 15,665,440 bytes, the 48 differences were within the build UUID and
the code signature. Binary identity remains a separate obligation.
The archive, ThinLTO input and final LLVM unit are different artifacts.
I repeated the main checks on the optimized unit instead of assuming
their equivalence. A comparison on one machine supplies no theorem
about other recipes or supported kits.

## 3. What smaller checks established

**Scalar parser and emitter.** The [Rust routines](../../../rust/src/scalar.rs)
that failed extraction last time all have bodies here. LLVM extraction
included direct callees. I restored referenced constant initializers from
the original module, including nested constants. The proof inputs are
derived modules. This operation, the supporting library rules and the
test wrappers have no verified connection to the entire executable.

* Checked both package forms, slice pointers and lengths, malformed
  and truncated inputs, and a one-step parse. One symbolic check
  covered byte counts below eight in an eight-byte buffer, with any
  bytes and either library flag. An incorrect field length failed.
* Before link-time optimization the first growing vector needed the
  Rust allocator interface. An explicit successful allocation model
  allowed a trial. After optimization the same route used standard
  allocation calls that the simulator handled. No result covers
  arbitrary allocation failures, exhaustion or timing.
* For `package main` with one scalar function and an empty `main`,
  compared the generated length and **every output byte** against
  a separately specified result. The source contains `y :> d op x`
  and returns `y` implicitly. The expected Odin contains `y := d op x`
  and `return y`. One symbolic check covers the ten ASCII decimal
  digits and the three operators `+`, `-` and `*` in this template.
  Replacing `proc` in the emitter data with `proX` failed. Fixing the
  expected operator to multiplication also failed, with `0 + x` as
  a counterexample. This exercises one shape, not arbitrary loops.
* Independently, the unmodified release built all 30 forms in each of
  three modes (normal, `-disable-assert`, and `-disable-assert
  -no-bounds-check -o:speed`). The 90 generated files matched the
  expected bytes. Each executable exited successfully. The empty
  entry checks launch only. It does not call the arithmetic function.

**Vet.** [The flag predicate](../../../rust/src/memory_verdict.rs#L324)
was inlined into `analyze`. I extracted the region from its length
switch through both exits and retained its 19 constants and metadata.
The wrapper takes the already-loaded pointer and length and maps the
two exits to true and false. The wrapper and the cut points are reviewed
manually. They are not an automatic proof of the whole caller.

The default symbolic `memcmp` disagreed with the native region for
the three bytes `[45, 8, 3]`. The tested [Crucible implementation](https://github.com/GaloisInc/crucible/blob/c4ef4ff10807d414f39b7cd5046f76907340fce3/crucible-llvm/src/Lang/Crucible/LLVM/MemModel/Strings.hs#L1294-L1310)
continues unless it recognizes a definite mismatch at that byte.
The resulting symbolic term in this trial depended on length alone.
I treated that run as unusable. With an explicit loop comparing unsigned
bytes, the symbolic check agreed with a separate literal and prefix
specification. The same comparator was used to double-check the scalar
output trial. The byte model is an explicit condition of the results.

The vet check used 19 symbolic bytes and a symbolic nonnegative length
below 2⁶³. It also checked lengths 0–18 separately with short buffers
(one spare byte for length zero). Only the first 19 bytes can affect
the predicate. It does not establish that the caller has a valid buffer.
The native and modelled regions agreed with the reference on 1,454
distinct cases. Altering the excluded `-define:ODIN_` prefix yielded
five native mismatches and failed the symbolic check.

In the actual CLI, `vet -debug` reported safe on an empty entry point,
`-no-bounds-check` reported undetermined and the option parser rejected
`-o:speed` before vet reached the predicate. The result concerns one
classifier, not a proof of a memory-safety verdict.

## 4. Where whole-program coverage stopped

| Trial | Result |
| --- | --- |
| Load the 67 final LLVM units individually | 65 loaded. The two that failed were `thor_compiler` and `std`. This fraction measures reader acceptance only. |
| Load the Thor library, ThinLTO input and optimized unit | All three failed while reading an atomic exchange of a pointer. The library archive contained six such instructions. |
| Link the 67 units for inspection | LLVM checked the combined bitcode. The simulator stopped at the same class of operation in the standard library. This diagnostic link is separate from the native linker. |
| Run the build script's `main` | Simulation stopped on an LLVM poison value, both for its entry unit and with all seven script units linked. No inference about a fault in a real run. |
| Run the binary's Rust `main` | The entry unit alone lacked `Session::from_env`. Retaining that function and its dependencies from the combined module produced a 475-function test. Its simulator stopped on a poison value before proving the environment behavior. |

The [Vellvm denotation](https://github.com/vellvm/vellvm/blob/3.0.20260707/src/rocq/Semantics/Denotation.v#L288-L294)
raises an unimplemented-operation error on vector shuffles. Its
[atomic rules](https://github.com/vellvm/vellvm/blob/3.0.20260707/src/rocq/Semantics/Denotation.v#L578-L585)
leave a full concurrency model open and give fences no effect. I counted
2,325 shuffle instructions and 1,643 fences in the final Thor unit,
including 22 shuffles in `memory_verdict::analyze` itself. The counts
describe emitted code. They cannot establish which paths will execute.
The source review alone was enough to rule out using this release as
a complete unchanged model. No Rocq theorem or counterexample about
Thor is claimed.

## 5. Decision

**Use the smaller checks for regression testing. Stop pursuing this
combination of tools as a shortcut to strict B.** The useful saving
is getting past Rust syntax, lifetime annotations and nested borrows.
The remaining work moves to input selection, the actual artifact,
machine operations, dependencies and the host. Even a perfect account
of an existing binary would leave the duty to show that building the
selected revision works for all required recipes. Dropping failed jobs
or trusting successful translation would weaken the user guarantee.

1. Reuse the existing [handoff](ProofHandoff.lean#L88) and [Odin
   obligations](extraction.md#4-minimum-odin-contract). The same fixed
   external meanings must be used by the premises and conclusion.
2. For a low-cost path, check self-contained changes against the release
   representation as appropriate. Keep the exact target, supported inputs,
   replaced primitives and negative controls beside each result.
   The 30-input check is a useful example of this scope.
3. Reopen the full path only with evidence for the unsupported operations,
   full artifact correspondence and general execution (including errors,
   divergence, scheduling, storage, process and filesystem effects).
   Carrying a solver's result into Lean also needs a checked connection.
   Native Odin still needs an independent interpretation even if the
   Rust side succeeds. This pilot does not justify a completion ETA
   or a claim that hundreds of hours are inevitable.

### Evidence and reproduction

* Build from the pinned input snapshot with an empty target directory,
  offline dependencies and `cargo build --locked --manifest-path rust/Cargo.toml --bin thor-rust -j 2 --release`.
  Inspect the archive member with `llvm-ar`, `opt -passes=verify`
  and `llvm-dis`. Retain intermediates in a separate replay using
  `-C save-temps`. Record differences against the untouched control.
* For the isolated scalar checks use `llvm-extract --recursive` on
  `project::scalar::{capture,admissible,translate}`. Restore constant
  definitions from the original unit. Recheck the boundaries of the inlined
  flag region after each optimization stage. In this final unit the
  input pointer and length were values 2236 and 2238. Exits 17760 and
  2308 represent covered and uncovered respectively. These numbers are
  local to this artifact. Stale positions are not a valid extraction.
* The local evidence directory is
  `dist/validation/phase3-proof-sheet/b10/ir/`. The `selected.zip` replay
  contains LLVM text fixtures, specifications, control mutations and
  a temporary-directory runner. It checks 29 positive obligations
  and rejects four deliberately wrong variants. The default comparison
  is a separate diagnostic. The archive tests derived cases only.
  The full temporary toolchain, object history and build tree are disposable.
* The 102 focused workbench, definition-audit and assertion-hygiene
  tests passed. `python3 -m verification.phase3.check --require-complete`
  exited 1 as expected for unbound deployment, Rust and Odin primitives,
  one open observer and 28 proof slots. No production assumptions,
  compiler changes or Windows tests were part of this assessment.
