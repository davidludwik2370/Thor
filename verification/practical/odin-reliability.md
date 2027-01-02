# Odin reliability on the development Mac

## Failure history

The local crash reports for `dev-2026-10:8169255b9` contained 52 reports
in LLVM type generation and six in the escape-analysis worker. Four
other reports were outside those two groups. The reports give no count
of successful compilations. They cannot establish a historical failure rate.

The LLVM stack matches the [earlier name-cache investigation](../../upstream/odin-codegen-race/README.md).
Upstream commit `3c6fe188d` publishes a fully constructed name atomically.
The escape worker also failed with an internal array assertion during a
single-index build. Upstream `c4ce84ed9` counts tasks before making them
available to other workers. It repairs a real scheduling race, but the
reports do not establish that it caused the escape worker failure.
Keep the existing single-threaded macOS certificate preflight.

## Toolchain choice

Thor now targets Odin `dev-2026-12a`, revision
`0cb00f88951f916d16aa08739f4550b7a975e555`. Both upstream changes are
already present. The compiler reports `dev-2026-12:0cb00f889`. The tag
suffix names the release and does not appear in the compiler version.

The earlier comparison below used a private October build with just
those two fixes. It kept the October SDK and assignment lowering in place
while isolating the intermittent failures. Treat its counts as historical.

To build a copy on Unix, use a local Odin checkout at the pinned revision
with the Git LFS assets materialized. Choose an unused output directory.
Set `LLVM_CONFIG` for the local LLVM installation if needed.

```sh
python3 tools/build_odin_backend.py "$ODIN_SOURCE" "$PRIVATE_SDK"
"$PRIVATE_SDK/odin" version
thor build --odin "$PRIVATE_SDK/odin"
```

The builder extracts tracked sources, verifies the reviewed compiler and
SDK files, and checks vendor assets against Git LFS sizes and digests.
It records the compiler digest, original and final source digests, two
debug fixes and a loop optimizer fix in `thor-odin-backend.json`. Odin's version identifies
the upstream revision. Check the manifest to distinguish this build.

* In debug mode, omit the declaration location from a static stack slot.
  Otherwise LLDB can jump back to the declaration while evaluating a later
  map lookup. The variable's own debug record stays available.
* Keep frame pointers on address-sanitized procedures. This preserves the
  Thor caller in diagnostic stacks through small forwarding procedures.
* Skip disabled direct calls and their arguments when collecting effects
  for optimized range loops. Previously a loop over a dynamic array could
  ask LLVM for a missing `assert` procedure with `-o:speed -disable-assert`.
  Calls through procedure values retain their ordinary behavior.

The source installer applies the same changes in its temporary checkout.
These fixes leave the SDK library sources unchanged.
An explicit external Odin installation stays untouched and stock builds can
still exhibit the debugger issues and loop failure. Assets live
under the private SDK, so the original checkout can move after the build.
The vet checker uses canonical paths to identify SDK packages.

### December compatibility

* The default argument of `#config` determines how Odin reads `-define`.
  Use lowercase `true` or `false` for booleans. For strings the exact
  argument reaching the compiler counts, including any literal quotes.
* A by-value array parameter keeps its original contents when another
  argument modifies the caller's array through a pointer. A slice still
  refers to shared storage. Test both native calls and `#run`.
* Binary documentation uses version 0.3.3. Thor can also remap the 0.3.2
  layout, which has the same offsets for the records Thor edits.
* TLS uses the selected compiler's `odin report` to choose the WebAssembly
  alignment for wide scalars. Both WebAssembly targets use 16 bytes with
  the December compiler on LLVM 20 or newer, and 8 with older backends.
  The October compiler used 8 even on LLVM 22.
* The checked I/O analysis resolves reviewed `fmt` overloads before
  considering callback effects. Unknown writers still need a valid effect
  contract. The regression includes a user package also named `fmt`.
* The CLI accepts the SDK's updated command scopes, including
  `-minimum-os-version` on check and vet. Migration keeps the name supplied
  through a directory alias while checking for overlapping real paths.

For future upgrades, review the allocation and startup dependencies in
[`rust/data`](../../rust/data/README.md), assignment evaluation order
and the native frontend against the candidate compiler. Check the tag,
the commit, the version reported by the builder and the source installer,
and the release packaging check together. Re-run the shared syntax tests,
the three runtime and TLS profiles, and the project and reliability checks.

On this Mac, the Thor roots use local links under `odin/` to the private
SDK. Thor already discovers `odin/odin`. The test runners also select it
for direct Odin commands when the marker is present and no explicit
compiler or SDK environment override is set. This affects only their
process trees. Explicit `--odin` and `THOR_ODIN` still select other tools.

## First-attempt evidence

Run the permanent panel with a current release build of Thor.

```sh
python3 tools/test_compiler.py --match '^tests[.]test_odin_reliability[.]'
```

The [native panel](../../tests/test_odin_reliability.py) compiles generated
Odin directly in temporary directories. It checks 36 binaries across
negative indexing, expanded extrema with an optional status, a deferred
by-reference update and overlapping assignments. Each uses checked,
assertion-disabled and unchecked optimized profiles with default scheduling,
one thread and a single module. Outputs are checked outside the program.
The full and release tiers include these tests.

On Unix, `THOR_ODIN_FAILURE_DIR` opts into a JSONL file per abnormal
captured native or helper compiler exit. The first record is written
before the existing retry. A second records its outcome. Test runners
enable this automatically and fail even on a recovered or partial incident.
See `odin_failures` in the JSON report. A first record includes the phase,
test name if available, compiler, selected flags, signal and up to 4 KiB of
stderr. Treat diagnostics as local data. Direct invocations and raw diagnostics
retain their own exit and log paths. Timeouts, output limits and ordinary
diagnostics do not count as compiler signals.

The three CLI fixtures that deliberately terminate a simulated compiler
write separate temporary journals. Each must contain exactly one expected
wrapper exit with the correct signal and diagnostic, and no retry. The
suite's outer journal still rejects every incident.

Thor's normal retry remains limited to a silent compiler segmentation
fault during build or check, with no explicit thread count and time left
on the original deadline. User programs and compile-time expressions are
never rerun by this retry. Keep the first report even if replay succeeds.

## December upgrade measurements

On the M1 Pro Mac, the full tier passed in 45m22s with a peak test
footprint of 4,958 MiB and zero backend incidents or retries. Of 8,140
native cases, 8,122 passed. Sixteen need Windows, one needs Linux, and
one needs fish. The release tier and native Windows validation remain
separate. The counted unroll fixture produced 22 in all three runtime
profiles. Vet conservatively reports `undetermined` for `#type_assert`
and `#unroll` in that fixture.

The table compares Thor with the previous private October backend
against the updated compiler and private December backend. Each cell
is a median in milliseconds over 18 alternating pairs after one warm-up.
Cold starts with a fresh project cache. Warm repeats the build with the
same cache and a removed executable. Each resulting binary ran and its
output was checked.

| Thor build | October cold | December cold | October warm | December warm |
| --- | ---: | ---: | ---: | ---: |
| Indexing | 153.7 | 161.9 | 153.0 | 158.9 |
| Debug extrema | 581.8 | 560.7 | 583.1 | 551.8 |
| By-reference updates | 678.7 | 726.4 | 296.2 | 326.2 |
| `#run` | 686.6 | 723.2 | 293.4 | 320.8 |

The direct comparison used identical generated Odin for the first three
inputs, four jobs, and default, single-thread and single-module modes.
Two runs in opposite orders gave 576 successful first attempts per
compiler. Mean time for each 288-build batch rose from 38.67 to 41.55
seconds (+7.4%). The largest direct median increase was single-thread
debug extrema, from 544 to 655 ms. This sample cannot establish a
failure rate for rare compiler crashes.

All 30 bundled examples and 22 local projects built with December.
All 52 received `safe` in four vet runs on each version. The October
vet baseline used the complete stock SDK because the old private
vendor links prevented eight Raylib package identity checks. First
passes took 76.39 and 81.95 seconds respectively. Median totals for
the next three passes were 27.15 and 32.64 seconds (+20.3%).
These are elapsed times with shared caches. In follow-up profiles,
`demo` varied substantially with compile-time helper reuse. Purity
analysis in `poker` and call resolution and permission checks in
`default_callbacks` added repeatable work. The aggregate difference
includes Thor analysis, SDK changes and native checking.

## Earlier October measurements

The stock toolchain passed 24 baseline, 81 serially scheduled and 288
four-job builds. All used the same three emitted inputs for indexing,
extrema and by-reference updates. The four-job panel used 32 repetitions
of each input in each of the three scheduling modes. It passed all 288
builds on the private backend too. Elapsed times were 39.49 s and 40.01 s.
Every resulting program ran with the expected output. With one job,
forcing one thread on the stock backend raised median extrema and
by-reference compilation times from 264 and 207 ms to 488 and 406 ms.
Keep default parallelism for ordinary builds.

An isolated run alternated the order of the two toolchains over 18
measured pairs per case, following one unmeasured warm-up pair. Direct
builds used the same emitted files. End-to-end builds compared the
previous Thor and stock Odin against the updated Thor and private Odin.
Cold means a fresh project cache with the parser already built. Warm
reused the cache and still rebuilt the executable. Every program's
exit and output were checked outside the timed interval.

| Median in milliseconds | Before | After | Change |
| --- | ---: | ---: | ---: |
| Direct Odin, indexing | 126.1 | 123.9 | -1.7% |
| Direct Odin, debug extrema | 265.8 | 263.4 | -0.9% |
| Direct Odin, by-reference | 208.6 | 205.2 | -1.6% |
| Thor cold, indexing | 159.7 | 154.9 | -3.0% |
| Thor cold, debug extrema | 592.0 | 586.2 | -1.0% |
| Thor cold, `#run` | 679.6 | 676.7 | -0.4% |
| Thor warm, indexing | 154.8 | 152.6 | -1.4% |
| Thor warm, debug extrema | 581.9 | 580.6 | -0.2% |
| Thor warm, `#run` | 299.1 | 291.1 | -2.7% |

These timings describe one Mac and three small inputs per path. Both
toolchains finished the sample without a crash. It gives a performance
comparison and regression coverage, but cannot measure a reduction in
the probability of rare failures.
