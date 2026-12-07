# Why real projects stopped at undetermined

Four entries moved from **undetermined** to **safe** on Apple Silicon macOS. The comparison uses the same 22 local entry packages and all 160 vet recipes across 22 pinned upstream repositories. An entry is one package with one set of compiler options. Some upstream examples build under several configurations. [Original results](project-memory-verdict-2026-12-06.md) · [Before and after, by entry](project-memory-verdict-coverage-2026-12-06.json)

| Inputs | Entries | Safe before → after | Undetermined after | Compile errors |
| --- | ---: | ---: | ---: | ---: |
| Local Thor packages | 22 | 0 → 2 | 19 | 1 |
| Upstream executable recipes | 115 | 0 → 2 | 107 | 6 |
| Upstream native-test recipes | 45 | 0 → 0 | 36 | 9 |

The same 16 entries failed compilation in both runs. No entry produced an unsafe witness. The executable group includes programs that start threads and programs whose threading behavior is unknown.

## What blocked the original proofs

Counts below are numbers of entries that reported a reason. A project can have several independent blockers.

| Blocker in the original run | Local packages that compiled (21) | Upstream executables that compiled (109) |
| --- | ---: | ---: |
| Native `-strict-style` lacked a proof rule | 0 | 109 |
| At least one import lacked a startup/finalization contract | 21 | 108 |
| Specifically `core:fmt` | 14 | 62 |
| Specifically `core:os` | 5 | 28 |
| Specifically `vendor:raylib` | 9 | 39 |
| A package declaration had unmodeled initialization or storage | 16 | 37 |
| Execution reached an unsupported local declaration | 8 | 38 |

Even hello world stopped twice, first at the import, then at the call to `print`. Scalar-only arithmetic also needed a way to establish memory safety without enumerating thousands of loop iterations. Separately, the 36 compilable native-test recipes enter Odin's test runner, which can schedule tests concurrently. A compiler worker count of one does not establish serial execution of the resulting program.

## Newly verified entries

| Entry | What vet can now establish |
| --- | --- |
| Local `empty` | The executable imports `thor:basic` and actually prints “Hello world”. The package startup, formatter and original standard output are covered. |
| Local `pythagorean_tripples` | The nested loops, branches and updates operate on local integers. The scalar `fn` helpers accept and return values. Vet checks the loop bodies once, independently of the search limit. |
| `odin-lang/examples/command_line_arguments` | Checked indexing and slicing of `os.args` yield process-lifetime strings for synchronous printing. A checked bounds trap ends that path. |
| `odin-lang/examples/console/read_console_input` | Standard input writes into a local 256-byte array. The error arm prints and returns. On success a checked view of the buffer is printed while the array is still live. |

The startup and I/O summaries apply to two reviewed Odin SDK snapshots on native Darwin/Linux amd64 and arm64. When a conclusive verdict relies on one, vet checks the source inventory and contents, including added or renamed initializers. Individual calls still require their own contracts. The project sweep exercised macOS arm64. [Contracts and scope](../lifetime-vet.md#checked-project-verdict)

## What still blocks real programs

- **Graphics, foreign calls and event loops.** Unreviewed package initialization still affects 96 of the 107 undetermined upstream executable recipes. Of those 96, 39 import Raylib and 16 import SDL2. Callbacks, handle lifetimes and native startup require additional evidence. Nine local projects also use Raylib.
- **Data structures and initialization.** Sixteen local projects and 36 upstream executables still have at least one unsupported package declaration. Ordinary aliases, array constants and aggregate tables are opportunities for further coverage. A declaration that runs an initializer or changes global reference state needs additional analysis. For instance, local `md5` still needs its constants, the endian package and the length of its input modeled.
- **Heap updates inside loops.** The scalar loop rule does not cover owners that change each iteration. The local `big_num_demo` assigns new big integers while the loop also holds the previous values.
- **Actual parallel work.** Local `poker_pmap` creates workers at `poker.thor:465` and joins them at line 469. Importing `core:thread` alone no longer disqualifies a program. Poker still needs a model of shared worker storage, as well as ordinary initialization and loop proofs. Its report went from 28 reasons/locations to 18. Its separate leak result stayed at zero definite and five unverified.

## Verification and cost

All 208 selected compiler, vet, TLS, integration-runner and assertion-hygiene regressions passed, including all 35 project-verdict tests. All 148 Rust library tests passed, and all Cargo targets type-checked. Negative cases exercise stale nonempty views, a zero-length view after release, unmodeled formatting, an escaping stack-backed string, the wrong input handle, a modified SDK or configuration, a real worker start and a local procedure named like a standard formatter. The zero-length case stays undetermined because the formatter has no element to read.

Warm wall time in milliseconds on the same Mac, using alternating release binaries, one warmup and six measured runs per cell:

| Project | Ordinary lifetime/leak vet, before → after | Project mode, before → after | New proof stage alone |
| --- | ---: | ---: | ---: |
| `empty` | 147.7 → 146.8 | 146.6 → 156.2 | 9.60 |
| `pythagorean_tripples` | 189.3 → 188.6 | 187.7 → 197.8 | 9.83 |
| `poker_pmap` | 387.5 → 396.7 | 391.4 → 392.5 | 0.36 |

The two newly verified local entries spend about 10 ms validating the SDK and bundled source identities. If another obligation already makes the result undetermined, vet skips that file scan. Across the 145 upstream verdicts the median proof stage was 0.17 ms. The maximum was 41.12 ms during the concurrent sweep. Ordinary vet does not run this stage. These small benchmark samples measure warm runs, including normal wall-time variation.
