# Locating undetermined memory checks

This comparison uses the local Thor projects on macOS 15.6 arm64 with Odin `8169255b9`. Both release compilers read the same application sources. The change records where the existing proofs stop, what they need to know and, where available, the chain of calls that led to the operation. A configuration-wide reason such as `-no-bounds-check` has no source range. A procedure-level lint can have a source range without an established path from the entry point.

## Regression cases

Four small fixtures also ran against the baseline compiler. A foreign reader without an effect contract was undetermined. Reading an element of a freed slice through a view and a helper was unsafe. Exhausting the branch budget was undetermined. Disabling bounds checks for the build was undetermined.

The new tests check the exact source span inside an imported wrapper, the active call chain after an earlier helper has returned, and the live slice length at the foreign call. A computed sibling argument suppresses the liveness note. Other tests check a stale argument to a checked `fn`, a global write in a nested helper, the next unexplored fork after a sibling path completes, the operation at which the structural budget runs out, and a directive preceded by misleading text. Summary mode keeps the detailed evidence behind `--unverified`.

## Would a synchronous read-only borrow contract help?

The proposed first contract covers a wrapper that accepts one byte slice, returns no reference, accesses only the supplied span and neither modifies, frees nor retains it. The following assessment is based on the current source and diagnostics. These are candidate uses, not verdicts obtained by assuming a contract.

| Project | Relevant operation | What else vet needs |
| --- | --- | --- |
| `15_puzzle` | At line 96, `DrawText` consumes tile text formatted in a local eight-byte buffer. The native reader already has a reviewed borrow contract. | Prove that the text is NUL-terminated inside the buffer. The entry proof also stops at the computed window width and the board value. The lifetime pass has separate warnings about recursive board helpers. |
| `Dijkstra` | Lines 142 and 146 measure and draw a label from `distBuffer` or a string literal. Both native readers already have borrow contracts. | Prove the formatted label and its termination, and establish the provenance of the parent and frontier pointers into the board. `SetWindowTitle` has a separate retaining contract. |
| `sketch` | Line 335 passes formatted text to `DrawText`. A byte borrow describes only part of this use. | Prove NUL termination, the palette and color initializers, and ownership of the image, render texture and stroke points. `next_save_path` writes to its buffer, and `ExportImage` uses an image as well as a filename. |
| `bin_tree` | The main storage boundary is the virtual arena. UTF-8 conversion also produces a result with its own lifetime. | Model the allocator, the lifetime of tree-node pointers and their mutation during recursive traversal. |
| `hilo` | Worker tasks receive shared simulation state. | Prove worker lifetime and synchronization, and cover system-information startup. |
| `hilo_test` | `pmap` runs batches over trial counts. | Model the dispatched work, results and startup. A synchronous byte reader cannot summarize worker execution. |
| `poker` | The odds calculation starts workers that write per-worker result maps. | Cover startup, worker joins, maps and their ownership. |
| `poker_pmap` | The local entry point also calls the threaded odds calculation. | Cover startup, simulation state and worker result ownership. |
| `sandbox` | The current entry uses Thor features including callbacks, scoped text and mutable static storage. | Vet points to `@unused` on a package procedure and the first f-string in `main`. It also defers its SDK identity check. None of these findings asks for a synchronous byte-reader contract. |

The three graphics projects would benefit most from a reusable proof for locally formatted, terminated text passed to an existing reader. A read-only promise by itself cannot establish where a C string ends. None of the nine has evidence that this proposed contract alone would verify the whole executable.

## Verdicts and timing

The two release builds agreed on all 22 projects. Twelve were safe, nine were undetermined, and none had a proven unsafe execution. The existing checked-function errors in `ascending_primes` prevented a verdict on both builds. Exit codes, ordinary diagnostic arrays, leak counts and unsafe traces matched for every project.

Each project had one warmup followed by six serial measurements of plain vet and check. The six orders placed each command first, second and third equally often. Detailed vet had its own warmup and four measurements with alternating priority. These are warm wall-clock medians on one machine.

| Command | Previous | Current | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 8.860 s | 8.865 s | +0.1% |
| `thor vet --unverified` | 8.884 s | 8.926 s | +0.5% |

These totals sum the medians for the 21 compilable projects. Across those projects, the median before/after difference for ordinary vet was +0.1 ms. Ordinary vet took a median 148.5 ms more per project than plain check. The latter includes all vet checks.

| Project | Verdict | Vet before (ms) | Vet after (ms) | Detailed before (ms) | Detailed after (ms) | Check (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 642.7 | 639.5 | 641.0 | 650.6 | 304.1 |
| `ascending_primes` | compile error | 211.8 | 210.4 | 211.1 | 209.7 | 210.3 |
| `big_num_demo` | safe | 156.2 | 155.8 | 155.7 | 156.6 | 140.6 |
| `bin_tree` | undetermined | 392.7 | 394.8 | 402.6 | 395.5 | 187.4 |
| `circles_on_dots` | safe | 258.4 | 258.1 | 261.8 | 259.0 | 235.8 |
| `Dijkstra` | undetermined | 288.0 | 283.4 | 289.6 | 289.9 | 134.6 |
| `double_bet` | safe | 156.7 | 158.2 | 154.6 | 155.7 | 143.2 |
| `empty` | safe | 156.5 | 154.1 | 152.9 | 154.4 | 142.8 |
| `hilo` | undetermined | 245.2 | 248.3 | 251.4 | 256.4 | 122.9 |
| `hilo_test` | undetermined | 191.4 | 191.5 | 193.6 | 191.9 | 183.5 |
| `life` | safe | 269.7 | 271.8 | 269.6 | 271.4 | 122.6 |
| `md5` | safe | 290.4 | 290.7 | 291.5 | 290.4 | 136.1 |
| `othello` | safe | 270.1 | 266.9 | 271.4 | 273.4 | 124.2 |
| `poker` | undetermined | 1120.6 | 1121.3 | 1127.6 | 1129.4 | 316.8 |
| `poker_pmap` | undetermined | 787.3 | 796.5 | 802.0 | 816.5 | 374.0 |
| `pythagorean_tripples` | safe | 196.7 | 197.8 | 194.3 | 197.9 | 181.2 |
| `react_time` | safe | 127.9 | 126.2 | 125.8 | 124.9 | 107.5 |
| `sandbox` | undetermined | 224.2 | 222.8 | 222.2 | 222.6 | 217.6 |
| `sketch` | undetermined | 314.4 | 313.7 | 314.4 | 314.4 | 147.4 |
| `sudoku` | safe | 2139.2 | 2134.6 | 2131.6 | 2147.2 | 132.1 |
| `tetris` | safe | 259.2 | 264.9 | 260.4 | 260.2 | 116.3 |
| `triangle_solver` | safe | 372.0 | 374.4 | 369.9 | 367.7 | 111.2 |

The focused compiler, vet, TLS and assertion-hygiene suites passed all 149 tests. All 149 Rust library tests passed.
