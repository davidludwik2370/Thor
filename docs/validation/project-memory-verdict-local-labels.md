# Locally formatted Raylib labels

The regression programs below isolate the formatting and borrowing operations from three local applications. Each program went from undetermined to safe on the reviewed macOS arm64 toolchain. The examples use the applications' buffer sizes and argument types. The native runtime test also checks exact fills and extreme values by inspecting the returned lengths and the bytes in each buffer.

| Application pattern | Writer | Why the final byte stays zero |
| --- | --- | --- |
| `15_puzzle` tile | `fmt.bprint(buffer[:], g[y][x])` | An `i8` takes at most four decimal bytes, including the minus sign, in an eight-byte buffer. |
| `Dijkstra` distance | `fmt.bprintf(distBuffer[:], "%d", node.dist)` | A native `int` takes at most 20 decimal bytes on the reviewed targets. A 32-byte buffer also fits the minimum signed value. The local `cstring` alias can be taken before the format call or replaced by a literal on the other branch. |
| `sketch` pen width | `fmt.bprintf(textBuff[:], "Pen size: %v", penThickness)` | The ten-byte ASCII prefix plus a conservative 24 bytes for the default `f32` conversion fits in 64 bytes, including room for NUL. |

The proof checks capacity, format, argument type, and how the storage is used. A checked borrow by a text reader lasts for the call. A retained window title has a separate lifetime requirement. An unknown writer or mutable alias prevents the proof. An exact fill can really produce an unterminated buffer. The runtime test confirms this with four bytes containing `-128` and never passes that buffer to a C-string reader.

The structural and execution limits stay at 4,096 steps and 32 executions of up to 16,384 steps, with nesting depth 80. Candidate discovery shares the existing 4,096-node title scan allowance across procedures.

All 154 focused regression tests and 149 Rust library tests passed. The native formatting test ran in checked, assertion-disabled, and unchecked release builds. The negative checks include a write to the last byte through an alias or on one branch, a buffer too small for the formatted value, an unreviewed formatter with the same name, and a local label passed to a reader that retains the pointer.

## All 22 projects

Both release compilers checked the same project sources on macOS 15.6 arm64 with Odin `8169255b9`. All verdicts, exit codes, ordinary diagnostic arrays, leak counts and unsafe traces agreed. Twelve projects were safe and nine were undetermined. The existing checked-function errors in `ascending_primes` prevented a verdict.

The three graphics applications still have earlier proof obligations. In `15_puzzle` these include the computed window dimensions and the initial board. In `Dijkstra`, `Game` contains pointers into the board. In `sketch` the palette and color initializers are outside the current startup proof, and stroke and image ownership require additional checks. The separate image-export filename in `sketch` is produced by a helper that mutates its buffer.

Each project had one warmup and six serial measurements for ordinary vet and check with balanced command order. Detailed vet had a separate warmup and four measurements, split evenly between the two orders. The table sums the project medians for the 21 compilable projects.

| Command | Previous | Current | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 8.899 s | 8.945 s | +0.5% |
| `thor vet --unverified` | 8.933 s | 8.961 s | +0.3% |

The median per-project change for ordinary vet was +0.7 ms. The median extra wall time for all vet checks compared with plain check was 149.7 ms.

| Project | Verdict | Vet before (ms) | Vet after (ms) | Detailed before (ms) | Detailed after (ms) | Check (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 638.9 | 644.7 | 640.4 | 665.2 | 303.5 |
| `ascending_primes` | compile-error | 205.0 | 210.5 | 209.5 | 209.8 | 208.4 |
| `big_num_demo` | safe | 163.9 | 168.0 | 161.3 | 160.6 | 144.2 |
| `bin_tree` | undetermined | 399.0 | 416.8 | 414.6 | 405.3 | 191.1 |
| `circles_on_dots` | safe | 263.7 | 258.4 | 267.7 | 267.1 | 238.1 |
| `Dijkstra` | undetermined | 289.7 | 287.5 | 282.0 | 288.6 | 137.1 |
| `double_bet` | safe | 163.3 | 163.9 | 161.9 | 163.5 | 149.0 |
| `empty` | safe | 159.8 | 157.1 | 160.1 | 158.7 | 144.5 |
| `hilo` | undetermined | 247.8 | 248.1 | 250.3 | 249.4 | 123.6 |
| `hilo_test` | undetermined | 197.9 | 199.3 | 192.8 | 190.4 | 188.2 |
| `life` | safe | 275.4 | 275.5 | 270.3 | 276.6 | 122.8 |
| `md5` | safe | 293.6 | 292.8 | 291.3 | 292.3 | 133.8 |
| `othello` | safe | 269.9 | 273.6 | 267.6 | 273.1 | 124.0 |
| `poker` | undetermined | 1118.9 | 1120.9 | 1122.1 | 1145.3 | 315.9 |
| `poker_pmap` | undetermined | 787.3 | 797.4 | 787.8 | 782.2 | 384.5 |
| `pythagorean_tripples` | safe | 195.2 | 194.7 | 196.0 | 195.2 | 176.1 |
| `react_time` | safe | 124.7 | 125.7 | 123.8 | 124.8 | 106.4 |
| `sandbox` | undetermined | 221.8 | 220.9 | 223.4 | 223.5 | 217.5 |
| `sketch` | undetermined | 317.8 | 315.9 | 321.9 | 320.1 | 147.9 |
| `sudoku` | safe | 2132.2 | 2141.3 | 2157.4 | 2134.9 | 133.8 |
| `tetris` | safe | 259.7 | 264.4 | 266.0 | 264.9 | 116.2 |
| `triangle_solver` | safe | 378.3 | 377.8 | 374.7 | 379.1 | 115.1 |
