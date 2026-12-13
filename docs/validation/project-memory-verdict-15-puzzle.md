# 15 Puzzle memory verification

The initial window is 410 × 500. Vet evaluates the grid, padding and row-count arithmetic using checked integers and the existing structural work budget. It reuses results for repeated constant definitions. A mutable dimension, a narrowing conversion, or a value outside 1 through 4,096 still needs an independent range proof.

The solved board is an immutable, literal-initialized array of four rows of four `i8` values. The concrete search now reuses the startup proof when a local copies a reference-free aggregate. It can continue past that copy and find a subsequent invalid read. Operations needing the contents still require a separate proof. The structural checker already covers checked indexing and mutation of a local board or of a board borrowed by a helper.

## What verifies

A temporary copy of the original source used the game's `main` through window initialization, called individual original helpers, then closed the window. Vet checked the original helper bodies. The normal game and these entry-point variants were checked separately.

| Entry point in the initialized window | Result |
| --- | --- |
| `checkSolved(g)` | Safe. Copies and compares the reference-free board. |
| `findValue(&g)` | Safe. Follows the nested search and checks the scalar argument to the diagnostic on the missing-value path. |
| `renderGame(&g)` | Safe. Checks the whole frame, including the tile buffers, button labels, input flag and early process exit. |

A hidden-window runtime check also rendered the solved board, applied one nonanimated move, checked that the local board changed and the original retained its blank tile, then rendered again. It passed in checked, assertion-disabled and unchecked release builds. A separate vet fixture with a later use-after-release changed from undetermined to unsafe and produced the allocation and release trace.

All 160 focused regression tests and 149 Rust library tests passed. Negative cases cover out-of-range window dimensions, typed arithmetic that can wrap, pointer-bearing boards, an early return with an open frame, a nested helper closing its caller's frame, and a formatter argument with side effects.

A helper can draw and close a frame it starts. Vet checks early returns and rejects closing a frame owned by a caller. The input flags modeled here are ordinary Boolean package variables initialized from Boolean literals. The structural proof checks both branches of a flag read and requires each value written to be safe. The contract does not expose the flag's address.

## Blockers in the initial run

The [re-entry follow-up](project-memory-verdict-15-puzzle-reentry.md) records the subsequent checker changes and current verdict.

The full game reaches `main → handleInput → move → handleInput(g)` in the structural checker. The manual tile-click branch calls `move` only when `solving` is false. The animation loop calls `handleInput(g)` only when `solving` is true. No intervening operation on the manual path changes that flag. Tracking this fact across the call would eliminate that particular path.

During an automatic solve, animation really can poll input with the same live board. Verifying that case requires a summary showing that the board borrow and window state survive re-entry on every path that returns. The concrete execution checker also stops at `SetTraceLogLevel`. Raylib window state is modeled by the structural checker.

Additional entry-point probes exercise parts of the program beyond that first stop.

| Path | First missing proof |
| --- | --- |
| `solveBoard` | Conditional, deferred restoration of the target FPS on return. The solver also calls itself on retries. |
| `shuffleBoard` | The `randi8` helper uses `#any_int` parameters and checks their narrowing before calling the generator. |
| `loadTestBoard` | `strings.fields` returns an owned outer slice whose strings view the input. The caller parses elements before deferred cleanup. |
| `runTests` | `commaSep` returns text backed by a local string builder. The verifier needs an ownership-transfer contract from builder through return to the caller's cleanup. |

These are independent first stops. Passing one does not certify later operations. The structural budget is 4,096 steps, and the execution search allows 32 executions of 16,384 steps with a nesting limit of 80.

## Verdicts and timings

Both release compilers checked the same 22 projects with Odin `8169255b9` on macOS arm64. The table sums warm wall-clock medians for the 21 projects that compile. Each project had a warmup and six alternating-order measurements of old vet, new vet and plain check. Detailed vet had its own warmup and four balanced measurements.

Both runs produced 12 safe verdicts, nine undetermined verdicts and the existing compile error in `ascending_primes`. All exit codes, ordinary diagnostics, leak counts and unsafe traces matched.

| Command | Before | After | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 8.714 s | 8.731 s | +0.2% |
| `thor vet --unverified` | 8.736 s | 8.743 s | +0.1% |

The median per-project difference for ordinary vet was +0.7 ms. The median additional time for all vet checks compared with `thor check` was 142.2 ms.

| Project | Previous verdict | Current verdict | Previous vet (ms) | Current vet (ms) |
| --- | --- | --- | ---: | ---: |
| `15_puzzle` | undetermined | undetermined | 637.3 | 639.0 |
| `ascending_primes` | compile-error | compile-error | 206.9 | 206.2 |
| `big_num_demo` | safe | safe | 153.7 | 154.5 |
| `bin_tree` | undetermined | undetermined | 390.2 | 392.0 |
| `circles_on_dots` | safe | safe | 258.0 | 258.8 |
| `Dijkstra` | undetermined | undetermined | 284.5 | 283.3 |
| `double_bet` | safe | safe | 156.8 | 156.7 |
| `empty` | safe | safe | 154.0 | 153.8 |
| `hilo` | undetermined | undetermined | 242.5 | 243.2 |
| `hilo_test` | undetermined | undetermined | 189.1 | 190.4 |
| `life` | safe | safe | 267.6 | 271.1 |
| `md5` | safe | safe | 288.5 | 287.9 |
| `othello` | safe | safe | 263.9 | 264.1 |
| `poker` | undetermined | undetermined | 1108.4 | 1111.3 |
| `poker_pmap` | undetermined | undetermined | 776.6 | 782.2 |
| `pythagorean_tripples` | safe | safe | 194.7 | 195.2 |
| `react_time` | safe | safe | 122.7 | 122.7 |
| `sandbox` | undetermined | undetermined | 221.2 | 219.6 |
| `sketch` | undetermined | undetermined | 309.4 | 310.6 |
| `sudoku` | safe | safe | 2076.2 | 2077.0 |
| `tetris` | safe | safe | 254.8 | 254.9 |
| `triangle_solver` | safe | safe | 363.8 | 363.1 |
