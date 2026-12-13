# 15 Puzzle solver FPS and shuffle validation

Vet verifies the original `shuffleBoard` when called on a live board from a checked window entry. The full game is still **undetermined**. In the ordinary entry path, vet now reaches `main → handleInput → handleSolveAndStop → solveBoard → relocate`. The next unsupported statement unpacks a coordinate from a fixed table, `xf, yf := **FINAL_COORDS[activeTile]`.

| Probe using the original procedures | Previous structural blocker | Current result |
| --- | --- | --- |
| `randi8(1, TILES_PER_ROW)` | The helper's `#any_int` signature and narrowing assertions | **Safe** |
| `shuffleBoard(&g)` | Call to `randi8` | **Safe** for the complete shuffle, including board writes and `move(g, randMove, animate=false)` |
| Full game's solver path | Conditional deferred `SetTargetFPS` | Checked past the deferred call to coordinate unpacking in `relocate` |

With an animated move as the entry, input can also reach the test-board loader. That probe stops at `strings.fields(TEST_BOARD)` because the checker lacks a storage contract for its result.

The isolated probes use a temporary copy of the original game with its startup and a single call in place of the event loop. The whole-project run uses the original entry point.

## What the checker establishes

- The solver can register a deferred FPS reset under a read-only condition. The window must be ready, the rate must be a supported positive constant, and the window must stay live until the defer runs. A false condition at registration cannot justify closing the window early. A helper’s defer completes before control returns to its caller.
- `randi8` takes integer values and returns a value. Its argument and result conversions carry no storage. The two round-trip assertions may trap when enabled. Vet takes no range facts from them. In this game the reviewed generator draws an integer in `[1, 4)`, so the three possible shuffle steps are all representable as `i8`. Arbitrary integer narrowing can still truncate.
- `shuffleBoard` explicitly disables animation during movement. Vet matches the guard to its parameter declaration and includes literal Boolean arguments in the helper summary key. A cached proof for disabled animation cannot cover an enabled or unknown argument. The game’s other callers can still enter the animation and input-dispatch paths.

A hidden-window native run made 400 shuffle moves, checked the board after each batch, then solved a one-move board with test mode on and off. Raylib reported exactly two target frame times, 2.778 ms (360 FPS) followed by 1.389 ms (720 FPS), across those two solver calls. The run passed in checked, assertion-disabled and unchecked release builds. A separate deterministic setter test covers the exact order on fallthrough, early return and a guard changed after registration.

The structural check retains its 4,096-step budget and nesting limit of 80. The concrete search retains its limit of 32 executions of 16,384 steps each.

The final run passed all 174 focused regression tests and all 149 Rust library tests. On the first run, Odin hit an internal assertion in an existing math-helper test. That test subsequently passed eight isolated runs and the full focused rerun.

## Verdicts and timings

Both release compilers checked the same 22 projects with Odin `8169255b9` on macOS arm64. The table sums warm wall-clock medians for the 21 projects that compile. Each project had a warmup and six alternating-order measurements of old vet, new vet and plain check. Detailed vet had its own warmup and four balanced measurements.

| Command | Before | After | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 9.028 s | 9.029 s | +0.0% |
| `thor vet --unverified` | 9.085 s | 9.053 s | -0.4% |

Plain `thor check` totaled 3.771 s on the same 21 projects. The median added time for `thor vet` relative to `thor check` was 149.6 ms per project.

The median per-project difference for ordinary vet was −0.8 ms. Both compilers reported 12 safe projects, nine undetermined projects and the existing compile error in `ascending_primes`. Exit codes, ordinary lint diagnostics, leak counts and unsafe traces agreed for all 22.

| Project | Previous verdict | Current verdict | Previous vet (ms) | Current vet (ms) |
| --- | --- | --- | ---: | ---: |
| `15_puzzle` | undetermined | undetermined | 658.1 | 659.9 |
| `ascending_primes` | compile-error | compile-error | 216.6 | 216.5 |
| `big_num_demo` | safe | safe | 160.9 | 160.1 |
| `bin_tree` | undetermined | undetermined | 405.0 | 399.6 |
| `circles_on_dots` | safe | safe | 263.7 | 264.4 |
| `Dijkstra` | undetermined | undetermined | 296.4 | 294.2 |
| `double_bet` | safe | safe | 161.6 | 161.6 |
| `empty` | safe | safe | 157.8 | 158.2 |
| `hilo` | undetermined | undetermined | 250.7 | 249.9 |
| `hilo_test` | undetermined | undetermined | 195.3 | 196.4 |
| `life` | safe | safe | 277.2 | 276.2 |
| `md5` | safe | safe | 296.1 | 293.3 |
| `othello` | safe | safe | 275.9 | 276.1 |
| `poker` | undetermined | undetermined | 1164.6 | 1159.8 |
| `poker_pmap` | undetermined | undetermined | 819.4 | 815.8 |
| `pythagorean_tripples` | safe | safe | 197.7 | 210.4 |
| `react_time` | safe | safe | 141.3 | 139.2 |
| `sandbox` | undetermined | undetermined | 239.5 | 251.1 |
| `sketch` | undetermined | undetermined | 343.0 | 339.5 |
| `sudoku` | safe | safe | 2105.4 | 2100.0 |
| `tetris` | safe | safe | 253.5 | 254.4 |
| `triangle_solver` | safe | safe | 365.2 | 369.2 |
