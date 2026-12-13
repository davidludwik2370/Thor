# 15 Puzzle input re-entry

The full game is still **undetermined**. In the original source, the structural checker gets through the manual tile-click call to `move`. It reaches `main → handleInput → handleSolveAndStop → solveBoard`, where the first unsupported statement is `defer if !test do rl.SetTargetFPS(MANUAL_FPS)`.

## What vet proves

The manual tile-click branch returns immediately if `solving` is true. On its continuing path, `move` inherits `solving == false`. Calls that preserve the flag, including the board search and ordinary renderer, preserve this fact. The animation loop can then skip its guarded input poll. A direct write, a write inside a helper, or a different feasible branch can invalidate a fact. The checker tracks up to 64 package flags by resolved declaration. Additional flags stay unknown.

When an animated solve really does poll input, vet checks every actual argument, including the board borrow. At a call that re-enters a helper under a matching flag and window contract, it can provisionally assume that a returning call preserves the live borrow and window phase. The checker still validates the entire enclosing body, including operations following the call. A provisional result grants no flag postcondition. Vet only caches independent completed proofs. The contract permits changing tile values. It does not establish termination or a maximum recursion depth.

| Entry or experiment | Result |
| --- | --- |
| Original `move`, called with `solving = false` and animation enabled | **Safe**. The previous checker reported recursive re-entry. |
| Original `move`, called with `solving = true` and animation enabled | **Undetermined**. Vet gets inside the nested `handleInput`. The subsequent shuffle path reaches `randi8(1, TILES_PER_ROW)`, whose integer parameter and narrowing checks lack a summary. |
| Isolated input dispatch, both manual and automatic | **Safe**. A temporary source copy retained the original input dispatch, movement, drawing and window lifecycle. The shuffle, load and test commands had empty bodies. The solver called the original animated move, preserving the recursive call chain. These substitutions isolate the code under test. |
| Hidden-window run with the original handlers | The original animated move polled input, finished drawing, and returned a valid modified board while the initial board retained its blank tile. Checked, assertion-disabled and unchecked release runs passed. |

The whole-game run and the isolated runs used the same 4,096 structural steps, nesting limit of 80, and concrete search limit of 32 executions of 16,384 steps. The hidden-window run exercised an automatic move without injected keyboard or mouse events.

All 167 focused regression tests and 149 Rust library tests passed. The regressions cover early returns, writes through cached helpers, loops with breaks and continues, a flag beyond the tracking capacity, invalid borrow arguments, and a recursive call followed by an invalid window operation. An additional pair checks that vet declines to certify a reachable use-after-release while accepting the same source when the flag excludes it.

## Verdicts and timings

Both release compilers checked the same 22 projects with Odin `8169255b9` on macOS arm64. The table sums warm wall-clock medians for the 21 projects that compile. Each project had a warmup and six alternating-order measurements of old vet, new vet and plain check. Detailed vet had its own warmup and four balanced measurements.

| Command | Before | After | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 8.836 s | 8.816 s | -0.2% |
| `thor vet --unverified` | 8.841 s | 8.857 s | +0.2% |

Both compilers reported 12 safe projects, nine undetermined projects and the existing compile error in `ascending_primes`. Exit codes, ordinary diagnostics, leak counts and unsafe traces agreed. The median per-project difference for ordinary vet was −1.1 ms. With the new compiler, the median difference between ordinary vet and plain check was 146.1 ms.

| Project | Previous verdict | Current verdict | Previous vet (ms) | Current vet (ms) |
| --- | --- | --- | ---: | ---: |
| `15_puzzle` | undetermined | undetermined | 644.8 | 638.8 |
| `ascending_primes` | compile-error | compile-error | 208.4 | 211.2 |
| `big_num_demo` | safe | safe | 157.6 | 161.6 |
| `bin_tree` | undetermined | undetermined | 395.8 | 398.3 |
| `circles_on_dots` | safe | safe | 257.7 | 265.7 |
| `Dijkstra` | undetermined | undetermined | 288.9 | 286.0 |
| `double_bet` | safe | safe | 160.1 | 156.6 |
| `empty` | safe | safe | 154.2 | 156.5 |
| `hilo` | undetermined | undetermined | 242.4 | 240.2 |
| `hilo_test` | undetermined | undetermined | 190.7 | 189.9 |
| `life` | safe | safe | 270.7 | 272.5 |
| `md5` | safe | safe | 290.4 | 292.6 |
| `othello` | safe | safe | 268.9 | 267.8 |
| `poker` | undetermined | undetermined | 1126.8 | 1113.5 |
| `poker_pmap` | undetermined | undetermined | 796.6 | 791.6 |
| `pythagorean_tripples` | safe | safe | 198.9 | 195.1 |
| `react_time` | safe | safe | 122.5 | 125.4 |
| `sandbox` | undetermined | undetermined | 219.1 | 218.0 |
| `sketch` | undetermined | undetermined | 313.2 | 312.2 |
| `sudoku` | safe | safe | 2102.7 | 2105.3 |
| `tetris` | safe | safe | 265.4 | 260.5 |
| `triangle_solver` | safe | safe | 368.9 | 367.6 |
