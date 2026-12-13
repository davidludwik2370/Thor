# Project memory verdicts for Tetris, Sudoku and Circles

Both release compilers checked the same corrected sources for all 22 local projects on macOS 15.6 arm64 with Odin `8169255b9`. Tetris, Sudoku and Circles changed from undetermined to safe. That brings the total to 12 safe, nine undetermined and zero proven unsafe. The checked-function errors in `ascending_primes` still prevent a verdict. Ordinary lint diagnostics matched on every project.

## Game changes and verifier coverage

- **Tetris.** Game-over text is drawn after the background clear. The score uses the NUL-terminated result of `rl.TextFormat("%d", g.score)` for measurement and drawing in the same frame. Vet checks the resolved numeric field, the frame boundaries and the fixed tables describing pieces and scores.
- **Sudoku.** The existing solver verified without edits to the game. Vet checks the initial fixed boards, updates to the active union variant, recursive calls on board values and both named results. A recursive call can reuse the value-only signature while its enclosing body is being checked. An unsupported operation in another branch still prevents a safe verdict.
- **Circles.** Input records the green drag marker and drawing renders it before `EndDrawing`. Shrinking the collection during a drag now bounds the offset replay and clearing it invalidates an out-of-range selection. Vet tracks fresh dynamic arrays of plain coordinates through deletion, replacement and final cleanup. It also checks that a removal during iteration immediately leaves that iteration.

The structural check retains its 4,096-step budget. Execution search retains 32 paths, 16,384 steps per execution and nesting depth 80. Source and archive identity checks still apply to the native Raylib calls.

## Timings

Each project had one warmup per command, followed by six serial measurements with old vet, new vet and new check rotated through all six orders. The table gives median wall times. The verdict-stage column is a separate profiled invocation and includes final SDK identity checks.

Across the 21 compilable projects, the sum of median vet times went from 8.888 s to 8.938 s (+0.6%). The median per-project change was -0.6 ms. Full vet took a median of 144.5 ms more per project than plain check.

| Project | Current verdict | Previous vet (ms) | Current vet (ms) | Plain check (ms) | Current verdict stage (ms) |
| --- | --- | ---: | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 650.5 | 645.4 | 313.0 | 0.97 |
| `ascending_primes` | compile-error | 208.5 | 210.1 | 208.7 | — |
| `big_num_demo` | safe | 158.5 | 160.0 | 145.3 | 9.69 |
| `bin_tree` | undetermined | 398.9 | 397.9 | 185.3 | 0.19 |
| `circles_on_dots` | safe | 250.4 | 265.4 | 243.5 | 17.06 |
| `Dijkstra` | undetermined | 288.0 | 285.1 | 136.1 | 1.50 |
| `double_bet` | safe | 158.3 | 156.4 | 143.4 | 9.52 |
| `empty` | safe | 154.0 | 153.9 | 138.4 | 9.85 |
| `hilo` | undetermined | 242.9 | 243.7 | 119.4 | 0.11 |
| `hilo_test` | undetermined | 194.5 | 193.0 | 183.3 | 0.10 |
| `life` | safe | 271.6 | 271.0 | 122.1 | 14.62 |
| `md5` | safe | 292.8 | 294.1 | 135.4 | 9.89 |
| `othello` | safe | 270.9 | 268.6 | 124.1 | 14.83 |
| `poker` | undetermined | 1124.5 | 1147.8 | 321.4 | 0.33 |
| `poker_pmap` | undetermined | 795.3 | 794.2 | 377.3 | 0.39 |
| `pythagorean_tripples` | safe | 204.7 | 203.2 | 185.1 | 9.96 |
| `react_time` | safe | 126.1 | 126.2 | 108.0 | 13.45 |
| `sandbox` | undetermined | 221.6 | 220.5 | 213.3 | 0.57 |
| `sketch` | undetermined | 321.0 | 319.7 | 151.8 | 0.63 |
| `sudoku` | safe | 2144.2 | 2155.1 | 133.4 | 19.08 |
| `tetris` | safe | 245.0 | 259.6 | 115.8 | 16.53 |
| `triangle_solver` | safe | 374.1 | 377.2 | 112.1 | 14.21 |

## Regression coverage

All 389 selected compiler regressions and 149 Rust unit tests passed. The regressions exercise recursive board helpers, by-reference type switches, named results, static labels, fresh array replacement, aliased views, relocation during iteration, and branches that skip frame teardown. A headless score test compares zero and both signed 64-bit extremes with the expected decimal text.

Each original game built in checked, assertion-disabled, and unchecked release modes. Deterministic hidden-window runs of instrumented copies exercised the same nine game/configuration combinations. Tetris rendered the maximum score and both game-over labels after clearing. Sudoku solved its starting puzzle and validated the givens. Circles drew the marker, shrank the collection during a group drag, and cleared it during a single-circle drag.

None of the three games has a definite leak finding. The separate leak analysis reached its budget at two locations in Sudoku and one in Circles. Tetris has no unverified leak findings.
