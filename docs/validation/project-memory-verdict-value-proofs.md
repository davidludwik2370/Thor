# Local project verdicts after the value and borrowing changes

All 22 packages under `~/Code/Thor` were checked on an Apple M1 Pro running macOS 15.6, using Odin 8169255b9 and the same local sources with both release compilers. The baseline was Thor commit `afb2ed8`. Four packages now verify, up from two. `empty` and `pythagorean_tripples` retain their safe verdicts. There were 17 undetermined results, 0 unsafe results and one existing compile error in `ascending_primes`. Unresolved reasons fell from 238 to 177. Ordinary lint diagnostics, exit codes, and separate leak counts matched for every project.

- `double_bet` now verifies the odds table, writes through the current element of a fixed array, and the expressions used for formatting widths.
- `big_num_demo` now verifies the simultaneous Fibonacci update and the deferred cleanup of both big numbers. Its 1,000 iterations need one structural check of the loop body.
- `triangle_solver` still needs a proof for `solve(&tri)`. Its helpers use promoted fields, generic numeric parameters, and multi-result switch expressions. The package-level table and aliases no longer block the verdict.
- `react_time` reaches `InitWindow` and continues without checking `IsWindowReady()`. The model also needs a lifetime proof for the dynamically formatted C string in its results screen. Regression tests cover the guarded window loop, drawing, polling and a helper that borrows literal text.

## Cost

Each row gives warm wall time in milliseconds. After a warmup, the old vet, new vet and new check ran in all six possible orders, serially, using the same compiler cache. Each cell is the median of six unprofiled invocations. A separate profiled invocation per compiler and project provided the memory-verdict stage and diagnostic counts. Reason counts include deferred SDK verification. The table includes the existing compiler error for completeness. The aggregate comparisons use the 21 packages that compiled.

The median per-project change from the previous vet was **+1.0 ms** (+0.3%). The median difference between the new vet and a plain check was **+143.0 ms** (+107.1%). That second figure includes the full lint suite. The median verdict stage itself went from 0.15 to 0.70 ms. Conclusive SDK-dependent verdicts include verifying the selected source hashes.

| Local package | Current verdict | Reasons before → after | Check, ms | Previous vet, ms | New vet, ms | New verdict stage, ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 38 → 21 | 297.9 | 617.5 | 630.7 | 0.84 |
| `ascending_primes` | compile error | — | 205.2 | 205.7 | 206.9 | — |
| `big_num_demo` | safe | 2 → 0 | 138.2 | 142.8 | 152.1 | 12.30 |
| `bin_tree` | undetermined | 30 → 30 | 182.9 | 384.0 | 385.0 | 0.15 |
| `circles_on_dots` | undetermined | 12 → 6 | 231.5 | 242.9 | 238.2 | 0.86 |
| `Dijkstra` | undetermined | 16 → 13 | 135.2 | 284.3 | 282.1 | 1.50 |
| `double_bet` | safe | 3 → 0 | 140.7 | 145.6 | 155.7 | 10.18 |
| `empty` | safe | 0 → 0 | 138.2 | 151.3 | 151.2 | 9.46 |
| `hilo` | undetermined | 5 → 4 | 119.9 | 239.7 | 242.1 | 0.11 |
| `hilo_test` | undetermined | 5 → 4 | 178.8 | 190.4 | 190.5 | 0.09 |
| `life` | undetermined | 14 → 8 | 131.0 | 276.8 | 273.9 | 0.46 |
| `md5` | undetermined | 5 → 5 | 131.8 | 405.7 | 419.3 | 0.10 |
| `othello` | undetermined | 11 → 5 | 122.3 | 250.2 | 247.4 | 0.33 |
| `poker` | undetermined | 17 → 17 | 313.4 | 1091.4 | 1119.2 | 0.32 |
| `poker_pmap` | undetermined | 18 → 18 | 375.6 | 768.3 | 778.0 | 0.46 |
| `pythagorean_tripples` | safe | 0 → 0 | 179.4 | 194.6 | 193.9 | 9.98 |
| `react_time` | undetermined | 4 → 3 | 112.9 | 117.7 | 117.9 | 0.11 |
| `sandbox` | undetermined | 3 → 3 | 212.4 | 216.5 | 218.6 | 0.50 |
| `sketch` | undetermined | 11 → 10 | 141.2 | 307.3 | 305.6 | 0.70 |
| `sudoku` | undetermined | 23 → 20 | 129.6 | 2049.3 | 2066.9 | 1.12 |
| `tetris` | undetermined | 9 → 7 | 121.6 | 257.6 | 266.8 | 1.20 |
| `triangle_solver` | undetermined | 12 → 3 | 110.9 | 350.9 | 349.1 | 3.50 |

## Regression checks

All 131 selected compiler, vet and assertion-hygiene regressions passed. All 45 project-verdict tests also passed against the measured release binary, and all 149 Rust unit tests passed. Negative fixtures cover escaped or nil borrows, hidden effects in formatting widths, early or duplicate cleanup, drawing in the wrong window state, and changed native archives. The execution search retains its 32-path, 16,384-step and 80-level limits. The structural check and its type and helper queries share a 4,096-step budget.
