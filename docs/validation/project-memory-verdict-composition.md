# Sharing proofs across function, library and worker boundaries

On the same 22 local project sources, the baseline verified 12 executables. Sharing the compiler's checked function proofs brought that to 13. Each subsequent stage preserved all 13 safe verdicts. Nine projects remain undetermined and none produced an unsafe witness.

| Stage | New proof tested independently | Safe / undetermined / unsafe across 22 | Plain vet, seconds | Plain check, seconds |
| --- | --- | --- | ---: | ---: |
| Baseline | Previous release build of this working tree | 12 / 10 / 0 | 9.132 | 3.876 |
| Checked functions | A caller can pass live flat storage to a checked function and take ownership of its returned array. | 13 / 9 / 0 | 9.229 | 3.895 |
| Library calls and views | The result of splitting static text owns the array of words, while each word borrows the original bytes. A caller can parse a word and release the outer array. | 13 / 9 / 0 | 9.357 | 4.024 |
| Regions and containers | Pointers in a relocatable queue can refer to fixed, longer-lived elements. Equal-length fixed columns can supply a zipped view. A scoped, explicitly selected arena can supply flat slices. | 13 / 9 / 0 | 9.133 | 3.871 |
| Joined workers | A synchronous map can return an owned slice. Workers can borrow disjoint fixed elements when the caller joins them before accessing the storage again. | 13 / 9 / 0 | 9.720 | 4.136 |

Each intermediate run used a warmup and three measurements of each command per project. The paired comparison below measures the final release against the baseline in alternating runs.

`ascending_primes` was the one project whose verdict changed. The compiler already verifies the body of `ascendingNums`. Vet now uses its result ownership proof and checks iteration and cleanup in the caller. No project source changes were required. The structural checker retains its 4,096 steps and nesting depth of 80. The concrete search retains 32 executions and 16,384 steps per execution.

## Independent controls

All 184 selected tests passed with the optimized compiler, including the project-verdict, lifetime, worker, function-safety and assertion-hygiene regressions. All 151 Rust library tests also passed.

The measurement fixture filters sensor readings into an owned array, maps a callback across it, parses a borrowed word, reads through a pointer queue and joins two workers with separate storage. Vet reports **safe**. The fixture also runs in checked, assertion-disabled and unchecked optimized builds. [Thor fixture](../../tests/fixtures/project_memory_proofs/readings.thor)

In a separate program, `pixels(3)` returns a fresh slice. The caller takes a view, deletes the owner and reads the view. Vet reports **unsafe** and exits 3. Its witness identifies the call, the allocation of three integers, both bindings, the release and the invalid read. Negative controls for early arena teardown, a pointer escaping its declaring block, unjoined workers and two workers writing the same slot all stay **undetermined**. This includes the same slot spelled `cells[1]` and `cells[-1]` in a two-element array. [Regression tests](../../tests/test_project_memory_verdict.py)

A temporary copy of the actual `ascending_primes` program was also checked with a view of `numbers` read immediately after deleting the owner. Vet reported **undetermined** and emitted lifetime diagnostics at the stale references. The ownership summary suffices to establish a fresh result on a normal return, but the concrete search cannot exhibit a return with a nonempty array from this recursive producer. Claiming an unsafe execution would require that additional evidence.

## Remaining project obligations

| Projects | Where the proof still stops |
| --- | --- |
| `15_puzzle` | Vet gets past `strings.fields(TEST_BOARD)` and the parser. The structural checker reaches its 4,096-step limit in `printBoard`. |
| `bin_tree` | The native arena import is recognized. Proving writes to `context.allocator` requires tracking the ambient allocator and the allocations it supplies. |
| `Dijkstra` | The local `Game` aggregate holds references whose storage relationships are outside the fixed-local queue contract. |
| `hilo`, `hilo_test` | Startup for `core:sys/info` needs a reviewed contract. |
| `poker`, `poker_pmap` | Startup for `core:testing` and initialization of package-level test data still need proofs. |
| `sandbox`, `sketch` | The former reaches unsupported interpolation. The latter has unverified package-level Raylib color initializers. |

These are observed blockers. A project may encounter further obligations after they are resolved.

## Performance

Both compilers ran against the same project sources and SDK on macOS 15.6 arm64. For the final comparison, each project had one warmup and six measurements of plain vet before, plain vet after and plain check after. All six command orders were used. Detailed vet had a warmup and four measurements with balanced ordering. Totals below sum the per-project wall-clock medians. They include process startup, compilation checks and the other vet analyses.

| All 22 projects | Baseline | Final | Difference |
| --- | ---: | ---: | ---: |
| Plain vet | 9.709 s | 9.739 s | +0.30% |
| Detailed vet | 9.738 s | 9.722 s | −0.16% |
| Plain check | | 4.197 s | |

The median per-project difference between plain vet and plain check was 152 ms. The median project-verdict phase itself was 11.2 ms in the detailed profiling run. All 22 compiled and exited 0 in both versions. Lint diagnostics, leak counts and unsafe traces matched the baseline on every project.

| Project | Verdict | Previous vet, ms | Final vet, ms | Final check, ms |
| --- | --- | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 682.1 | 683.7 | 322.8 |
| `ascending_primes` | safe | 273.6 | 285.1 | 266.2 |
| `big_num_demo` | safe | 165.6 | 163.0 | 148.8 |
| `bin_tree` | undetermined | 418.3 | 418.4 | 197.6 |
| `circles_on_dots` | safe | 275.3 | 275.5 | 250.2 |
| `Dijkstra` | undetermined | 312.6 | 314.7 | 147.9 |
| `double_bet` | safe | 170.0 | 168.9 | 154.7 |
| `empty` | safe | 167.0 | 169.1 | 153.1 |
| `hilo` | undetermined | 259.9 | 262.7 | 131.7 |
| `hilo_test` | undetermined | 203.8 | 204.7 | 192.2 |
| `life` | safe | 285.8 | 290.0 | 131.2 |
| `md5` | safe | 307.6 | 306.6 | 142.3 |
| `othello` | safe | 289.0 | 289.2 | 133.2 |
| `poker` | undetermined | 1194.1 | 1197.3 | 339.1 |
| `poker_pmap` | undetermined | 838.6 | 844.0 | 402.2 |
| `pythagorean_tripples` | safe | 214.7 | 214.2 | 198.5 |
| `react_time` | safe | 135.2 | 136.3 | 116.8 |
| `sandbox` | undetermined | 244.2 | 242.2 | 234.3 |
| `sketch` | undetermined | 334.3 | 344.2 | 155.1 |
| `sudoku` | safe | 2280.7 | 2277.4 | 143.9 |
| `tetris` | safe | 269.3 | 266.4 | 118.4 |
| `triangle_solver` | safe | 387.6 | 384.9 | 117.2 |
