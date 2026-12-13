# Reusing recursive helper proofs in thor vet

15 Puzzle previously exhausted the structural proof budget at `move(g, {0, 3})` on line 269 of `relocate`. The full game's entry path now gets through that call and the recursive solver. Its first structural blocker is `strings.fields(TEST_BOARD)` on line 224, reached through `main → handleInput → handleLoadTestBoard → loadTestBoard`. Vet lacks a reviewed ownership and storage-effects contract for that library call. The game remains **undetermined**.

## What can be reused

Each call still checks the actual arguments. The callee, window phase and Boolean argument values identify the applicable body. A procedure alias resolves to its declaration. A known Boolean parameter forwarded to another helper carries its value. If a package flag rules out a branch or is a precondition of a called helper, its required value travels with the proof. A cache hit replays the possible writes to package flags.

During recursion, vet can assume that an active callee preserves the checked borrow and window phase if it returns. A helper checked under that assumption may be reused by another call while the same outer body is being checked. Vet propagates dependencies through cache hits and drops a conditional proof when its first required frame exits, including on failure. Completing a body discharges induction on its own calls. Call-site checks and fresh body checks both spend the existing budget. The structural step limit is 4,096, the nesting limit is 80, and the concrete search still allows 32 executions and 16,384 steps per execution.

The regression fixture calls an aliased helper at 64 sites in a mutually recursive pair. The previous checker exceeded the budget. The new checker verifies the live borrows and still reports an invalid argument or an unsupported pointer operation after those sites. Other tests exercise flags changed by argument evaluation, forwarded and shadowed Boolean parameters, expiry of proofs with multiple dependencies, and reuse of frame numbers after failure. [Project tests](../../tests/test_project_memory_verdict.py) and [proof cache tests](../../rust/src/memory_helpers.rs).

Validation passed all 103 project-verdict tests, 151 Rust library tests and 7 assertion-hygiene tests.

## All 22 local projects

Plain vet totaled **8.795 s before** and **8.810 s after** (+0.2%). Detailed vet totaled **8.876 s before** and **8.828 s after** (-0.5%). Plain check totaled 3.657 s. These are sums of per-project warm medians over the 21 projects that compile.

Both release compilers used the same project sources, checked configuration, Odin toolchain and machine (macOS arm64). Each project had a warmup and six alternating-order measurements of ordinary vet and check. Detailed vet had four balanced measurements after warmup.

12 projects verified, 9 were undetermined, and 0 had a proven unsafe verdict in this benchmark. The compiler used for these timings rejected the temporary arrays in `ascending_primes` before vet could issue a verdict. All verdicts, exit codes, lint diagnostics, leak counts and unsafe traces matched the baseline.

| Project | Verdict | Previous vet (ms) | Current vet (ms) |
| --- | --- | ---: | ---: |
| `15_puzzle` | undetermined | 632.8 | 641.2 |
| `ascending_primes` | compile-error | 209.0 | 208.2 |
| `big_num_demo` | safe | 157.5 | 155.3 |
| `bin_tree` | undetermined | 392.0 | 395.9 |
| `circles_on_dots` | safe | 255.9 | 258.0 |
| `Dijkstra` | undetermined | 284.2 | 286.8 |
| `double_bet` | safe | 156.5 | 157.0 |
| `empty` | safe | 157.0 | 154.7 |
| `hilo` | undetermined | 238.2 | 239.5 |
| `hilo_test` | undetermined | 190.3 | 189.0 |
| `life` | safe | 261.2 | 263.1 |
| `md5` | safe | 282.3 | 284.9 |
| `othello` | safe | 257.6 | 262.1 |
| `poker` | undetermined | 1100.6 | 1104.9 |
| `poker_pmap` | undetermined | 772.2 | 787.6 |
| `pythagorean_tripples` | safe | 206.7 | 208.3 |
| `react_time` | safe | 128.9 | 130.5 |
| `sandbox` | undetermined | 223.7 | 221.8 |
| `sketch` | undetermined | 313.0 | 311.5 |
| `sudoku` | safe | 2153.4 | 2124.3 |
| `tetris` | safe | 262.0 | 270.8 |
| `triangle_solver` | safe | 368.6 | 363.1 |
