# Triangle solver and reaction timer vet results

Thor verified both programs on an Apple M1 Pro running macOS 15.6 with Odin `8169255b9`. The 22 local packages produced six safe verdicts, fifteen undetermined verdicts and one existing compile error in `ascending_primes`. No package produced a proven unsafe verdict.

- **Triangle solver.** The original program verifies with its promoted record fields, numeric generic helpers, string-slice comparisons and multi-result switches. Vet checks the selector, match expressions and every result. Each call still proves that its arguments meet the cached helper contract.
- **Reaction timer.** The program returns immediately when window creation fails. The result label uses Odin Raylib’s `TextFormat`, which reserves space for NUL in a rotating static buffer. The draw and measure calls borrow that text. Its storage belongs to the binding. The reviewed time calls and the default random generator preserve the single-threaded proof.
- **Limits.** The structural proof shares 4,096 steps. The execution search retains 32 paths, 16,384 steps per path and nesting depth 80. A regression deliberately exhausts the structural budget inside a switch.

## Performance

Both release compilers saw the same project sources, including the reaction timer fixes. The baseline is the release binary from the preceding [value and borrow benchmark](project-memory-verdict-value-proofs.md). Each project had one warmup and six measured runs of each command, rotating their order. Times below are median wall times in milliseconds. Verdict-stage times come from separate profiled runs and include SDK identity checks where needed.

Across the 21 compilable packages the median per-project vet change was −0.04 ms. Full vet took a median 137.4 ms more than a plain check. The sum of per-project median vet times went from 9.071 to 8.980 seconds, a 1.0% decrease.

| Project | Verdict | Previous vet | Current vet | Plain check | Verdict stage |
| --- | --- | ---: | ---: | ---: | ---: |
| `poker_pmap` | undetermined | 791.9 | 802.7 | 378.4 | 0.39 |
| `15_puzzle` | undetermined | 655.0 | 644.7 | 305.6 | 0.84 |
| `Dijkstra` | undetermined | 286.4 | 289.3 | 137.6 | 1.44 |
| `ascending_primes` | compile error | 212.8 | 210.9 | 207.6 | — |
| `big_num_demo` | safe | 154.1 | 154.9 | 142.7 | 9.97 |
| `bin_tree` | undetermined | 393.9 | 399.7 | 185.2 | 0.16 |
| `circles_on_dots` | undetermined | 248.7 | 245.2 | 237.7 | 0.91 |
| `double_bet` | safe | 159.6 | 158.4 | 145.4 | 9.65 |
| `empty` | safe | 155.8 | 156.6 | 141.3 | 10.32 |
| `hilo` | undetermined | 244.2 | 248.4 | 123.0 | 0.12 |
| `hilo_test` | undetermined | 193.9 | 193.9 | 182.5 | 0.09 |
| `life` | undetermined | 278.0 | 279.6 | 133.1 | 0.46 |
| `md5` | undetermined | 418.8 | 416.1 | 134.2 | 0.11 |
| `othello` | undetermined | 254.1 | 256.5 | 124.2 | 0.35 |
| `poker` | undetermined | 1132.8 | 1137.2 | 322.5 | 0.32 |
| `pythagorean_tripples` | safe | 201.2 | 198.9 | 183.5 | 10.07 |
| `react_time` | safe | 218.8 | 126.7 | 109.6 | 15.75 |
| `sandbox` | undetermined | 224.9 | 222.1 | 220.1 | 0.56 |
| `sketch` | undetermined | 318.1 | 317.6 | 146.3 | 0.66 |
| `sudoku` | undetermined | 2116.5 | 2101.4 | 130.6 | 1.17 |
| `tetris` | undetermined | 261.9 | 260.6 | 123.2 | 1.40 |
| `triangle_solver` | safe | 362.4 | 369.8 | 111.8 | 15.11 |

The only verdict changes were in the two target projects. Both had zero definite or unverified leaks. Ordinary diagnostics matched the baseline in 21 packages. In `react_time`, recognizing the formatter’s borrowed result removed the three unverified findings.

A separate six-run comparison isolated the label change in `react_time`. With the final compiler, a plain check took 108.5 ms with Raylib’s formatter and 114.8 ms with the allocating formatter. The compiler scanned 20 and 23 source files respectively. Before the numeric-call shortcut, the Raylib version scanned 60. A changed SDK wrapper, a reference-bearing argument or an argument expression with a slice write still gets the ordinary permission checks.

## Regression coverage

All 284 selected compiler regression tests and 149 Rust unit tests passed. The new cases exercise promoted fields, generic calls with different storage, side effects in switch expressions, early exits during drawing, and an attempt to delete Raylib’s borrowed text. A modified SDK wrapper invalidated the formatter contract as expected.

Both applications built in checked, assertion-disabled and unchecked release modes. Triangle solver produced identical output in all three. A headless reaction-label test produced `Your time: 126 ms` for 125.75 ms in each mode. The interactive game was not exercised.
