# Vet results for MD5 and the Raylib boards

All 22 local packages ran on macOS 15.6 arm64 with Odin `8169255b9`. Nine verified, twelve remain undetermined, and `ascending_primes` still fails the existing checked-function analysis before it can receive a verdict. No package received an unsafe verdict. The three changes were `md5`, `life` and `othello`, each previously undetermined.

## Project fixes

- **MD5** checks both input growth and padding growth. It reserves the delimiter, zero padding and length together after checking that the requested length fits in an integer. The endian routines receive checked four- or eight-byte slices. A successful file open and its deferred close now share a scope. The stdin path borrows its file.
- **Life and Othello** reuse a 96-byte title buffer in the outer block of `main`. Formatting reserves the last byte, and writing NUL at the returned length terminates a shorter replacement. Raylib can retain the pointer until window teardown.
- **Window creation** now checks `IsWindowReady()` before the first use in `15_puzzle`, `Dijkstra`, `circles_on_dots`, `life`, `othello`, `sketch`, `sudoku` and `tetris`. The other six apps still have independent proof obligations.

Ordinary lint diagnostics matched between release compilers on all 22 corrected projects.

## Timing

Both release compilers used the corrected project sources. Each package had one warmup and six serial measurements per command, rotating old vet, new vet and new check through every possible order. The verdict-stage column comes from a separate profiled invocation and includes SDK identity verification where applicable.

Across the 21 compilable projects, the sum of median vet times went from 8.849 s to 8.934 s (+1.0%). The median per-project difference was +1.7 ms. Compared with plain check, the median additional cost of full vet was 149.9 ms.

| Project | Verdict | Previous vet (ms) | Current vet (ms) | Plain check (ms) | Current verdict stage (ms) |
| --- | --- | ---: | ---: | ---: | ---: |
| `15_puzzle` | undetermined | 670.2 | 671.1 | 317.9 | 0.89 |
| `ascending_primes` | compile-error | 207.8 | 210.3 | 208.0 | — |
| `big_num_demo` | safe | 156.5 | 158.7 | 141.6 | 11.28 |
| `bin_tree` | undetermined | 399.8 | 400.4 | 188.3 | 0.14 |
| `circles_on_dots` | undetermined | 251.1 | 251.8 | 243.3 | 1.03 |
| `Dijkstra` | undetermined | 292.6 | 288.0 | 138.1 | 1.53 |
| `double_bet` | safe | 156.5 | 158.2 | 142.7 | 12.30 |
| `empty` | safe | 154.5 | 155.6 | 138.1 | 11.30 |
| `hilo` | undetermined | 245.7 | 250.1 | 122.3 | 0.16 |
| `hilo_test` | undetermined | 195.0 | 194.8 | 186.3 | 0.12 |
| `life` | safe | 262.1 | 276.1 | 123.8 | 19.39 |
| `md5` | safe | 285.2 | 294.4 | 136.4 | 10.34 |
| `othello` | safe | 255.6 | 275.4 | 124.3 | 17.62 |
| `poker` | undetermined | 1147.3 | 1146.6 | 323.5 | 0.34 |
| `poker_pmap` | undetermined | 797.5 | 809.9 | 382.9 | 0.43 |
| `pythagorean_tripples` | safe | 196.6 | 199.8 | 180.0 | 9.60 |
| `react_time` | safe | 123.6 | 124.4 | 107.5 | 13.04 |
| `sandbox` | undetermined | 221.6 | 222.6 | 214.8 | 0.65 |
| `sketch` | undetermined | 316.3 | 314.8 | 146.6 | 0.60 |
| `sudoku` | undetermined | 2089.2 | 2103.6 | 131.9 | 1.15 |
| `tetris` | undetermined | 261.7 | 264.1 | 125.0 | 1.19 |
| `triangle_solver` | safe | 370.3 | 373.4 | 112.0 | 15.11 |

The structural proof retains 4,096 steps. The execution search retains 32 paths, 16,384 steps per execution and nesting depth 80. A verified project pays the final source-identity check. A verified Raylib project also checks the selected local archives.

## Regression coverage

All 339 selected compiler regressions and 149 Rust unit tests passed. Tests cover failed opens, borrowed file cleanup, resize failure, relocation with a live view, undersized native byte spans, fixed-capacity boards containing reference fields, shadowed or escaping storage, and frame exits that skip `EndDrawing`. The title tests check shorter replacements and truncation through a retained pointer.

The nine changed projects built in checked, assertion-disabled and unchecked release configurations. For each build of MD5, 18 inputs through stdin and 18 through a file matched Python `hashlib.md5`. The cases straddled 56- and 64-byte padding boundaries and the 16 KiB read boundary. A missing file produced an error. Separate runs with Odin’s nil allocator exercised both allocation failures in all three configurations. The window applications were build-tested, and the title buffers were exercised headlessly. Interactive gameplay was outside this run.

Leak reporting remains independent. MD5 and Othello each retain one unverified leak finding and zero definite leaks. Life has neither.
