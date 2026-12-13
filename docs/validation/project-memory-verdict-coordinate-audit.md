# Coordinate unpacking and the memory-safety checks

## What vet proves

In 15 Puzzle, `FINAL_COORDS` is an immutable array of sixteen two-element `i8` arrays. For `xf, yf := **FINAL_COORDS[activeTile]`, the index must be safe to evaluate, the array must be live, and each result must be a reference-free copy. Odin enforces the number and types of the results. Its checked index either selects one row or traps before reading it. This proof needs no assumption about the runtime value of `activeTile`. An unchecked build cannot use it for a project safety verdict.

The original game startup followed by the unpack and a board write now verifies. The full game remains undetermined. It passes the unpack and reaches the structural work limit in `relocate` at `move(g, {0, 3})` on line 269. Starting directly at `relocate` with the same window and board exercises a different path and reaches the unmodeled call to `strings.fields(TEST_BOARD)` inside the nested input handler. These are distinct reasons obtained from distinct entry paths.

## Generality review

| Layer | Evidence it uses | Boundary reviewed |
| --- | --- | --- |
| Regular builds, including `#run` | Resolved field types, borrow permissions, owner origins, cleanup and control flow for the executable `fn` specialization | Inputs must be valid when passed. Returning a borrowed field still requires an independent owner. Functions whose effects cannot be proved within the checker’s limits are rejected. |
| Scoped owners in `fn` and `proc` | The lexical owner and the references in aggregate fields, including values passed to inspectable helpers | A copied value can outlive its container if it has independent storage. A scoped reference in a returned field escapes. Array elements with ambiguous identity can share possible owners. |
| Procedure lifetime and leak lints | Allocation identity, subobject paths, release sites, joins, deferred operations and bounded procedure summaries | A warning in a procedure can identify a genuine invalid read without establishing a feasible trace from `main`. Leak counts are independent of the memory-safety verdict. |
| Whole-project verdict | Reachable startup, checked accesses, concrete witnesses, and structural proofs of helper effects and loop invariants | A concrete violation requires a feasible path. The structural proof can establish safety for every checked choice without enumerating coordinates. Unknown effects, unchecked configurations and exhausted budgets remain undetermined. |
| Libraries and cached results | Resolved native operations, reviewed SDK sources and target-specific contracts. The lifetime cache keys include sources, compiler revision, target, flags and frontend inputs. | File, formatting, window and thread operations have different access and retention contracts. An unrelated procedure with the same name cannot inherit one. |

The review covered the build-time, lexical, lint and project checkers and their shared type and call resolution. Searching the project proof for game and procedure names found no dispatch keyed to the example projects. Testing equivalent programs across the different checkers did uncover discrepancies.

- A pure function using `expand_values(record)` rejected returning a borrowed slice from the second field. The prefix spelling could previously lose that field’s origin. Both now project the field and retain its permissions. Tests include a generic record, an explicitly cloned result, a pointer to a live local and parenthesized expressions.
- Scoped-owner checking could lose an owner when a record containing its slice was unpacked. It now follows the projected owner into a binding or a directly resolved positional helper. The lifetime lint also projects individual record fields and array indices. Tests release either of two independent allocations, unpack a record or an array, and check both possible reads. Only reading the released allocation produces a lifetime diagnostic.
- An unnamed result is represented in the frontend by a synthetic underscore. Reading its source span as a variable name could create duplicate bindings in a helper returning `(i8, i8)`. The structural checker now counts unnamed results without introducing local bindings.
- The formatted-buffer proof used decimal source text for some capacities and slice ends. It now uses the bounded integer evaluator for constants and checked arithmetic, including a proven positive reserve subtracted from the length of the same buffer. A write that may consume the entire buffer still requires an independent termination proof.

The regressions vary the spelling, fields, arity, index, result destination and ownership. They exercise borrowed slices, shadowed operations, an effectful index and disabled bounds checks. Native coordinate tests check all sixteen positions and count operand evaluations with assertions enabled, assertions disabled and unchecked release flags. [Project verdict tests](../../tests/test_project_memory_verdict.py), [field projection tests](../../tests/test_struct_padding.py), [owned results](../../tests/test_fn_result_ownership.py), [scoped owners](../../tests/test_scoped_owners.py)

The targeted Python suites passed all 975 tests, including generated ownership cases and TLS diagnostics. All 149 Rust library tests passed.

**Remaining precision limits.** A reference-bearing expansion can have valid lifetimes, but checking its types alone cannot certify a project. The lifetime lint can distinguish the projected fields in cases where the whole-project interpreter still cannot model the aggregate. Helper calls with unresolved targets or argument mappings can retain several possible owners. The NUL proof covers its reviewed writers and format verbs. Arbitrary native effects, concurrency and longer input-dispatch paths still need separate evidence. The existing search limits apply throughout.

## Verdicts and timings

Both release compilers checked the same 22 projects with Odin `8169255b9` on macOS arm64. The table sums warm wall-clock medians for the 21 projects that compile. Each project had a warmup and six alternating-order measurements of old vet, new vet and plain check. Detailed vet had its own warmup and four balanced measurements.

| Command | Before | After | Change |
| --- | ---: | ---: | ---: |
| `thor vet` | 8.761 s | 8.734 s | -0.3% |
| `thor vet --unverified` | 8.777 s | 8.746 s | -0.4% |

Plain `thor check` totaled 3.633 s on the same 21 projects. The median added time for `thor vet` relative to `thor check` was 147.6 ms per project.

The median per-project difference for ordinary vet was -1.3 ms.

All 22 verdicts and exit codes matched the preceding compiler. Twelve projects verified, nine were undetermined, and `ascending_primes` had a source compilation error with both compilers. Definite and unverified leak counts and unsafe traces also matched. Four existing budget diagnostics in 15 Puzzle cover slightly different source spans on the same two lines (106 and 133). Their messages, counts and severity matched.

| Project | Previous verdict | Current verdict | Previous vet (ms) | Current vet (ms) |
| --- | --- | --- | ---: | ---: |
| `15_puzzle` | undetermined | undetermined | 639.1 | 626.4 |
| `ascending_primes` | compile-error | compile-error | 209.5 | 206.2 |
| `big_num_demo` | safe | safe | 156.7 | 157.1 |
| `bin_tree` | undetermined | undetermined | 391.1 | 397.3 |
| `circles_on_dots` | safe | safe | 256.3 | 256.6 |
| `Dijkstra` | undetermined | undetermined | 285.1 | 284.9 |
| `double_bet` | safe | safe | 154.9 | 153.4 |
| `empty` | safe | safe | 154.1 | 151.7 |
| `hilo` | undetermined | undetermined | 237.6 | 235.3 |
| `hilo_test` | undetermined | undetermined | 191.5 | 192.6 |
| `life` | safe | safe | 263.9 | 265.2 |
| `md5` | safe | safe | 284.8 | 279.9 |
| `othello` | safe | safe | 265.6 | 263.1 |
| `poker` | undetermined | undetermined | 1110.6 | 1106.7 |
| `poker_pmap` | undetermined | undetermined | 786.5 | 784.2 |
| `pythagorean_tripples` | safe | safe | 193.2 | 197.4 |
| `react_time` | safe | safe | 123.9 | 123.3 |
| `sandbox` | undetermined | undetermined | 220.3 | 221.8 |
| `sketch` | undetermined | undetermined | 311.5 | 311.6 |
| `sudoku` | safe | safe | 2104.6 | 2098.9 |
| `tetris` | safe | safe | 264.8 | 263.5 |
| `triangle_solver` | safe | safe | 364.7 | 362.9 |
