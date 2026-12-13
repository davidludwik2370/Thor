# Lifetime findings covered by the entry proof

December 10, 2026. The ordinary shell compiler ran both plain vet and detailed JSON vet on the same 22 local projects on macOS arm64. The two reporting modes agreed in every project. No project sources or proof search limits changed.

The current sources produced 17 safe verdicts, 5 undetermined, and 0 unsafe. Unverified lifetime findings fell from 71 to 27. All 26 possible leak findings remain. There were 0 definite leaks.

| Project | Verdict | Lifetime findings before | Lifetime findings after | Possible leaks |
| --- | --- | ---: | ---: | ---: |
| `15_puzzle` | safe | 17 | 6 | 6 |
| `ascending_primes` | safe | 0 | 0 | 0 |
| `big_num_demo` | safe | 0 | 0 | 0 |
| `bin_tree` | safe | 27 | 0 | 2 |
| `circles_on_dots` | safe | 1 | 1 | 1 |
| `Dijkstra` | safe | 5 | 3 | 3 |
| `double_bet` | safe | 0 | 0 | 0 |
| `empty` | safe | 0 | 0 | 0 |
| `hilo` | undetermined | 0 | 0 | 0 |
| `hilo_test` | undetermined | 0 | 0 | 0 |
| `life` | safe | 0 | 0 | 0 |
| `md5` | safe | 4 | 0 | 1 |
| `othello` | safe | 1 | 1 | 1 |
| `poker` | undetermined | 5 | 5 | 5 |
| `poker_pmap` | undetermined | 4 | 4 | 4 |
| `pythagorean_tripples` | safe | 0 | 0 | 0 |
| `react_time` | safe | 0 | 0 | 0 |
| `sandbox` | safe | 0 | 0 | 0 |
| `sketch` | undetermined | 5 | 5 | 1 |
| `sudoku` | safe | 2 | 2 | 2 |
| `tetris` | safe | 0 | 0 | 0 |
| `triangle_solver` | safe | 0 | 0 | 0 |

The current `bin_tree` had also started using `or_panic` during arena initialization and UTF-8 conversion. Vet now checks those forms, discarded range values and local declarations marked `@(unused)`. It still checks the initializer of an unused local. The two possible leaks point to the node allocation in `attach_rune` and row growth in `fill_tree`. The entry proof checks whether those allocations are valid when accessed or released. The leak analysis separately asks whether ownership or eventual reclamation has been established.

The 13 remaining lifetime notices in safe projects are procedure-wide budget notices. An exact source location identifies where each analysis stopped, but checking that one operation cannot discharge the rest of a procedure. The other 14 lifetime findings occur in projects with an undetermined verdict.

## Timing

Across all 22 projects, the median total elapsed time for warm vet was 8.87 s before and 8.86 s after. One warm-up and three measured rounds alternated binary order by project. Both binaries used the same source tree, SDK, and flags. These are local wall-clock measurements.

## Follow-up on arena cleanup

A later run on the same 22 projects removed both possible leaks in `bin_tree`. The entry proof now follows the allocator into `attach_rune` and `fill_tree` and checks that the owning arena is destroyed on every normal exit. Removing the matching deferred destruction in separate copies brought each warning back. All 22 verdicts and all other findings stayed the same. The search limits were unchanged.
