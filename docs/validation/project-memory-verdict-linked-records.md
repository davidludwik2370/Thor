# Vet verification of sandbox, 15_puzzle and Dijkstra

All three previously returned `undetermined` and now return `safe` on the checked macOS ARM64 target and reviewed SDK. The same 22 local sources yielded 16 safe and six undetermined verdicts. Project leak counts and the ordinary vet diagnostics matched the baseline on every project. The three newly verified projects still have separate unverified leak findings (one in sandbox, six in 15_puzzle and three in Dijkstra).

| Project | What completed the proof |
| --- | --- |
| sandbox | Read-only zipped columns may have different lengths. Vet follows known checked callbacks, a pointer returned to static integer storage and scoped formatted strings. |
| 15_puzzle | The checker reuses scalar reads and completed recursive helper proofs under their required facts, verifies omitted defaults and follows a builder's backing allocation into the returned string. |
| Dijkstra | Board slots have stable addresses across queue growth. Vet tracks initialized queue elements, nullable links, and a guard on the exact link read by a helper. The drawing proof checks the window phase, bounded polygon side counts, label capacity, font sizes and the static title. |

## Regression checks

The project-memory and related compiler suites passed 197 tests. The Rust library passed 151 tests. The native record and builder fixture ran in checked, assertion-disabled and unchecked release modes. Vet still requires bounds checks for a safe project verdict. The structural limit is 4,096 steps, with at most 32 concrete executions of 16,384 steps each and a nesting limit of 80.

Separate copies of the real Dijkstra program lost their safe verdict when the parent guard, queue-slot initialization or window-ready check was removed, or the numeric label buffer was reduced to two bytes. Destroying the builder before returning its backing storage also prevented 15_puzzle from verifying.

In sandbox, inserting a freed-slice read before the first unsupported execution step produced `unsafe`, a trace, and exit code 3. Placing the same error later in the existing program produced a definite local lifetime diagnostic and an `undetermined` project verdict. The execution proof lacks a feasible path through that entire prefix. Neither mutation was executed.

## Timing

Both optimized executables vetted the same sources using the same SDK and warm cache. After warmup, each project was measured six times per command, balancing the order of old vet, new vet and check. Values below are medians in milliseconds. The totals sum those medians. Baseline executable SHA-256 `45a8f35a3680ab52841112810f801ca5cb5a56d802cabe4887dbfa13c7496d11`.

| Project | Previous verdict | Current verdict | Previous vet | Current vet | Current check |
| --- | --- | --- | ---: | ---: | ---: |
| poker_pmap | undetermined | undetermined | 779.9 | 797.3 | 375.5 |
| 15_puzzle | undetermined | safe | 650.5 | 663.6 | 306.7 |
| Dijkstra | undetermined | safe | 296.6 | 314.9 | 140.4 |
| ascending_primes | safe | safe | 274.3 | 272.4 | 255.1 |
| big_num_demo | safe | safe | 156.9 | 159.4 | 143.9 |
| bin_tree | undetermined | undetermined | 397.1 | 393.6 | 189.8 |
| circles_on_dots | safe | safe | 250.8 | 251.2 | 233.5 |
| double_bet | safe | safe | 153.0 | 156.0 | 141.1 |
| empty | safe | safe | 152.2 | 149.2 | 135.5 |
| hilo | undetermined | undetermined | 237.6 | 235.4 | 118.8 |
| hilo_test | undetermined | undetermined | 193.6 | 190.4 | 179.6 |
| life | safe | safe | 259.8 | 259.9 | 117.7 |
| md5 | safe | safe | 278.9 | 278.6 | 129.4 |
| othello | safe | safe | 255.6 | 255.3 | 116.6 |
| poker | undetermined | undetermined | 1083.7 | 1084.8 | 311.9 |
| pythagorean_tripples | safe | safe | 193.6 | 192.3 | 173.3 |
| react_time | safe | safe | 120.3 | 120.6 | 103.5 |
| sandbox | undetermined | safe | 214.7 | 225.8 | 207.0 |
| sketch | undetermined | undetermined | 298.1 | 300.3 | 139.6 |
| sudoku | safe | safe | 2073.9 | 2085.1 | 129.2 |
| tetris | safe | safe | 253.8 | 260.3 | 112.7 |
| triangle_solver | safe | safe | 357.9 | 357.4 | 106.8 |
| **Total** | | | **8932.8** | **9004.0** | **3867.6** |

Plain vet changed by +0.80% across the corpus. Detailed vet, measured with four alternating samples per executable, totaled 9.027 s before and 9.012 s after. These measurements include native checking, normal lint passes and project verification. They describe this machine and workload.
