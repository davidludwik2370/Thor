# Cost of the default memory-safety verdict

On macOS arm64, plain `thor vet` produced the same verdict on every compilable entry as the [previous explicit memory-safety run](project-memory-verdict-coverage-2026-12-06.md). The comparison used release builds of the compiler immediately before and after enabling the verdict by default. Both ran the full set of ordinary vet checks.

| Inputs | Entries | Safe | Unsafe | Undetermined | Existing compile errors | Median time in verdict analysis |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Local Thor packages | 22 | 2 | 0 | 19 | 1 | 0.52 ms |
| Thor ports of 22 upstream repositories | 160 | 2 | 0 | 143 | 15 | 0.16 ms |

Each upstream entry is one package and option set from the integration manifest, including native test entry points. Every ordinary exit status and every lint's severity, code, source position and message matched the baseline. The timing column covers only entries that compiled. The most expensive verdict took 15.47 ms locally and 25.61 ms upstream. Regression fixtures exercise the unsafe trace and exit code 3. Plain vet now uses this exit code whenever it proves an unsafe path.

## End-to-end warm vet

Each compiler ran plain-text `thor vet` once to warm the project, followed by eight timed runs. The two binaries alternated order on each pair and used the same shared compiler cache. The timings include process startup, Thor and Odin checks, and diagnostic output. Source restoration and regression tests ran outside this timing window.

| Local package | Previous median | New median | Change | Median time in verdict analysis |
| --- | ---: | ---: | ---: | ---: |
| `empty` (hello world) | 147.5 ms | 158.6 ms | +7.5% | 10.08 ms |
| `pythagorean_tripples` | 191.2 ms | 202.5 ms | +5.9% | 9.78 ms |
| `poker_pmap` | 826.3 ms | 825.2 ms | −0.1% | 0.39 ms |

The two safe packages validate the SDK sources used by the proof on each invocation. That accounts for most of their roughly 11 ms increase. On `poker_pmap` the verdict was undetermined and the change in total time was within run-to-run variation.
