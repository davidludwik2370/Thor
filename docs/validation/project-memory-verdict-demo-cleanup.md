# Demo ownership and cleanup

December 12, 2026 · macOS arm64

The checked [walkthrough](../../examples/demo/demo.thor) had six possible leaks and one cleanup budget stop. All six were false positives. The application already released each independent owner. No changes to the example or search limits were necessary.

| Original line | What vet needed to follow |
| --- | --- |
| 1249, 1250 | Two independent clones of the same input string become elements of the returned slice. |
| 1257 | The caller takes ownership of the returned record, including its title, both labels, and both slice buffers. A separate deep copy needs its own cleanup. |
| 1267 | The procedure updates an element in a defer. The caller owns the slice after that update and destroys the reconstructed result. |
| 1273 | Four zero-sized elements have a logical length but no backing allocation in the serialized result. |
| 1729 | Each reconstruction owns its own numeric record and row storage. Destroying one leaves the other live. |

## Runtime check

In a disposable copy, a tracking allocator wrapped the default allocator before the first section. After each of the 26 sections returned, the live byte count and bad free count were both zero. The checks covered a normal run, `-disable-assert`, and `-o:speed -disable-assert -no-bounds-check -no-type-assert`. This observes executed paths and allocations through that allocator. It does not establish cleanup for arbitrary inputs or other allocators.

In a second run, sampling the same counter immediately before and after each deferred `pure.destroy` gave the following deltas. All three build configurations agreed. Each row also had an independent vet-only test on a fresh copy with that cleanup removed.

| Defer line | Binding | Bytes released | Possible leak with this cleanup removed |
| --- | --- | ---: | --- |
| 1314 | `runtime_log` | 79 | Yes |
| 1328 | `independent` (log) | 79 | Yes |
| 1342 | `compiled` | 88 | Yes |
| 1352 | `automatic` | 88 | Yes |
| 1362 | `finished` | 24 | Yes |
| 1368 | `slots` | 0 | No |
| 1579 | `independent` (numeric field) | 256 | Yes |
| 1795 | `first` | 696 | Yes |
| 1796 | `second` | 232 | Yes |

The two numeric results began with the same values. The first was modified before cleanup. Byte counts depend on the allocator and target. Tests check ownership and outstanding storage without hard-coding byte counts.

Removing the cleanup at 1314 or 1352 also blocked the proof from `main`. In those two variants, unrelated numeric cleanup notices remained visible because the project proof was incomplete. In the unmodified walkthrough, vet verified the cleanup without spending the caller's budget walking every isolated section again.

## Scope and cost

With the checked defaults, the demo had zero leak findings, lifetime notices, or cleanup stops. An uncached walk reused 14 isolated calls and used 9,839 lifetime steps, down from 10,739. Search limits stayed unchanged. The static verdict depends on the configuration. With `-disable-assert`, the standard package startup profile did not apply and 26 possible leaks remained unverified. Adding `-no-bounds-check -no-type-assert` left 30 unverified. The runtime observations above do not lift either restriction.

Two alternating passes compared the previous compiler and candidate on 30 examples and 22 local projects. The warmed pass took 23.36 and 23.32 seconds respectively, including process startup and output. All verdicts stayed the same. All 30 examples and 20 local projects were safe under the access model. The two poker projects remained undetermined.

Possible leaks fell from six to zero. Neither compiler reported a definite leak. The demo's cleanup stop cleared, leaving 19 stops in six local projects. They were `15_puzzle` (6), `Dijkstra` (3), `circles_on_dots` (1), `sketch` (1), `poker` (4), and `poker_pmap` (4). A follow-up pass resolved those stops as described below.

Run the [caller tests](../../tests/test_vet_demo_cleanup.py) and the [whole walkthrough regression](../../tests/test_vet_big_owners.py) with `python3 -m unittest tests.test_vet_demo_cleanup tests.test_vet_big_owners`. To inspect the project result, run `thor vet examples/demo --vet=lifetime,leak --unverified -json-errors`.


## Follow-up on the 19 cleanup stops

The next comparison used the same 30 examples and 22 local projects on macOS arm64. No example or project source changed. The lifetime walker still has 4,096 steps per procedure, 65,536 per project, 512 objects, 64 calls and four loop iterations.

| Projects | Before | After | Evidence |
| --- | ---: | ---: | --- |
| `15_puzzle`, `Dijkstra`, `circles_on_dots`, `sketch` | 11 | 0 | The completed structural proof from `main` also checked ownership transfer, registration of deferred cleanup and release on normal exits. |
| `poker`, `poker_pmap` | 8 | 0 | Vet shared storage descriptions for constant text tables, reused checked helper effects, and matched complete worker creation, join and destruction loops. |

All 30 bundled projects and 20 local projects retained their safe verdict. Both poker programs remained undetermined. Each now reports 13 unresolved lifetime findings, including the provenance of a worker's output map at cleanup. The previous analysis stopped earlier. Neither compiler reported a definite or possible leak. These counts do not certify leak freedom.

Removing one release from a temporary copy of each graphical project restored a cleanup stop. In `sketch` this held separately for draining owned rows, deleting the outer container and unloading the image. The [portable regression tests](../../tests/test_vet_cleanup_limits.py) also cover partial joins, stale aliases, discarded return values, unrelated procedures and configuration changes.

The first alternating pass over all 52 projects took 71.65 seconds before and 74.61 seconds after. The warm pass took 23.11 and 22.97 seconds respectively. These are elapsed times for separate `thor vet --unverified -json-errors` processes, including startup and compile-time evaluation. The first pass used the normal shared cache with fresh output directories. It was not a controlled cold-cache benchmark.

With `--no-cache` on the six affected projects, elapsed time went from 18.48 to 18.64 seconds. Inside those runs, the lifetime pass took 1.27 seconds before and 0.83 seconds after. Total lifetime steps fell from 186,364 to 151,495. The four graphical applications spent about 26 ms more combined in the lifetime pass. Repeated analysis of the poker projects accounted for the savings. These are single paired runs, so small differences may be timing noise.
