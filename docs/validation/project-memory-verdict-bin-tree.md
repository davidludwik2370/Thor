# Arena-backed tree verification

On the checked macOS ARM64 target, ordinary `thor vet` verifies the local `bin_tree` executable from `main`, including both renders and inversion. The program now checks the optional allocation error from `new(Node)` before writing the first field. It uses the same tree and rendering implementation. The original and guarded programs printed identical output in checked, assertion-disabled and unchecked release runs.

The proof follows the allocator chosen in each scope, the identities of records and links, and the independent lifetimes of a matrix’s row headers and scalar buffers. A private arena released on procedure exit permits a bounded proof of forward and reverse row loops. A local dynamic worklist can be moved to replace a deleted owner. Iterating that worklist prevents releasing or growing it while the elements are borrowed. The loop proof checks the bounded allocation size and all branches, including unsuccessful allocations, without enumerating each possible row length.

Resetting the outer arena and directly reading a child field gives an unsafe trace and exit code 3. Resetting it immediately before the recursive renderer leaves the project undetermined because vet cannot establish which computed subtree argument is evaluated first on that failing path. Resetting the row arena, growing a worklist while traversing it, and dropping the checked node allocation all lose the safe verdict. These variants were vetted without executing their invalid operations.

The final build passed 661 lifetime and project-verdict regression tests with no skips, 151 Rust library tests and seven assertion-hygiene tests. An earlier native narrowing test encountered an Odin code-generation crash. It passed on three isolated retries and on the final regression run.

## Scope and local project results

Subsequent runs discharged all 29 procedure findings. See the [lifetime and arena cleanup results](project-memory-verdict-covered-lifetimes.md#follow-up-on-arena-cleanup) for the current counts.

The project has no unresolved entry-point proof obligations on this configuration. At the time of this first run, the separate procedure lints reported 27 unverified lifetime findings and two unverified leak findings. The lifetime lints analyze procedures without all the call-site facts from this particular `main`. The project verdict makes no claim of leak freedom. Vet retains its structural limit of 4,096 steps, its maximum of 32 concrete executions with 16,384 steps each, and its nesting limit of 80.

Plain and detailed vet agreed across all 22 projects. Only `bin_tree` changed verdict. Of the 22, 17 were safe, none were unsafe, and five remained undetermined — `hilo`, `hilo_test`, `poker`, `poker_pmap`, and `sketch`.

Both optimized native executables vetted identical source files using the same checkout and SDK, with identical command-launch overhead. Timings below are medians of four warm plain-vet runs per executable and project, alternating command order after warmup. The corpus total sums the per-project medians.

| Project | Previous vet | Updated vet | Change |
| --- | ---: | ---: | ---: |
| bin_tree | 0.391 s | 0.429 s | +9.7% |
| All 22 projects | 9.204 s | 9.218 s | +0.1% |
