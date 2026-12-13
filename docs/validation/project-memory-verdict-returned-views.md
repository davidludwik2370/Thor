# Proving returned slice views

This extends the [single-threaded project verdict](../lifetime-vet.md) to ordinary procedures whose result borrows storage from one or more arguments.

```thor
tail :: proc(xs: []int) -> []int { return xs[1:] }

main :: proc() {
    backing: [4]int
    view := tail(backing[:])
    view[0] = 8  // writes backing[1]
}
```

The original probe now verifies. The summary for `tail` says its result borrows its first argument. Each call checks its actual arguments. A summary can forward another helper’s result or return different arguments on different branches. When the caller keeps the result, vet binds its aliases to all of those possible owners. Writing through the result requires writable backing on every alternative.

| Case | What vet establishes |
| --- | --- |
| Two calls to the same helper | Each result borrows its own actual arguments. The cache holds formal parameter indices. |
| A helper ignores one parameter | All argument expressions still have to be safe to evaluate. Only parameters that can back the result acquire a borrow. |
| A checked heap read after deleting the owner | Where the execution checker can reach the read, it reports **unsafe** with the release and access in the trace. |
| A dynamic array grows before the last read of its view | The structural proof cannot promise that the old storage survives relocation. This can yield **undetermined**. |
| Growth after the last use, or growth of an unrelated array | The outstanding borrow does not prohibit that operation. Uses on a loop back edge count. |

The summary covers a single flat slice result, concrete inline element types, numeric and Boolean inputs, checked slicing, local names, direct forwarding and conditional returns. It relies on native checked indexing and slicing. It does not claim a runtime index is in bounds or that the program never traps. Recursive summaries, stored or escaping headers, arbitrary effects and results containing pointers or other slices remain outside this proof. Other applicable proofs can still establish a verdict. Work and nesting limits are unchanged. Alternatives above the 64-origin bound are declined without dropping any potential owner.

The [regressions](../../tests/test_project_returned_views.py) include a matrix varying possible origins, which array grows, and growth before and after a read. They check forwarding, aliases, scope, loop back edges, immediate consumers, cleanup and an unsafe release trace. A native test also checks which original array was updated with assertions enabled, disabled and in optimized unchecked code. Only checked builds receive the project safety verdict.

## Local validation

The ordinary `thor vet` command on macOS arm64 verified 18 of the 22 local projects, including `sketch`. The four worker projects (`hilo`, `hilo_test`, `poker` and `poker_pmap`) stayed undetermined. Uncached and warm runs matched on verdicts, leak counts and budget stops. The historical map, cycle and callback probes also remained undetermined.

With the same sources and SDK, warm plain vet across the 22 projects took 9.07 s before and 9.03 s after. Each compiler received one warmup and two measured runs per project in alternating order. The totals sum per-project medians. This sample showed no measurable slowdown.
