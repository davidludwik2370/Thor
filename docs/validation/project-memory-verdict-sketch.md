# Verifying sketch and other single-threaded applications

On macOS arm64, the checked entry point of the local drawing application `sketch` moved from **undetermined** to **safe**. The proof uses the existing 4,096-step structural budget. It applies to the selected build and reviewed libraries. An enabled bounds check can terminate execution safely. The verdict does not promise the program never traps, always saves the drawing, or reclaims every allocation.

## What made the proof possible

| Operation | Evidence required |
| --- | --- |
| Read a palette or geometry table | The resolved element type is an inline value in the reviewed Raylib package. An identical spelling in user code grants no such contract. |
| Draw from an undo history | The collection owns its entries and their buffers. Read-only helper parameters borrow them for one call. A loop can read a slice or iterate in reverse without a proof for each element. Appending through an active borrow is outside this contract. |
| Transfer or destroy a recorded stroke | Check the actual helper bodies. After a successful tail transfer, the old entry must cease to own the buffer. Analyze append failure separately. A deferred traversal may release conditional, disjoint fields and clear the collection. |
| Resize and redraw | Create a replacement within checked dimensions, check that exact target, then swap. The app preserves the old canvas when allocation fails and releases the partial target. The successful path releases the old target. Texture and screen drawing passes each close before the next begins. |
| Save the canvas | Validate the readback. Its color pointer and its pixel count describe the same live RGBA8 image. Flip complete rows in place. The export filename borrows a live caller buffer with space reserved for a terminator. Other raw buffers have no implicit pixel or string contract. |

The in-place flip avoids relying on Raylib's allocating [`ImageFlipVertical` implementation](https://github.com/raysan5/raylib/blob/6.0/src/rtextures.c). A native smoke test drew two colors into a hidden 8 × 6 render target, exported and reloaded a PNG, and checked all 48 pixel colors and both dimensions. The application's tracking-allocator, row-flip and filename tests also ran in checked, assertions-disabled and optimized unchecked builds. The memory-safety verdict itself is for the checked build.

The verifier regression suite includes a different record layout and helper names. It checks successful transfers alongside missing or wrong pops, double cleanup, stale borrows after growth, wrong image extents, invalid and released handles, and replacement buffers without space for a terminator. Negative cases are only passed to vet. A rejected proof can report undetermined without implying an observed unsafe execution.

## Local results

Of the 22 local entry packages, 18 now verify, four are undetermined, and zero report unsafe. The four remaining projects use workers: `hilo`, `hilo_test`, `poker`, and `poker_pmap`. They also contain other proof gaps. In `sketch` the independent lifetime and cleanup passes both reach their budget at the pen-size label. The whole-program proof completes, and the leak counts are zero definite and zero possible. Disabling bounds checks makes the project verdict undetermined.

With the same sources and SDK, warm plain vet across all 22 projects took 8.99 s before and 9.02 s after (+0.3%). Sketch alone went from 326 to 340 ms. Each compiler had one warmup and two timed runs per project, in alternating order. The total sums per-project medians. This is a small local timing sample. Uncached and warm runs agreed on every verdict and cleanup count.

## What remains for broader coverage

[Four additional single-threaded programs and their exact vet results](project-memory-verdict-sketch-probes.json) illustrate limits independent of graphics, threading, external code or custom allocators. At the time of this run, all four compiled and gave an undetermined verdict. All four now verify, including the [returned slice view](project-memory-verdict-returned-views.md), [map of slices](../lifetime-vet.md#map-entries-and-aliases), [cyclic nodes](../lifetime-vet.md#cyclic-record-graphs) and [callback table](../lifetime-vet.md#callback-tables). The [executable probes](../../tests/test_project_map_ownership.py) check the current verdict on all four programs.

| Example | Next useful improvement |
| --- | --- |
| A helper returns `xs[1:]` and the caller writes through that view of a live stack array | Infer and cache which argument backs a returned view, its valid interval, access permissions, and which operations invalidate it. Check those preconditions at each call. |
| A map stores a heap slice at key seven, updates an element, frees it and removes the key | Track ownership per known key or slot, including replacement, extraction and removal. Unknown keys must account for possible aliasing. |
| Two stack nodes point to each other, and a field is updated through both links | Distinguish reachability from ownership. Represent cycles without recursively unrolling each edge, and invalidate dependent facts on writes or release. |
| A loop applies two known callbacks from a table to a live integer | Collect bounded sets of possible targets, check each effect summary, and invalidate the set when an unknown writer can change it. |

Start with result borrows and effects of direct calls. Those summaries can also serve as the common representation for container operations and known callbacks. Then add loop invariants and recursion summaries for facts preserved across iterations, such as a live region or disjoint owners. Measure progress on held-out applications and unsafe variants, including allocator failure. Increasing exploration limits alone does not express any of these facts.

Keep native/runtime trust explicit. A library may implement a safe interface only when its caller meets bounds, lifetime, aliasing or resource-state preconditions. An arbitrary foreign function without a reviewed contract, an unresolved callback and cross-thread access remain outside this guarantee. Even with checked indexing and a single thread, reachable bad accesses can depend on arbitrary program termination. A bounded tool therefore needs an honest undetermined result with a source location.
