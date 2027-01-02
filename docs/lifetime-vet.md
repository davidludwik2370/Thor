# Lifetime and leak checks in Thor vet

`thor vet` includes `lifetime` and `leak`, alongside the convention checks.
Select them independently when useful:

```sh
thor vet --vet=lifetime,leak
thor build --vet=lifetime,leak
```

Vet reports definite findings as warnings; build with `--vet` treats them as
errors. Unverified findings are summarized as nonfatal information by default.
Ordinary builds do not run this analysis. These checks add
no runtime instructions, allocation tracking, destructors, or ownership changes.
`--apply` does not add deletes, change ownership, or insert acknowledgements.

## Using contract diagnostics

Run `thor vet --unverified` to see source excerpts, calls and explanations.
On a recognized recursive borrow, conditional insertion or callback, read
the proposed contract and follow its note to the declaration. The compiler
checks the clause against the implementation and checks the obligations at
calls. For worked examples, see [reading a contract diagnostic](vet-capabilities.md#reading-a-contract-diagnostic).

`thor check --vet=lifetime,leak` and builds with the same checks can reuse a
successful contract check for a local notice. Every contributing operation
must be covered. A possible leak additionally needs evidence for its exact
allocation. A check that allowed an unrelated owner to escape cleanup
cannot remove a leak notice. Definite findings, unrelated operations,
callback-specific proof obligations and budget stops keep their own checks.
This evidence comes from the current sources, even on a lint cache hit.
The local check cannot award a project verdict.

## Checked project verdict

Start with [what vet can verify](vet-capabilities.md) for the tested minimum,
common reasons a proof stops and examples of how to keep an owner live.

Run `thor vet .` on the executable's entry package. It prints the verdict, shows the source trace for an unsafe result, and gives a count for an undetermined result. Use `--unverified` to see the individual reasons. Leak findings are separate. This analysis adds no instructions to the program.

A completed proof from `main` can discharge a procedure-level lifetime notice for the same operation and call sites. Findings in unvisited code, from a broader analysis limit, or without matching evidence stay visible. A partial proof never removes findings. Possible leaks have their own summary line, even when memory safety is `safe`. Use `--unverified` to see the relevant operations. If a procedure or project runs out of cleanup analysis budget, vet reports a separate **Cleanup analysis incomplete** count. The location is where analysis stopped. Zero possible leaks with a budget stop still leaves cleanup unverified. JSON retains the combined count and separate lifetime and leak counts in `unverified.categories`. The [22-project comparison](validation/project-memory-verdict-covered-lifetimes.md) shows which findings remained after matching proof evidence.

A procedure budget stop can be resolved by the structural check from `main` when it covers every contributing procedure and independently accounts for its owners. For example, it checks that a deferred delete refers to the original binding and runs on every normal exit. A collection of owned rows needs both a drain and an outer release. A builder returned as a string transfers the obligation to the caller. Missing registration, an uncovered caller, an unsupported ownership pattern or an exhausted project budget leaves the check incomplete.

Vet can also check a group of worker handles together when a loop fills every slot, each worker receives its own output slot, and the program joins the whole group and destroys each handle. Partial joins, overwritten slots and escaping handle aliases require individual analysis. Worker cleanup alone cannot establish single-threaded access safety.

A possible allocation leak can also be discharged when vet follows the allocation from `main` and proves that its owning growing arena is destroyed on every normal exit where it allocates. This includes inherited allocators in helpers and backing storage for dynamic rows. A heap-backed call at the same site, destruction of a different arena, or an unverified caller keeps the notice. Resetting a growing arena alone can retain its first backing block. Definite leaks and resource-cleanup obligations remain separate.

A proven unsafe path exits 3. Safe and undetermined verdicts exit 0 when the other checks pass. Compiler errors and promoted lint errors take precedence. For CI that requires a proof, run `thor vet . -json-errors`, check that the exit status is 0, and require the JSON object on stderr to contain `memory_safety.verdict == "safe"`.

A read-only `vet` invocation with an explicit `--vet=CHECKS` selection includes the verdict when both `lifetime` and `leak` are selected. Correction runs (`--apply` and `--ask`) retain their own diagnostics because edits can change the checked source. Run `thor vet` afterwards for a verdict on the saved result. Build, check, run, test and publish retain their existing lint behavior.

`thor vet --vet=leak` uses the same evidence from `main` to check cleanup. It reports leaks and cleanup budget stops only. For a script that needs both the access verdict and the cleanup counts, use `thor vet --vet=lifetime,leak -json-errors`. Check `memory_safety.leaks.definite`, `memory_safety.leaks.unverified`, and `memory_safety.cleanup_budget_stops` separately. Zero counts mean vet found no outstanding cleanup in the code it modeled. Suppressed diagnostics and operations outside the model still need review.

| Verdict | Evidence required | Exit from `thor vet` |
| --- | --- | --- |
| **safe** | Every modeled path from startup through exit has valid memory accesses and cleanup operations, or terminates with a checked trap. | 0 |
| **unsafe** | A feasible path from `main` reaches an invalid access or release. Each step in the witness links to its original source location. | 3 |
| **undetermined** | At least one reachable operation, entry point, configuration or path lacks a proof. The report names the missing fact and its location when available. | 0 |

For example, the alias below retains the slice header after its backing allocation is released.

```thor
main :: proc() {
    values := make([]int, 2)
    view := values[:]
    delete(values)
    _ = view[0]
}
```

The unsafe trace starts at `main`, selects a successful allocation, binds `values` and `view` to that allocation, then points to the release and the invalid read. Removing the read gives a safe verdict. Removing the release instead leaves a valid read and a separate leak finding. A clean exit and leak freedom are separate questions: a checked trap can stop execution, and leak checks can have unverified ownership paths of their own.

The initial proof follows ordinary direct calls and relative package imports with inspectable initialization. It handles booleans, small concrete integers, default-allocated `[]int`, aliases, slice views, indexed reads and writes, explicit and scoped cleanup, `defer delete`, early returns, conditionals and bounded integer ranges. It explores successful allocations and the empty slice that can follow an allocator failure. For a resolved `fn`, vet can reuse the compiler’s proof for the exact specialization from the same build. The caller must establish that each input is a plain value or a live flat slice. On normal return, a single result can be a plain value or a freshly owned slice or dynamic array of plain elements. Its length and whether the call returns are separate facts. [Function safety contract](fn-memory-safety.md) Unknown boolean results are explored both ways. An abstract outcome alone cannot supply an unsafe witness.

Worker threads with unknown effects or synchronization, unmodeled imported package initialization, native test-runner entry points, foreign calls, unknown callback targets, custom allocators, recursion and unchecked build settings can all leave the verdict undetermined. Each modeled path stops at the first operation whose effects cannot be established. The report also includes the procedure-level lifetime findings that still need a feasible entry path. Checked traps, the compiler, backend, standard runtime and allocator implementations are trusted. The result applies to the selected source, target and flags.

Vet can check one arbitrary iteration of a loop when it proves the same storage is valid at the next iteration. The following rules use that bounded check.

| Pattern | What has to hold |
| --- | --- |
| Fixed arrays and records | Elements and fields contain plain values. A loop can read or update the current element by reference. Package-level numeric and enum-indexed tables, distinct types, direct procedure aliases and immutable tables of string literals can be initialized without running user code. Accessing them has a separate check. |
| Big-number updates | Local Thor `Integer` or `Rational` owners can take part in whole-value arithmetic and parallel assignment such as `a, b = b, a+b`. Each destination must be distinct. Vet recognizes one deferred delete per owner in its declaring block. A helper taking the address of a live logical rational may return a copy of its numerator or denominator when that read is its whole body. Other pointer uses need their own proof. Leak reporting stays independent. |
| Unpacking | `x, y := **rows[i]` and `expand_values(rows[i])` copy components from a live, checked operand. The structural proof uses the resolved field or element types, including for plain instantiated records. It checks effects in the index and requires reference-free components even when a destination is `_`. |
| Direct helper calls | A helper can read or write fields through a live pointer to a plain local, or forward that borrow to another verified helper. Vet checks actual arguments at every call and reuses its result for the procedure body. A promoted field from a `using` parameter is tied to its resolved owner. Generic parameters admit verified plain arguments, and a numeric specialization may convert or return its numeric type. Reviewed scalar math calls such as `math.sqrt_f64` can be reached through constant aliases. For direct recursion with value-only parameters and results, vet checks each recursive call’s arguments and every branch of the body once. Direct or mutual recursion can also preserve a live borrow of concrete, reference-free storage. Each call must prove its arguments and window phase. The proof covers returning paths. Stored pointers, unresolved callbacks and pointer-valued results require other proofs. |
| Package Boolean guards | A direct test of a literal-initialized package Boolean, its negation, or a direct assignment from a Boolean literal can establish its value across a helper call. Only facts shared by all continuing branches survive a join. A helper may invalidate a fact by writing the flag. If an assumed flag can change during a loop, vet checks the repeated code again with unknown flags under the same work budget. |
| Switches | Vet checks the selector, every case match and every result, including each component of a multi-result switch and both alternatives of a ternary. An assignment checks the whole right-hand side before updating any destination. A `break` leaves all destinations unchanged. A terminating arm supplies no values. For `#switch`, only the selected arm contributes result slots. Vet can distinguish an anonymous set discarded into `_` from a named f-string released by the immediately following defer. |
| Temporary text | Vet checks every field and dynamic width in a temporary f-string used for ordinary output or `len`. A locally owned `fmt.aprint` result can be sliced and printed before its deferred delete. Vet also tracks a fixed local byte buffer passed to `os.read(os.stdin, buf[:])` and can verify printing its string view while the buffer is live. |

The reviewed Raylib contract covers a single window on a supported native SDK. After `InitWindow`, vet recognizes `if !rl.IsWindowReady() { return }` before the first use. A drawing loop can poll, measure literal text and draw between matched `BeginDrawing` and `EndDrawing` calls. A helper can borrow literal text or a numeric label from the Odin binding’s `rl.TextFormat`. The binding reserves a terminator in a rotating static buffer. Draw or measure the result before formatting enough other labels to reuse its slot. The project proof currently covers a single `%d`, `%f` or `%.0f` conversion in an ASCII literal with a checked numeric argument. A retained title can use a string literal or a fixed, zero-initialized byte array in the outer block of `main`. Vet checks that formatting writes at most the first `len(buf)-1` bytes and that the address passed to `SetWindowTitle` points at byte zero. Writing `buf[len(title)] = 0` also terminates a shorter replacement at its new length. A loop-local title array and a rotating `TextFormat` result do not establish this lifetime. Vet checks that teardown follows the ready window and verifies the bindings and selected static libraries before reporting a conclusive verdict. Loop exits must preserve the drawing state of their actual target, including labeled breaks. Other text buffers and callbacks still need their own lifetime contracts.

A render texture starts as an unverified handle. A successful validity check on that handle permits drawing to it, borrowing its color texture and reading its pixels into an independently owned image. Vet tracks paired texture passes, swaps of live targets and release of each handle. The pixel view requires a validated packed RGBA8 readback from a reviewed render target, with its pointer and dimensions from the same image. Other pixel formats, image origins and native operations need separate contracts. These rules establish memory safety under the SDK contracts. They do not guarantee successful rendering or export.

Vet also handles dynamic arrays of records that exclusively own dynamic buffers of plain elements. A helper may inspect records through a slice. Appending a record that already owns a buffer requires proving the transfer on both append outcomes. Clearing a collection may traverse its records and release distinct fields through a checked helper. Vet rejects a proof that would allow relocating the collection during a borrow, copying a live owner into two entries, or freeing the same field twice. See the [sketch validation and remaining limits](validation/project-memory-verdict-sketch.md).

Window dimensions may use integer constants with parentheses, signs and checked addition, subtraction, multiplication, division or remainder. Both dimensions must evaluate to a value from 1 through 4,096. A drawing helper called between frames may start and finish its own frame. Every normal return must restore the caller's drawing state. A helper entered during a frame may draw within it.

For a local numeric label, vet can prove that a zero-initialized `[N]byte` or `[N]u8` retains its final zero byte until `DrawText` or `MeasureText` finishes. The supported writers are `fmt.bprint(buf[:], number)` and `fmt.bprintf(buf[:], "score: %d", number)`. The latter accepts an ASCII literal containing one plain `%d` for an integer or `%v` for an integer or float. The maximum output, including any sign and surrounding text, must be **strictly shorter** than the buffer. Formatting into `buf[:len(buf)-1]` also proves termination for these formats, even when the text could be truncated. A local `cstring(&buf[0])` may be bound before formatting. The proof checks all branches and uses of the buffer, including writes through aliases. It establishes an in-bounds terminator. Shortening a previously written label can still leave old characters before that terminator.


The byte-stream rule follows a checked `os.open`, a same-scope `defer os.close`, and synchronous `os.read` into a fixed buffer. A helper may borrow the file and return a named `[dynamic]byte` owner with an error. The caller can resize that owner when the failure branch terminates and no tracked byte view is live. For unchecked endian helpers the argument must itself prove the width. For example, `endian.unchecked_get_u32le(chunk[offset:][:4])` reaches the native read only if both checked slices succeed. Unverified SDK sources, narrower spans and unchecked build flags prevent this proof.

Board helpers can copy or update reference-free coordinates, fixed grids and fixed-capacity dynamic arrays. Vet checks the actual storage and every supplied argument, including named boolean arguments. An immutable table of coordinate literals may be borrowed for reading. Fixed grids can contain tagged unions of plain values. A solver may copy a grid, edit the active variant in place and return a board and a success flag. Vet checks all variant types. A by-reference type-switch arm has a narrower contract that permits returning or writing a literal through the current indexed payload. Adding a slice or pointer field to the board requires a different proof.

A local dynamic array of plain elements can be initialized empty or take ownership of a fresh result from a checked `fn` whose arguments meet the input contract above. Vet can follow a delete followed by replacement and a same-scope deferred delete of the final owner. During a range over that array, growth and reset invalidate the proof. A checked `unordered_remove` immediately followed by a break from the only active iteration over that array is supported. Retained aliases and slices require a different proof.

For the reviewed Darwin/Linux amd64 and arm64 SDK snapshots, importing common standard packages no longer blocks the proof by itself. Direct ordinary output through `fmt.print`, `fmt.println`, their stderr variants and `basic.print` accepts modeled live arguments. Reading `os.args` retains native bounds checks. Unverified output formats, custom callbacks, replacement standard streams and worker startup require separate contracts. Before issuing a verdict that relies on these summaries, vet validates the selected SDK and bundled sources, including added files. On other SDKs or configurations it reports the missing startup contract. [Source profiles](../rust/data/README.md#checked-project-startup-and-output)

The following contracts check how callers use library results and shared storage. Native library contracts require a reviewed SDK and its supported configuration.

| Operation | What vet proves |
| --- | --- |
| Imports and flat copies | Vet resolves the actual library declaration through selected, wildcard and qualified imports. With plain elements and default options, `basic.sorted` and `slice.clone` create independent storage. Reads such as `basic.sum` and `strings.has_prefix` require live inputs. A local procedure with the same name needs its own proof. |
| Basic collections | A nonempty integer `range` needs cleanup. Empty and wrong-direction constant ranges have no backing allocation. `to_set`, `to_slice`, `fmap` and `filter` produce fresh containers for plain elements. The callback still needs a proof. Vet can check scalar operations on the callback's own input and simple sorting comparisons. |
| Basic text | `_string`, `join` and `table` produce owned text. The outer array from `split` needs cleanup and the individual strings borrow their input. Vet can prove the lifetime of parts backed by static text. A shallow `basic.clone` of a slice copies the header and keeps the same backing storage. |
| Scoped allocator | A lexical block starting with `context.allocator = basic.scoped_arena()` can create and inspect local flat buffers and formatted strings. This proof requires all allocations to stay inside the block. It rejects publishing a view to an outer variable. |
| Borrowed slices | Builtin `copy` moves the common prefix and permits overlap. Vet checks live backing and write access for flat elements. A slice returned alongside scalar results through `or_panic` retains its possible input owners. Copying a record copies its scalar fields but still borrows its nested slices. Vet handles local immutable rows backed by owners with deferred cleanup. |
| Comparators and caller metadata | Vet checks the comparator selected at each generic call. It can verify a fresh copy sorted by a simple comparison of plain values or numeric fields of rows with static text. Captured arguments, unknown targets and arbitrary callback effects need separate proofs. Automatic caller expressions and locations supply metadata without evaluating the argument again. |
| Folded records | Each runtime binding of a folded `#run` record can own independent strings and flat slices. Vet uses the compiler’s evaluated result and checks the use of each reconstructed copy, including a same-scope `defer pure.destroy(value)`. An ordinary assignment of the record still shares its backing. |
| Resource files | `app.resource_path` returns an owned path. With `context.allocator`, `os.read_entire_file` can return owned bytes even on a partial read error. Schedule cleanup before branching on the error. A temporary `string(bytes)` view requires the bytes to stay live until the last read. |
| Tuple defaults | For `or_else (...)`, vet checks both the producer and the fallback, including effects in helper calls. It can merge plain fields and strings backed by static storage. A fallback runs only on failure, so the caller cannot rely on it having run. |
| Scoped collections | Vet checks indexed assignments against the original right-hand values and permits growth of a private dynamic array. Growth while an old view is live needs a separate proof. |
| Comprehensions | Vet checks the source, filter, key and output for an arbitrary iteration. It can verify scalar projections into slices, dynamic arrays, sets and maps, including simple arithmetic helpers and optional results with scalar defaults. Folded numeric arrays use the compiler's evaluated values. |
| Flattening and merging | Spreading local rows of plain elements copies the elements. Keeping a row copies its slice header and borrows the backing storage. To merge maps of static strings through copied headers, register the source cleanups before copying and keep the sources unchanged. |
| Retained f-strings | Each string retained in a comprehension needs its own cleanup. Vet recognizes a full traversal ending in one unconditional `delete` per string. Deleting the outer slice alone leaves the strings outstanding. |
| Records returned by a checked `fn` | A record of scalar fields, strings and flat slices may own multiple allocations. Vet can check consecutive deferred deletes of the owned fields immediately after the declaration, in any order. The record must retain those fields until cleanup. |
| Arbitrary precision | Thor `Integer` and `Rational` copies own independent storage. A checked `fn` can release its scratch and still return a value the caller must delete, including a reconstructed `#run` result. Ordinary copies of native `thor:big` headers and whole record copies can share backing storage. Vet checks explicit clones, component copies, replacement, destruction and owned text separately. |
| Numeric arrays and tables | Vet tracks independent numbers in stack array literals and positional rows with numeric fields and static text. Use deferred deletes for each slot or field, or `defer for &v in values { delete(v) }` for a whole array of numbers. A shallow copy can share storage. A full slice can feed `basic.sum`, spread `min` or `max`, or default `basic.table` on rows. Each reduction result and the table text need their own cleanup. Missing cleanup can give a possible leak alongside a safe access verdict. |
| Native number formatting | Vet recognizes a fresh local registry with `format.add_big_formatters`, `fmt.set_user_formatters`, and immediately deferred `format.destroy_formatter_registry`. For a heap box, defer `free` first so destruction runs before the box is freed. The registry must stay private to that sequence. Numeric `fmt.aprintf` calls with simple literal `%v`, `%d` or `%s` formats return owned text. See [the numeric integration example](../examples/big_integration/demo.thor). |
| `strings.fields`, `split`, `split_n`, `split_lines` | The caller owns the outer slice. The words borrow their bytes from the input. With static text, a caller can parse a word using `strconv.parse_int` and defer a single delete of the outer slice. |
| Pointer queues and zipped columns | A dynamic array of pointers can grow or exchange buffers when each pointer addresses a plain element of fixed local storage that outlives the queue. A popped pointer still addresses that local storage. While a queue is being iterated, mutating its buffer needs another proof. Read-only zipped rows can borrow fixed local arrays or immutable literal-backed columns. Iteration stops at the shortest column. |
| Linked records | Inline records in a fixed board can contain nullable links. Vet checks that stored addresses come from live storage. Reading a scalar field does not require proving unrelated links non-nil. Following a link requires a guard on that exact field. A read-only helper can inherit the guard when it receives the record by value. |
| Local string builders | A zero-initialized `strings.Builder` can accumulate runes and transfer its backing allocation by returning `strings.to_string(builder)`. The string owner can schedule cleanup in its declaring scope. |
| Arenas | A checked growing arena can supply an explicit or ambient allocator. Vet follows the selected arena into ordinary helpers and restores the previous allocator on scope exit. Reset invalidates just that arena’s outstanding allocations. Deferred cleanup uses its registered allocator. |
| Arena-backed records and rows | Vet follows individual nodes through guarded allocation, links, recursive calls and field swaps. A nested slice’s outer headers and inner buffers have independent lifetimes. Appending scalar elements to a dynamic row may relocate its storage. Reading an older view can remain undetermined. |
| Loops over rows in a private arena | At the end of a procedure, vet can check forward and reverse iteration over live scalar rows of different lengths. Worklists can collect at most one item per iteration from a bounded input and transfer ownership. A worklist cannot grow or be released while it is being traversed. The proof checks all branches, including allocation failure, without enumerating each row length. |
| Synchronous mapping | `basic.pmap` joins before returning. Vet accepts plain jobs with resolved scalar workers, generic value formulas, named results, explicit plain result types and known callback bindings. When the entry proof resolves a runtime callback to an allocation-free formula, it clears only the callback allocation question. The returned slice still requires independent cleanup. Action jobs can grant exclusive access to distinct cells of fixed local arrays. Vet resolves the array binding and normalizes constant negative indices before checking for overlap. |
| Worker-local storage | A fixed-capacity `[dynamic; N]T` with reference-free elements keeps its backing inline through checked `clear`, `append`, `pop` and default `rand.shuffle` operations. Worker calls must stay within the checked helper and SDK contracts. A checked `fn` returning several plain values still requires live caller arguments. |
| Independent native workers | A complete launch loop over fresh arrays or slices can grant a worker exclusive access to one row by index. [See the launch, join and cleanup rules](#independent-native-workers). |
| Joined workers | Native workers can each borrow an exclusive, constant-indexed cell of a fixed local array. A reviewed `core:thread` pool can distribute a fresh slice of numeric records or independent maps by reference. Each iteration can initialize its current numeric row and must enqueue that row once as its last operation. Vet checks the callback against the actual payload type, requires `pool_finish` before caller access and checks deferred pool destruction. |
| Per-worker maps | An exclusive worker may grow its own map with reference-free keys and values. After the join, a range copy borrows the header for reading, including reduction into a separate map. To release rows on exit, register `defer delete(rows)` before `defer for row in rows do delete(row)` so row cleanup runs first. |

These contracts check one representative iteration and the reachable worker bodies under the existing work and nesting limits. Unknown callbacks, overlapping destinations, shared mutable state and missing joins leave the proof open. They do not establish general race freedom. Leak findings are reported separately. [Worker regression tests](../tests/test_vet_workers.py)

Even when the project verdict is undetermined, vet can recognize an unconditional `defer delete(n)` for a private logical number. It matches the exact binding in the declaring block. A branch or an `or_return` that could bypass registration, or taking the address of the number, requires other evidence. This check only covers cleanup. It cannot establish that later reads are valid.

The [arena-backed tree validation](validation/project-memory-verdict-bin-tree.md) includes a stale-node witness, rejected loop mutations, and timings for the 22 local projects.

The independent measurement example combines these contracts. Its regression tests also cover escaped local storage, stale results and overlapping workers. [Project comparison and test details](validation/project-memory-verdict-composition.md)

Direct calls recheck their arguments at each site. A completed helper proof can be reused for the same procedure, window phase and literal Boolean inputs when the caller meets the global flag conditions that the proof used. Writes to flags still invalidate the caller’s facts on a cache hit. A loop needs a second check if a repeated iteration can invalidate a fact the proof relied on. A Boolean literal can pass through more than one read-only parameter.

For recursive calls, a result can depend on another procedure body that vet is still checking. Vet records those dependencies. When a required body succeeds, vet discharges that assumption and retains any dependencies on its callers. If a required body fails, vet discards the summaries that depended on it. The [recursive call comparison](validation/project-memory-verdict-call-reuse.md) gives the regression and project results.

The drawing proof can use a local font size when its initializer and every write keep it within the supported range. It checks polygon side counts separately. If concrete execution reaches an unsupported directive, a proven invalid access in an earlier complete statement can still produce an unsafe trace. [Linked records, recursive calls and project results](validation/project-memory-verdict-linked-records.md)

The structural check shares 4,096 steps between body, type and helper checks. The bounded search examines at most 32 executions with up to 16,384 steps per execution and a nesting limit of 80. When enumeration stops at the branch budget, an independent structural proof can still establish the verdict from `main`. An unresolved limit yields an explicit reason and, in detailed JSON, `limit` and `maximum`. The [capability guide](vet-capabilities.md) covers the machine-checked ordinary-buffer rules, tested specializations, positional record fields, scalar pointers, map loops and borrowed text. Vet honors lint suppressions when listing and counting leak findings. The project verdict requires its own proof from the entry point. Warnings from procedures that `main` never calls can still appear in the ordinary diagnostics.

The JSON object `memory_safety` contains `verdict`, `entry`, `target`, `flags`, `trace`, `undetermined`, `undetermined_count` and separate `leaks.definite` and `leaks.unverified` counts. The trace is always present. Summary mode sends an empty `undetermined` array and the actual reason count. Bare `--unverified`, `--unverified=show` and `--unverified=error` include the reasons. Each trace or uncertainty event has a message and a source range, or a null range for configuration-wide reasons. Leak diagnostics and their related locations remain in `errors`. For CI, check the presence of this object as well as the exit code. Source or backend errors prevent a verdict. Explicit lint-failure policies such as `--unverified=error` retain their own failing exit status.

With `--unverified`, a source-backed reason includes a short `operation` excerpt when available. Its `pos` covers the full selected expression, type, directive or statement. The `call_chain` lists the procedures active when that proof stopped. A static helper check can consider either branch, so its chain describes how the checker got there. Package initialization and standalone procedure findings have no chain from `main`. Configuration reasons have no source location.

For example, a call to an unmodeled foreign procedure may show:

```text
Foreign call 'inspect': vet needs its access bounds and whether it can write, free or retain caller storage.
    inspect(&xs[0],len(xs))
    Call chain: main → forward → read
    On this path, 'xs' is a live slice of 2 elements.
```

The optional `argument_state` comes from values the interpreter already tracked on that path. Computed sibling arguments can change those facts, so vet omits the note in that case. A branch-budget reason points to the allocation or condition that forked the next unexplored path. A single source location can stand for multiple paths with the same missing fact.

The [blocker-location validation](validation/project-memory-verdict-blocker-locations.md) compares ordinary and detailed vet on 22 projects and identifies which remaining calls could use a read-only borrow contract.

The [coordinate validation and memory-safety review](validation/project-memory-verdict-coordinate-audit.md) covers equivalent unpacking forms, scoped and borrowed fields, and the 22-project comparison.

The [local label validation](validation/project-memory-verdict-local-labels.md) covers the tile, distance and pen-width formatting patterns, their failure cases and the corresponding 22-project timings.

A helper that receives a literal Boolean can take the corresponding branch of a simple `if flag` or `if !flag`. Vet keys the helper proof by those argument values. A deferred `SetTargetFPS` may have a read-only condition. Its fixed rate must be within the reviewed range (1–4096), and the window must stay live until the enclosing scope exits. Checked numeric conversions in `#any_int` helpers can also be verified. An elidable assertion contributes no range assumption.

The [15 Puzzle validation](validation/project-memory-verdict-15-puzzle.md) covers copying the solved board and verifying its renderer. The [input re-entry follow-up](validation/project-memory-verdict-15-puzzle-reentry.md) checks the board borrow and window phase when animation polls input again. The [FPS and shuffle follow-up](validation/project-memory-verdict-15-puzzle-fps-narrow.md) covers conditional cleanup and the non-animated shuffle.

The initial validation includes a [complete unsafe trace](validation/project-memory-verdict-2026-12-06.md#unsafe-witness). The [coverage follow-up](validation/project-memory-verdict-coverage-2026-12-06.md) explains the remaining blockers. The [plain vet benchmark](validation/default-vet-memory-2026-12-06.md) measures the cost of enabling the verdict by default. The [22-project comparison](validation/project-memory-verdict-value-proofs.md) measures the effect of the value, ownership, borrow and Raylib rules. The [switch and window follow-up](validation/project-memory-verdict-triangle-window.md) covers the next two verified projects. The [byte-stream and board-game results](validation/project-memory-verdict-io-boards.md) include the subsequent 22-project run. The [Tetris, Sudoku and Circles results](validation/project-memory-verdict-tetris-sudoku-circles.md) cover recursive solvers, exclusive array resets and frame order.

### Independent native workers

Vet can prove a group of independent jobs without enumerating thread
schedules. It checks one arbitrary iteration of the launch loop and follows
the worker's direct calls, including the comparator passed to `slice.sort_by`.
The proof uses the existing work and nesting limits.

```thor
package main
import t "core:thread"

bump :: proc(p: ^int) { p^ += 1 }

main :: proc() {
    size :> 3
    handles := make([]^t.Thread, size)
    counters := make([]int, size)
    defer {
        for h in handles { if h != nil do t.destroy(h) }
        delete(handles)
        delete(counters)
    }
    for n in 0..<size {
        handles[n] = t.create_and_start_with_poly_data(&counters[n], bump)
        if handles[n] == nil { bump(&counters[n]) }
    }
    for h in handles { if h != nil do t.join(h) }
    _ = counters[0]
}
```

- Declare the handles and results together, each as a zero-initialized fixed
  array or a fresh slice of the same stable length. Register cleanup immediately
  before launch or immediately after the join. The loop must assign each
  handle once and pass the address of the corresponding output element.
  Vet checks the binding of the index.
- The reviewed thread API can copy up to three more inline arguments. Workers
  can use local fixed-capacity arrays, nonescaping borrows and direct helpers.
  Shared mutable globals, unknown callbacks and escaped addresses prevent
  this proof, including when reached through a helper.
- Creation can return `nil`. The example runs that job synchronously on its
  own slot. Omitting the fallback may leave a zero-valued result. Memory
  safety alone does not imply that every job ran. Join every non-nil handle
  before reading any results, then destroy each successful handle once.
- For map output, each slot starts with its own zero header. Keys and values
  must be reference-free. After the join, either delete every map on exit or
  take `rows[0]` as the accumulator and delete just `rows[1:]`. Remaining
  rows can be borrowed for a reduction. Returning the accumulator transfers
  cleanup to the caller. Use a scoped binding or register `defer delete`
  before any early exit. Vet reports missing cleanup of the returned map
  separately from the safety of reads. Release allocated slices after
  the row cleanup. Fixed arrays need no outer delete.

Other synchronization protocols, pointer-bearing payloads and communication
between workers can leave the verdict undetermined. The
[regression tests](../tests/test_vet_independent_workers.py) cover the
accepted patterns and variations that must stay outside the proof.

### Combining local proofs

Vet can check calls inside read-only expressions, including an overload group when **every** candidate meets the same requirements. It checks the arguments and procedure bodies. A familiar name alone never grants a library contract. The ordinary entry-point check can also account for a reviewed `core:testing` import. It does not certify a separate test runner.

An expression can consume a nested or conditional f-string while the text it borrows stays live. A manual `f!"..."` needs a separate ownership argument. Vet recognizes simple helpers that immediately delete a fresh string or transfer it once into an empty local. It can track fresh strings appended to a local dynamic array and released in index order before the array is deleted. After teardown begins, this proof no longer permits reads through that list. An unchecked append can still leave a possible leak if it fails.

For a nested `basic.scoped_arena()`, the inner block can read live outer data. The allocation must stay inside its own region. Storing an inner view into longer-lived storage requires another proof.

Vet also recognizes a block that saves `context.allocator`, installs `mem.nil_allocator()` and immediately defers restoration of the saved value. This proof covers zero-initialized numbers, direct observations such as `big.is_zero` and cleanup of those locals. It does not authorize arbitrary calls or allocations while the allocator is unavailable.

### Owned results and copies

An evaluated `#run` can reconstruct a fresh slice, dynamic array or record at runtime. Each reconstruction needs its own cleanup. For a checked `fn` returning a record with strings, flat slices or `[]string`, vet can verify an immediate `defer pure.destroy(result)`. A shallow copy can read the same storage and update a plain element while the owner is live. Only the owner has cleanup rights. A `pure.clone` of that record owns separate storage.

Vet follows the current fields and elements when it checks `pure.destroy`. Replacing a child leaves the old allocation outstanding unless it was freed or transferred. Deleting the outer slice of a `[]string` does not free the strings. An ambiguous index, partial view, or opaque mutation can prevent vet from establishing which children a destroy reaches. A serialized nil slice can have a nonzero count of zero-sized elements without owning any backing memory. A dynamic array with length zero can still own reserved capacity.

For example, given a checked `make_report` that returns an owned record with a `labels: []string` field, these two cleanups are independent.

```thor
original := make_report("rain")
defer pure.destroy(original)
copy := pure.clone(original)
defer pure.destroy(copy)
view := original
// view.labels shares original's backing storage.
```

The [caller cleanup tests](../tests/test_vet_demo_cleanup.py) cover removed defers, shallow aliases, replacement, independent reconstruction, and a tracking allocator check. The [walkthrough measurements](validation/project-memory-verdict-demo-cleanup.md) compare the storage released at each cleanup with what vet reports if that cleanup is removed.

Copying a logical `Integer` or `Rational` parameter to a local makes an independent owner. A direct pointer to a local rational can read its components while the owner is live. A component read makes a copy that survives changes to the rational. For native Odin helpers, vet checks that the body actually returns a fresh `big.clone` before granting that ownership contract.

For a record with a single logical number field, `alias := record` borrows the current storage. Replacing or releasing `record.value` ends that borrow, including through further shallow copies. A prior `saved := record.value` or `copy := pure.clone(record)` remains independent. Each mutable record reconstructed by `#run` owns its own tree, including nested slices of logical numbers. Use `defer pure.destroy(record)` for the whole tree.

The [numeric ownership tests](../tests/test_vet_big_owners.py) cover three different cleanup rules.

- For a private dynamic array of numbers, register `defer delete(values)` first, then `defer for &v in values { delete(v) }`. The elements are released before the backing array.
- A map with one known string key can replace the number at that key. Delete the final value before deleting the table. A number previously read out of the map is an independent copy. Vet needs more evidence for keys computed at runtime.
- `basic.sorted(values[:])` owns its outer slice and shares the numeric headers with the original array. Keep the originals live and unchanged while using the result. Release the sorted slice separately and release the elements once through the originals.

Vet checks each reachable numeric switch result and each arm of a runtime conditional. For a compile-time `when` comparing two small, exact numeric constants, vet can reuse the compiler’s selection. If it lacks those facts, this optimization leaves the alternatives open. The same work and nesting limits apply throughout the walkthrough.

The [walkthrough tests](../tests/test_vet_tour.py) also cover read-only slice arguments, compile-time selections, constant record fields and local fixed arrays sized from generic arguments. Vet still checks expressions used for slice bounds, including inside assertions that a release build can omit.

### Slices returned by a procedure

A direct `proc` can return a view into a live argument. Vet checks the body and records which arguments can supply the backing storage. For example, `tail :: proc(xs: []int) -> []int { return xs[1:] }` lets a caller write through `v := tail(array[:])` when the array is writable. The result borrows the caller’s storage. Calling `delete(v)` is not part of that contract.

In `view(data[:], &order)[index(&order)]`, the slice must stay valid while the index is evaluated. Vet can check both package-level and local procedure constants. Both helpers may update a live numeric counter, including through a forwarded pointer. Vet checks the helper bodies and the arguments at each call. If it can verify the view but cannot rule out invalidation during the index calculation, it points to the index expression.

The proof follows aliases, subslices, forwarded results and alternative returns. If either of two arguments can supply the result, both must remain valid until the last use. A loop can use a view again on the next iteration. Vet can allow growth of an unrelated array or growth after the final use. If growth could invalidate an outstanding view it declines this proof. A proven access after release produces an unsafe trace. Bounds checks remain enabled, so a bad index can trap. This changes neither generated code nor the owned-result rules for `fn`.

See [returned-view proof coverage](validation/project-memory-verdict-returned-views.md) for examples and current limits.

### Map entries and aliases

For a checked local map, vet tracks the table and each stored slice’s backing allocation separately.

| Operation | Effect on existing aliases |
| --- | --- |
| `row := m[k]` | Copies the slice header. The row and its subviews survive replacement, removal, `clear(&m)` and `delete(m)`. A later element access still requires the row’s backing allocation to be live. |
| `slot := &m[k]` | Borrows a slot in the table. Replacement of that existing key updates what `slot^` reads. Access after table release is unsafe. If a structural change could move or reuse the slot, vet reports undetermined at its next use. |
| `key, row := delete_key(&m, k)` | Removes the entry and returns its former key and value. A missing key yields zero values. An owned row still needs cleanup through one owning alias. |
| `m[k] = row` | A new entry can require growth. If insertion fails, cleanup through `m[k]` alone can miss the row. Keeping an independent owner allows cleanup on either outcome. |

The entry proof handles known integer keys and simple string literals, with integer values or flat slices of `int` or `rune`, using the default allocator. It supports membership, optional lookups and deferred or scoped table cleanup. Header copies across mutation, unknown keys, custom allocators and complex stored values can still yield **undetermined**. An empty zero-initialized map needs no cleanup until its first successful insertion. After that, even a cleared map still owns its table. A table or heap row outstanding at a proven normal exit is reported as a leak, independently of the access-safety verdict. [Executable examples and counterexamples](../tests/test_project_map_ownership.py).

### Set tables and borrowed keys

In `for key in set[int]{1, 2, 3} { … }` the compiler releases the anonymous table when the loop exits, including on `break` or `return`. Iteration over a named set leaves cleanup with its owner. Releasing a table never releases the bytes of borrowed keys.

`b := a` copies a set header. Both names refer to the same table, which needs one cleanup. An independent table from `sets.clone(a)`, `a | b`, `a & b`, `a - b` or `a ~ b` needs its own cleanup. A string key still borrows its original bytes in every table that retains it.

```thor
key := f"row {2}"
defer delete(key)
a := set[string]{key}
view := a
b := sets.clone(view)
delete(a)
defer delete(b)
assert(key in b)
```

Here `b` stays valid after `delete(a)`. Using `view` again would read the released table. Deferring string cleanup first keeps the bytes live until both tables are done. For a locally formatted key, vet can also verify explicit cleanup after removing that same key, clearing the set or destroying the table, provided no other copy still borrows the bytes.

Vet can trace a second deletion or a lookup through a freed alias of a known nonempty literal. A header copied before a mutation can be stale. Vet leaves that read **undetermined** when it cannot prove whether the table moved. It also stays conservative about mutation during iteration, temporary key storage and ambiguous key lifetimes. Anonymous set literals and intermediate algebra results consumed by Thor operators get automatic cleanup. A call such as `sets.clone(a)` still returns an owner. [Set ownership tests](../tests/test_vet_set_ownership.py).

### Cyclic record graphs

For hashing, a local record can point to itself, and a record in a slice can link back to that same slice. Vet checks the identity of the backing storage. A second slice with the same element type can have a different lifetime.

Vet tracks each supported local or dynamically allocated record by identity. Two calls to a node factory produce distinct nodes even when both come from the same `new` expression. A pointer field can refer back to any live node, including its own record. Reassigning a link changes future traversals of that link. A previously copied pointer still refers to its original node.

For example, after `a.next = b; b.next = a; saved := a.next; free(b)`, reading `a.value` is safe while `saved.value` and `a.next.value` access released storage. Freeing one heap node is shallow. The checker also tracks local scope exit, supported scoped and deferred frees, and arena generations. A live node that was never released can still have a separate leak finding.

The proof covers ordinary nonempty records with pointers, `int`, `rune`, `bool`, scalar slices (`[]int` and `[]rune`) and procedure fields. It follows direct calls and checks pointer-equality traversal loops within the existing execution budget. If a traversal exceeds that budget, an address comparison depends on reuse after release, or an individual free needs an unknown allocator contract, vet can report undetermined.

### Deep copies of local graphs

Vet can check a straight-line construction of local records with pointer cycles, static text, views of flat arrays and string-keyed maps of node pointers. Each successful `basic.deepclone` creates an independent region. After `if err != .None { panic("clone failed") }`, reads through the clone are valid for the lifetime of that region. A check that establishes a nil result instead leaves no cleanup obligation.

A root alias may stand in for the root in `basic.deepfree`. The call consumes access through every alias of the copy, including saved views and interior pointers. A failed free may have released only part of the graph. Vet requires a check of the **free's own status** before crediting cleanup on normal exit. The original graph and other copies keep their own lifetimes.

This proof permits scalar writes through known interior pointers. Changing links after cloning, freeing a subobject separately, relying on a map lookup to be non-nil, or using a custom allocator requires further analysis. Vet leaves such cases undetermined when no independent proof or definite error is available. [Graph and basic regressions](../tests/test_vet_graphs_basic.py) cover these boundaries.

### Which storage survives a selection?

* Copying a local fixed `int` array creates distinct storage. Assigning a new value to that array replaces its elements in place. Existing slices of the destination see the new contents and expire with the destination's scope. A full view of that local storage cannot be deleted, including by a deferred cleanup.
* For a known integer array or slice, a plain loop binding reads the element at iteration entry. A `for &v in xs` binding refers to the slot. Vet checks each read and write against the backing storage, including writes through a different view. Changing the iterated slice's extent or identity can require a separate proof.
* Copying a slice field saves its current backing allocation and extent. Replacing the field leaves that copy unchanged. Freeing the record is shallow. Reading a saved view still requires its backing allocation to be live. A saved procedure value likewise keeps its original target.
* A negative sequence offset counts from the end of the current view when its exact length is known. The upper endpoint may equal the length. Migrated files and `--odin-compatible` use Odin bounds. Negative map keys stay ordinary keys.
* Vet checks the subject of a switch once, then visits alternatives in order. It follows integer comparisons, exact ranges and single-result switch expressions. If an unknown comparison can select either owner, both continuations must check out. A bad access reachable only through an unproved choice leaves the verdict **undetermined**.

These checks share the existing execution and branch limits. [Selection and alias tests](../tests/test_project_selection_proofs.py) pair successful checks with cases that select a released allocation, an unresolved callback or a nil target.

### What does the compiler already know?

For a single package constant such as `N :: #run square(3)`, vet uses the value evaluated for this build. The concrete proof can use exact small `int` and `bool` results. The structural proof also recognizes floating-point values, reference-free records and static string expressions, including concatenation and repetition. A `#config` default establishes a type without deciding which path runs. A `#runtime` expression still needs a proof of its operand. Mutable initializers and owned results have separate obligations.

Vet can reuse a generic `fn` proof when the call resolves to a checked specialization. This includes numeric slice inputs and results, explicit numeric type arguments and local functions that capture the enclosing procedure's type arguments. For a live numeric slice, `pure.clone` with the default allocator produces a separate owner. Its cleanup is independent of the original. `slice.reverse` operates on the original storage.

A local of a pure callback type can be passed on when its initializer and every assignment select checked targets. This includes aliases of the callback type. An unresolved target or a missing specialization can leave the verdict undetermined.

Vet follows the same expansion plan as the compiler for `min(**array)` and `max(..slice)`. It checks the backing storage and every argument, including calls that supply a temporary view. A view helper may also update a number through a direct borrow of a local. A checked `fn` that returns a fresh flat slice transfers ownership to the caller. Vet can verify a final `delete` in the declaring block after all views have had their last use, provided no other cleanup is scheduled.

A set update such as `staff += "Ada"` changes the table's contents. A copy of a populated set still aliases that table. Deleting the set releases only the table, so any separately owned key storage needs its own cleanup. A union with an empty set may leave a zero-initialized destination unallocated.

The `@(no_alloc)` attribute leaves lifetime checks in force. [Extension proof tests](../tests/test_vet_extension_proofs.py) cover these cases, synchronous `fmt.printf` string borrows and the distinction between a safe verdict and separate cleanup findings.

A checked `fn` with a single scalar result can have a named return value. All slice inputs must still be live **after the last argument is evaluated**. If an argument releases an earlier argument's backing storage, the caller loses the checked function's guarantee. Vet reports an unverified input at that call unless it can establish a specific bad access. [Fixed storage and call tests](../tests/test_project_fixed_storage.py) cover both argument orders, aliasing and unrelated allocations.

### Callback tables

Vet follows calls through fixed arrays of procedure values, including named targets, aliases, anonymous procedures and callbacks passed to helpers. It checks the selected body with the caller’s live storage. For example, if `ops` contains a procedure that frees a node followed by one that reads it, iterating over `ops` reports the release and the subsequent read. Replacing an entry changes later lookups. A callback already saved from the entry, or a copy of the fixed array, retains its old value.

A known index selects one slot. For a runtime index with unknown value, vet checks the distinct targets that can be selected within the existing search budget. An indexed write considers each possible slot, even if several currently hold the same callback. An unsafe verdict requires a reachable bad call. An unresolved target, an unproved index needed to reach a bad call, or exhausted search gives an undetermined verdict. Mutable global tables, arbitrary foreign callbacks and general slice-backed dispatch tables can still need an independent proof.

## What the results mean

* **Definite lifetime**: the tracked storage is known to be invalid at this
  operation: for example a read through a freed slice, double cleanup, freeing
  borrowed storage, or exporting references after scoped cleanup.
* **Definite leak**: a known heap allocation has no cleanup or ownership path
  leaving the procedure. Allocations through an unknown `context.allocator` are
  not placed in this category: an enclosing arena may manage their lifetime.
* **Unverified lifetime / leak**: the analysis cannot establish the required
  contract. This is a review request, not a claim that a runtime bug exists.
  Examples include opaque callbacks, foreign functions, a possibly relocating
  append with a separate view, conditional cleanup/ownership, casts that hide
  provenance, unknown allocators, and an analysis budget being reached.

JSON diagnostics expose `certainty: "definite"` or `"unverified"`. The codes are
`thor/lifetime`, `thor/leak`, `thor/lifetime-unknown`, and `thor/leak-unknown`.
Messages, original-source ranges, and related storage origins are also available
in TLS when Thor vet is enabled. Ownership findings have no automatic quick fix.

A runtime callback with a checked `fn` type carries its purity contract even
when its concrete target is unknown. Vet uses that contract to verify the
absence of effects on mutable global reference state. Known callback bodies
are analyzed for memory errors, and argument lifetimes and reference-result
ownership still receive their usual checks. For example, `func(val)` with
`func: fn(int) -> int` needs no global-effect review. An unresolved
`proc(int) -> int` still requires that review because it can access global state.

A `fn` borrows its arguments for the duration of the call. Vet checks the
ordinary caller's tracked storage even when the function only uses `len` or ignores
the argument. For a slice of slices, the outer backing and the rows within
the passed view must be live. A checked `fn` caller can use a stale header
with an inspectable helper when the compiler proves that the call is safe,
such as a helper that only returns `len(row)`. An independent copy of a scalar element remains
usable after its source is released. If cleanup happened on only some paths,
`thor vet --unverified` shows the possible lifetime issue.

For a call to a concrete checked `fn`, vet can reuse the proof for the exact
specialization if all parameters and results are passed by value and contain
only inline data, such as numbers, fixed arrays of numbers, or records of
those types. It still checks argument and default expressions before the call
and continues checking the caller afterward. This proof establishes no
particular numeric result. Tracked addresses carried through integer fields,
borrowed slices, and owned results still require the usual lifetime analysis.
Disabling bounds checks disables this proof reuse.

For a declaration like `left, count, right := split(xs)` in a procedure,
the project checker can also use a checked function's ownership guarantee.
If the results are flat slices of reference-free elements mixed with inline
values, it tracks each slice separately in result order. Release or transfer
each owner. You can discard an inline value with `_`. Discarding an owner
prevents this check from establishing cleanup. A missing cleanup can produce
a leak finding even when all accesses are safe.

This check requires the exact checked specialization and valid arguments.
It handles positional arguments and reordered named arguments that refer
directly to locals. For more complex named arguments, compute them into
locals first, in evaluation order. A guarantee about ownership on return
does not establish that the call returns, or how long the slices are.

Pure callback inputs retain their borrowed ownership. Supported opaque result
types receive independently owned result graphs, including flat slices, strings,
dynamic arrays, ordinary records and small fixed arrays. More complex unresolved
shapes keep unverified findings. Up to eight inspectable runtime callback targets
are checked individually. Nil callback bindings and invalid result storage are
checked at their original source locations.

Checked builds enforce the [fn memory-safety contract](fn-memory-safety.md)
independently of vet. Vet also analyzes ordinary procedures and reports
uncertain lifetimes and possible leaks.

## Reporting incomplete analyses

```sh
thor vet                              # Definite findings and an unverified count
thor vet --unverified                  # Show individual unverified notices
thor vet --unverified=summary          # Explicit default
thor vet --unverified=show             # Same as bare --unverified
thor vet --unverified=error            # Show notices as errors and fail
thor build --vet                      # Unverified count is nonfatal
thor build --vet --unverified          # Details remain nonfatal
thor build --vet --unverified=error    # Incomplete analysis also fails the build
```

`--unverified` applies to `vet` and to `check`, `build`, `run`, `test` and
`publish` with Thor `--vet` enabled. It changes presentation and severity, not
analysis coverage, work budgets, native checking or generated runtime code.
It also covers `thor/correction-unknown`: a convention edit whose compiler
validation did not finish. Such an edit has no automatic fix. Validated manual
convention advice remains an ordinary warning.

For example:

```text
Unverified analysis: 10 findings at 5 source locations. These are incomplete checks, not confirmed bugs.
Show details with thor vet --unverified (keep the same source and build options).
```

Counts distinguish findings from source locations: a single boundary can leave
both lifetime and cleanup unverified. No notice is printed when there are no
unverified findings. Summarizing them is not a memory-safety guarantee.

In a color terminal, `safe` is green, `unsafe` is red, and `undetermined` and
`Unverified` are yellow. Diagnostic underlines for definite lifetime issues are
red and those for unverified findings are yellow. Pipes, JSON and terminals
with color disabled retain plain text.

`show` prints individual notices as `Info`; `error` prints them as `Error` and
returns a nonzero status for every supported command when such findings exist.
On that rejection, `run` and `test` do not execute the program/tests, and
`publish` does not package it.
Build may have produced its executable before vet rejects it; failure is
reported through the exit status. `--apply` still never adds cleanup, removes
ownership code, or offers an unverified correction.

Ordinary vet warnings and definite memory findings retain their existing build
error policy. `-warnings-as-errors` and `-ignore-warnings` apply to ordinary
warnings, not unverified information; use `--unverified=error` to escalate it.
Strict unverified errors cannot be hidden by `-ignore-warnings`. Explicit
`vet_ignore` acknowledgements below retain their documented scope and remove
the acknowledged notices from the count. They do not prove those operations safe.
`--unverified=error` escalates only unverified notices. To also reject ordinary
warnings in standalone vet, use `thor vet -warnings-as-errors --unverified=error`;
`thor build --vet --unverified=error` already rejects both classes.
Native `-vet` remains independent; combine it with `--vet` when both are wanted.
Passing `--unverified` with native `-vet` alone reports a usage error instead of
silently enabling a new analysis or ignoring the option.

JSON always retains individual lint findings in `errors`, even in summary mode.
Unverified entries have `type: "info"` (`"error"` in strict mode),
`certainty: "unverified"`, an explanatory `help` message and a `reason` category.
Their original codes, ranges and related storage/call locations remain present.
The optional top-level `unverified` object contains `mode`, `count`, `locations`,
`categories` and `definite_memory_issues`; `error_count` includes strict notices.
Expression-depth, result-promotion, procedure and project cleanup budget stops use `thor/cleanup-incomplete` and count toward `unverified.categories.cleanup_budget`. When a verdict is present, `memory_safety.cleanup_budget_stops` gives their count, separately from `memory_safety.leaks`. Strict mode includes budget stops.

In VS Code, `"tls.vet": true` enables the checks and
`"tls.unverified": "summary"` is the default: one informational count per
affected file, with ordinary warnings and definite issues still visible.
Choose `show` for individual information diagnostics or `error` for errors.
Changing the resource-scoped setting restarts TLS. Other clients can pass the
equivalent flag through `checker_args`. Unsaved edits update the counts and clear
resolved notices. Unverified findings have no quick fix in any mode.

The absence of warnings does not establish that every operation was verified:
check the unverified count as well. Even a result with no findings is a bounded
static analysis result, not a memory-safe language guarantee. Unchecked casts,
foreign code, concurrency, and incomplete external ownership contracts cannot
be turned into proofs. An acknowledgement below records human review; it does
not extend the compiler's proof.

Reporting performance and regression coverage are recorded in the
[2026-11-23 validation report](benchmarks/unverified-reporting-2026-11-23.md).

### Reusing unchanged checks

Vet can reuse completed memory-check results when the same project inputs are
checked again. This includes definite findings and unverified boundaries; a
cached result never upgrades an incomplete proof to a verified one. Reporting
mode and severity are applied after retrieval, so strict mode still fails.
Native checking still runs, and convention edits are still validated separately.

The disposable `lifetime-v1` records share the [bounded per-user cache](storage.md)
with parser and compile-time records. Eviction is an ordinary cache miss.
Their identity includes the compiler/parser revisions, source graph, flags,
target and compile-time results. Dependency contents, package membership,
import symlink targets and supported `#load`/`#exists` resources are revalidated.
Unsaved/overlaid sources that differ from disk bypass reuse. Missing, corrupt,
unsupported or changed snapshots run the analysis again. `--no-cache` bypasses
this cache, and `--clear-cache` removes its entries too.

This is conservative reuse of the whole memory-check result, rather than
fine-grained reuse after editing one procedure. It avoids persisting the
analyzer's mutable reference graphs. `THOR_PROFILE` records
`vet.memory_cache_hits`, `misses`, `writes` and `bypasses`, together with key/input
validation time. Normal builds without Thor vet do none of this work.

See the [shared-analysis benchmark](benchmarks/shared-analysis-2026-11-23.md)
for cold/warm comparisons and the remaining SDK resource-snapshot limitation.

## Reference tracking

The analysis follows storage identities through local copies, aliases, slice
views, pointers, struct fields, collection elements, named/multiple results,
`using` projections, and inspectable procedure calls, including concrete callback
values and generic calls. A pointer to a local header is distinct from a copied
header. Scalar loads and inline fixed-value copies do not borrow their source's
storage. Copying a record containing a slice still shares that slice's data.

For example, this is a definite lifetime problem even though only `out` returns:

```odin
bad :: proc() -> [dynamic][]int {
    values ~:= make([]int, 2)
    out := make([dynamic][]int)
    append(&out, values)
    return out // out's element refers to storage freed by values~.
}
```

Stores through output parameters and helpers are included, as are references
saved globally. An inspectable reader is distinguished from a retaining helper.
`#ro` and immutable slices prohibit writes; they do **not** promise no retention.
Unresolved callbacks and foreign procedures require manual review even when their
parameters are readonly.

Defers, inspectable native deferred-result cleanup, and scoped owners use lexical
exit and reverse registration order.
Native `when` branch braces do not create a runtime scope: their declarations,
allocator-context changes and defers belong to the enclosing scope. An explicit
nested block inside that branch still has its own lifetime.
The allocator context is captured when cleanup is registered, matching native
Odin defer behavior. The deferred expression still observes the final values of
its ordinary bindings. Changing `context.allocator` later does not change that
defer's captured allocator.
Arena reset/teardown invalidates its remaining allocations; it does not count
previously released members as double frees. Individual duplicate deletes and
uses of aliases after region teardown are still checked.
Arena identities include their field/element address, so resetting one arena in
a record or array does not invalidate a different arena in that same record or
array. A runtime choice between arenas retains the uncertainty of that choice.
Early returns, branches, loops, and switches are included; joins keep possible
alternatives. A reference used only after a conditional delete is unverified
rather than a definite use-after-free. Optional early exits with unprotected
allocations are reported as unverified cleanup paths. Loops and recursion that cannot be closed
within the budgets produce unverified findings. The current bounds per analyzed
root are 4,096 operations, 512 objects, 64 procedure invocations, 32 call and
value nesting levels, and four loop fixed-point rounds.
If a loop reaches that limit in a bounds-checked `fn`, vet reuses the completed
proof for that exact specialization to omit duplicate lifetime notices about
its own scratch allocations. Caller storage, unknown origins, resources and
leak checks still receive their usual analysis. This does not raise the limit.
Expired helper-local slots without outstanding references are discarded before
joining loop states, while escaped stack addresses and deferred captures remain
tracked. Boolean short-circuiting, slice-bound calls, and the unconditional
producer effects of `or_else` follow runtime evaluation order.
Abstract external parameter shapes initially expand to three reference levels.
An access to an untouched borrowed tail can request another bounded projection:
at most 32 expansions per root, with 16-step syntactic paths and four possible
target slots. Opaque results/writes never acquire borrowed preconditions, and
querying a projection never replays a call or index expression. A
65,536-operation project budget prevents repeated complex roots from multiplying
analysis time; reaching it produces an explicit project-level unverified finding.

The analysis shares lowering's decisions for static immutable literals and
automatic expression-lifetime f-string cleanup. Named f-strings still need
ordinary cleanup. `f!` suppresses automatic argument cleanup and transfers that
responsibility to the receiving code. Pure-function scratch storage and result
promotion follow the existing managed pure-call rules. Comprehensions retain
their normal manually owned allocation semantics.

## Leak and allocator boundaries

Returned allocations and allocations transferred to output storage, globals,
or another escaping owner are not lost. An interior view alone does not prove that
the original allocation can be correctly freed; that transfer remains unverified. Unreachable allocation cycles are lost
just like other unreachable graphs. Shallow cleanup of an outer collection does
not free owned allocations referenced by its elements.

An explicit `runtime.heap_allocator()` is known heap storage. The lifetime of an
arbitrary allocator is unverified; the analyzer never assumes that an allocator
callback behaves like the heap. Known arena allocations are discharged by the
corresponding arena teardown. `basic.scoped_arena()` has its existing implicit
scope cleanup. This does not prove the absence of unbounded but reachable caches
or identify application-specific ownership hidden in integer handles.

Reviewed models cover native constructors, shallow cloning, collection stores
and cleanup; direct formatting and OS buffer I/O; and the documented arena APIs.
Allocated `fmt.aprint*`/`fmt.caprint*` results have independent owned storage;
formatting still checks reads of their inputs. `strings.fields`, `split`,
`split_n`, and `split_lines` own their outer slice and borrow the input text for
their elements. Freeing that slice never establishes ownership of its text.
Other standard-library/resource APIs are **not** guessed from their names: they
produce unverified boundary findings when reference ownership is involved.

Additional reviewed models distinguish these common safe patterns:

* `strings.builder_from_bytes` / `builder_from_slice` borrow their supplied
  buffer. Writes through that builder, `fmt.sbprint*`, and string/C-string views
  keep the buffer's lifetime. They do not invent an owned string allocation or
  an ownership transfer. An arbitrary builder with unknown backing still needs
  review. Reading a view after releasing its buffer, or returning a view of a
  local array, remains an error.
* Growing `strings.Builder` values own their byte buffer. The constructor's
  allocator is preserved across first growth; empty constructors and empty
  writes do not invent allocations. `to_string` borrows that buffer rather
  than allocating an independent string. It can transfer the buffer to a
  returning caller when the local header has only reviewed monotonic writes.
  Destroying the builder invalidates its views. A separate live view/header
  blocks a relocation proof; an abstract caller-provided allocator/buffer and
  custom formatters remain review boundaries. Destroying a fixed-buffer builder
  clears its header without freeing its borrowed buffer.
* `strings.fields_iterator` / `split_iterator` update the remaining string
  header and return borrowed tokens. Procedure-style iterators are invoked on
  each analyzed iteration, so repeated releases and retained tokens are checked.
* `utf8.runes_to_string` creates independent owned output, with the selected
  allocator. Primitive numeric `basic.sum` reads elements and returns a scalar;
  it does not borrow the input or take responsibility for freeing it.
* `slice.sort_by` rearranges the existing elements. An inspectable comparator
  is analyzed with their provenance; an opaque comparator or changes to shared
  reference state still require review.
* `basic.pmap` owns a new outer result slice, separate from its jobs. Known
  callbacks, including generics and aliases, are inspected. Reference-valued
  results preserve their source lifetimes, and shallow outer cleanup leaves
  nested allocation obligations intact. Opaque callbacks and shared reference
  changes remain unverified. This model does not prove race freedom.
* `pop` carries an element's references into its result. Discarding an owned
  nested element still leaves an undischarged allocation; passing it to another
  collection does not itself imply a leak. Collection summaries can still need
  review when per-element cleanup depends on runtime lengths or loop budgets.
* Fixed-capacity append and `copy` copy element values, rather than the address
  of the source buffer. Inline records can therefore outlive that buffer;
  pointer/slice fields inside copied elements still borrow their original
  storage. `remove_range` releases neither the outer buffer nor owned nested
  elements. Removing an element never discharges its cleanup obligation.
* Builtin `free`, including constant aliases, releases its target. Same-named
  user procedures receive no builtin contract. The formatting reader models
  include `printfln`, `eprint*`, `fprintfln` and `bprintfln`; their inputs and
  registered custom formatter boundaries remain checked. `fmt.assertf` follows
  native argument elision under `-disable-assert`, and a known successful
  assertion does not format its message.
* The installed `core:encoding/endian` unchecked 16/32/64-bit little/big-endian
  getters and setters read/write supplied buffers without retaining ownership.
  Released buffer targets still produce lifetime findings.
* Standalone root-level `resize`/`reserve` can be verified when the dynamic
  buffer has one tracked owner and no other live view or deferred capture.
  References held by a caller or an enclosing expression remain a proof
  boundary; the analysis does not assume those temporary views disappear.

Known reference-free records, arrays and scalar results do not acquire invented
reference provenance merely because abstract parameter expansion reaches its
depth limit. Actual tracked address provenance, including addresses converted
to integers, is retained. Lifetime vet loads missing native result declarations
on demand, including imported namespaces exposed through `using`; it does not
assign ownership to a foreign scalar return. Foreign reference results and
unreviewed foreign effects still need review. This discovery runs only for
lifetime/leak vet, after native checking.

`strconv.parse_int`/`parse_uint` and the reviewed 64-bit variants read their
string and check optional output-pointer lifetimes. `os.exists` reads its path.
Reviewed `rand.choice`/`shuffle` preserve references within elements: choosing
does not clone a nested allocation and shuffling does not discard its ownership.
An explicitly opaque generator or exposed/replaced ambient generator retains
an unverified callback boundary.

The interpreter and cached proofs share the reviewed formatting, scalar math,
parsing, path-reader, endian and random-generation effect inventory. A helper
does not lose its proof merely because it calls one of these reviewed operations.
Argument evaluation, named argument order, default expressions and caller
reference provenance still apply. Borrowed formatting results cannot become
inline-value results. Custom formatters, replaced standard streams and exposed
file-stream dispatch keep their callback boundaries. Buffer-only formatting
does not acquire a dependency on standard output.
Pointer formatting retains the interpreter's verb-dependent consumption rules;
it is not upgraded to a definite pointee read by a cached print helper. Parser
count outputs overwrite their old integer provenance. Endian stores/loads
preserve encoded address provenance through the written byte positions, including
reordered named arguments. Formatting into a buffer containing tracked addresses
cannot count its overwritten bytes as a proven ownership-transfer path.

Native static slots persist across calls and are distinct per generic
instantiation. References retained in them are checked like other escaping
storage. A nil branch at a join is a real alternative, not an empty accumulator:
discarding an owner on one path must not be mistaken for unconditional transfer.
Bounded proofs cover local empty dynamic-array headers that are only appended
to and returned unchanged on every return path. Header replacement, opaque
address escape, different returned headers, and nested owned elements do not
receive that monotonic-header shortcut. Promotion skips edge-free values
without clearing existing uncertainty or explicit integer address provenance.

## Reviewed foreign contracts

The installed Odin `vendor:raylib` 6.x binding has narrow text/window contracts.
`DrawText` and `MeasureText` read their text argument during the call. Freed
text remains a lifetime issue. `InitWindow` and `SetWindowTitle` retain the title
pointer; replacement or `CloseWindow` releases that tracked borrow. An empty
`InitWindow` title can reuse the previously retained pointer, so its lifetime is
still checked. A locally scoped buffer cannot be exported as a persistent title.
The Odin `TextFormat` wrapper returns storage owned by the binding. Releasing that result with `delete` is a lifetime error. Registered foreign callbacks keep an explicit review boundary. Other foreign
functions, substituted collections and different binding major versions do not
receive these contracts by name alone.

These effects were reviewed against Raylib C revision
[`f5994221`](https://github.com/raysan5/raylib/tree/f5994221b4a1b57cae9e2f8871503cd309e12f14/src):
[`rtext.c`](https://github.com/raysan5/raylib/blob/f5994221b4a1b57cae9e2f8871503cd309e12f14/src/rtext.c)
and [`rcore.c`](https://github.com/raysan5/raylib/blob/f5994221b4a1b57cae9e2f8871503cd309e12f14/src/rcore.c),
including GLFW, SDL and RGFW title setters. They are lifetime contracts, not
claims that the graphics functions are allocation-free or pure.

`LoadImageFromTexture` creates an owned pixel-buffer obligation;
`UnloadImage` releases it. `ExportImage` reads the image and filename during the
call. `ImageFlipVertical` can allocate replacement pixels and free the previous
buffer: it is modeled as one current buffer only when there are no independently
retained pixel views, image copies, enclosing expression temporaries or opaque
callbacks. Otherwise the replacement remains unverified. An image copied by
value still shares its pixels. A normal memory `free` is not a substitute for
the matching resource unload. Image effects were reviewed in
[`rtextures.c`](https://github.com/raysan5/raylib/blob/f5994221b4a1b57cae9e2f8871503cd309e12f14/src/rtextures.c)
at the same pinned revision.

The installed `core:os` file APIs on Darwin, Linux and Windows have explicit
ownership contracts: `open`/`create` return an owned file on success; `close`
releases it through the native stream implementation. Standard streams are
borrowed native resources. Aliases preserve the same resource identity;
returning a file transfers its cleanup obligation. Closed owned-file use, duplicate
close and memory-free substitutes remain findings. Custom or copied `File`
records, changes to `impl`/`stream`, and other targets retain review boundaries.
Bounded success/error and standard-stream branch correlations are tracked.
More complicated resource choices can still require correlation the graph has
not proved; the model does not discard those warnings by assuming the open
succeeded. Qualified runtime globals are followed
through their real declarations; their native metadata is loaded only when
actually referenced by lifetime vet.
Closing a standard descriptor does not free its static `File` record; later I/O
can fail without being a memory use-after-free. `os.args` and its argument text
are borrowed process-lifetime storage owned by the standard library. Explicit
user reassignment of these globals still follows the newly stored references.

Contextually typed record literals and by-reference range bindings preserve
the same reference edges as explicitly typed records and direct assignments.
Expired scalar helper slots can be discarded without forgetting addresses held
by aliases, deferred work, or temporarily evaluated arguments. Reusing an
allocation site never revives an earlier freed allocation with a surviving
alias. If an analysis budget is exhausted, the diagnostic identifies that proof
boundary; skipped downstream cleanup is not reported as an invented leak.
Application formatters, a registry alias, a second registration or an
unverified teardown order keep the formatter boundary open. The reviewed
Thor number registry above is the only supported registration sequence. The
separate arbitrary-precision runtime and expression switches with statement
prefixes can also require manual review where no complete ownership model is
available. Growing
containers with outstanding views are not assumed to preserve their addresses.

## Intentional unverified cases

Use the existing declaration attribute, with an explanatory comment:

```odin
work :: proc(callback: proc(values: []int)) {
    // Reviewed: callback completes synchronously, never retains or frees values.
    @(vet_ignore={.lifetime_unknown})
    values ~:= make([]int, 100)
    callback(values)
}

scratch_work :: proc() {
    // Caller installs an arena and resets it after this work.
    @(vet_ignore={.leak_unknown})
    scratch := make([]int, 128)
    _ = scratch
}
```

Combine them with each other or convention rules:

```odin
@(vet_ignore={.lifetime_unknown, .leak_unknown, .immutable})
values := make([]int, 128)
```

The acknowledgement follows the originating declaration through tracked aliases
and views. It does not silence other allocations. A procedure annotation can
acknowledge unknown effects rooted in its parameters; it does not silence local
allocation findings with tracked storage origins throughout its body. A procedure annotation can also acknowledge
originless proof boundaries, such as a whole-procedure analysis budget.
Annotation does not grant callees a
trusted no-retain/no-free contract, and it never changes the graph analysis.
Definite lifetime and leak findings remain visible. `vet_ignore={.lifetime}` or
`vet_ignore={.leak}` is an error, as are misspellings and empty entries. Compiler errors and
ordinary scoped-owner errors cannot be suppressed. TLS offers supported rules
after `.` inside the rule set, filters prefixes, and omits already selected
rules. Braces are required even for a single rule. Existing constant-string
annotations remain compatible.

Normal builds and generated runtime code are unaffected. Vet's graph is local to
the request; type-independent library models and existing resolver facts are
reused, with explicit budgets instead of unbounded analysis.

## Optional procedure contracts

Vet infers slice effects from ordinary helpers. For a recursive helper, an
author can supply an invariant such as `@(contract={.read(xs), .return_view(xs)})`.
The compiler checks the body and the calling code before vet runs. A contract
error stops the build and cannot be suppressed with `vet_ignore`. A successful
check establishes only the specified ownership obligations. Run `thor vet` for
the project verdict. See [procedure contracts](vet-capabilities.md#procedure-contracts)
for the nine clauses, including exclusive access, multiple view sources and
conditional transfers. The ownership checker uses loop invariants to cover
repeatable transfers and checks each early exit after deferred cleanup.
It can also track field aliases, distinguish borrowed and owned results,
and check known callback targets. [Composing ownership contracts](ownership-composition.md)
covers recursive proofs, standard library operations and shared tickets.
A callback cleanup finding needs evidence for the actual result and a
completed proof of the calling code before vet can discharge it.

## Cached procedure proofs

Each vet request caches verified procedure summaries by declaration and generic
substitutions. Summaries cover reference-free value operations, non-retaining
readers and writers of pointers/slices whose elements are reference-free, and
verified scalar-global effects. Every global access has a constant/zero
initialization proof and a call-time check that its tracked value carries no
reference provenance. Global initializer calls are never skipped on a signature
alone; reference-bearing stores and disguised integer addresses fall back to
full analysis.
It verifies bodies, defaults and the complete dependency component before
publishing a summary, including recursive components. A signature, `fn` marker,
or readonly parameter alone is not a retention/cleanup proof. Failed proofs are
cached too, and use the existing graph interpreter.

Read masks propagate through helpers, named argument reordering, slicing and
`using` projections. Every summarized call still checks the lifetime of storage
it reads; header-only operations such as `len` do not pretend to read backing
storage. Values carrying tracked references cannot enter an inline-value shortcut.
Mutable runtime callback targets, deferred effects, allocation, reference-state
mutation, unreviewed foreign calls and reference-valued results retain
full analysis or explicit unverified boundaries. Unbound generic bodies are
checked at concrete call sites, rather than diagnosed as opaque external data.
Reads and writes propagate through recursive dependency components before any
member is published. Native assertion elision, known short circuits and
statically selected branches retain their normal evaluation semantics.

Summary construction is bounded to 16,384 AST visits per request, 1,024 per
dependency proof, 64 procedures per component, and the existing nesting limit.
Exceeding a summary budget falls back to ordinary analysis; exceeding the graph
analysis budget remains an explicit unverified warning. Cached summaries contain
contracts and read masks, never caller allocation identities. They add no runtime
tracking and are discarded after the request.

A completed standalone check of a procedure with no inputs or results can also save work at later calls in the same vet request. Vet first checks outstanding allocations on every normal exit. Reuse requires an isolated body and compatible caller state. Access to mutable globals, temporary allocator resets, opaque calls, active workers, or incomplete analysis keep the ordinary call walk. A body with a finding cannot earn this shortcut by suppressing it. The search limits stay the same.

### Exclusive buffer replacement

A bounded proof recognizes a local slice/dynamic-array owner that is deleted
and then replaced with a fresh allocation in the same block. Inline elements,
non-retaining operations and exclusive ownership allow old/new allocation
generations to share one abstract current-buffer slot across loop joins. The
proof never revives a separately retained old view. Global stores, escaped
element addresses, resets inside a live reference range, reference-bearing
elements and opaque calls prevent this equivalence. Call-time graph checks
also protect integer-carried addresses, captured cleanups and inherited aliases.
Missing or conditional cleanup and overwritten owners still produce findings.

Proofs and failures are cached by declaration and generic bindings. A scan is
limited to 4,096 nodes, with 16,384 nodes shared across the request; fresh-result
helper chains have an additional depth limit. The existing owning-header proof
also permits dead helper-local header slots to be discarded after builtin-only
append use has proved that their addresses cannot escape.

### Bounded recursive record summaries

Closed pointer/record graphs can use cached field-traversal programs. They cover
readers and writers of inline scalar fields, including mutually recursive
helpers, named argument forwarding and cycles. Programs follow only the fields
the procedure actually traverses. Every concrete call checks the referenced
storage again; scalar fields carrying tracked addresses prevent an inline-result
shortcut. Symbolic incoming parameter tails remain borrowed preconditions,
separate from unverified pointers returned by opaque code. Mutated caller state
does not inherit those preconditions.

The domain is limited to 16 record shapes, 128 program states and 128 visited
place/state pairs per invocation, within the existing summary construction
budgets. Oversized or unverified cases use ordinary analysis and keep explicit
review warnings. Reference-field mutation, pointer permutations, allocation,
cleanup, opaque effects, unsupported nested containers and reference-valued
results do not receive this recursive shortcut.

See the [local project audit](lifetime-project-audit-2026-11-22.md) for alias and
scoped-value regression coverage, remaining proof boundaries, and timings.
The [model and summary follow-up](benchmarks/lifetime-models-summaries-2026-11-22.md)
records the six additional models, 15 Puzzle cleanup validation, cached proofs,
and paired performance measurements.
The [static-storage and effect follow-up](benchmarks/static-lifetime-effects-2026-11-22.md)
records attributed immutability fixes, growing builders, owning-result proofs,
reviewed foreign contracts, broader cached effects and the new project sweep.
The [contract and recursion follow-up](benchmarks/lifetime-contracts-recursion-2026-11-22.md)
records shared library proofs, native file/image ownership, exclusive loop
replacement, bounded recursive programs, negative regressions and paired timings.

### Recursive helpers with borrowed parameters

A direct recursive procedure with no results can change counters, permutations
and other inline data through live pointers. Each recursive call must forward
the same pointer parameters in their original positions. An opaque argument
such as `^testing.T` can pass through inspectable helpers to reviewed testing
calls. Storing that pointer, taking a field from it or sending it to an unknown
callback requires further analysis.

Vet checks the procedure with symbolic inputs before reusing this rule.
All returning paths must preserve the borrowed storage and leave no unresolved
effects. Vet forgets scalar values that recursive calls can change. Callers
still have to supply live storage.

## Scratch storage, branch facts and task lifetimes

Cached proofs can include local fixed buffers, their non-escaping views, and
inline-element `new`/`make` storage whose cleanup is registered immediately with
`defer` or `~`. The proof still checks every use and every called procedure.
Header reassignment, escaping references, pointer/integer conversions, opaque
callbacks and unprotected early exits reject the shortcut. Fixed-capacity
append/pop/clear operations on inline elements can also participate; growing or
reference-bearing collections keep their full ownership analysis.

A bounded native-file predicate domain relates an open result to its error and
relates a selected handle to borrowed standard streams. Conditional absence is
recorded across branches for up to eight native file origins. It is not a general
path solver. Unrelated files still need their own cleanup, overwritten status
values cannot prove success, and opaque mutation discards the facts.

Reference-depth limits count pointer/collection edges rather than inline record
wrapping. At completed loop back-edges, expired addressed locals in the current
frame can be discarded only after checking live references, exported storage
and captured cleanup arguments. Caller-frame expression temporaries and all
surviving aliases remain protected.

The verified installed `core:thread` pool model covers `pool_init`, `pool_start`,
`pool_add_task`, `pool_finish` and `pool_destroy`. It tracks at most eight queued
call sites. Known callback bodies are inspected and rechecked at completion;
only callbacks without shared reference/cleanup effects receive the inline-effect
shortcut, with closed reference-free payloads. Runtime branch facts from the time
of scheduling cannot establish that contract; both runtime branches are checked.
Nil payloads require a callback whose parameter use proves that its data is not
accessed. Queued data must remain alive until completion. A payload leaving its
stack scope early, use after release, or destruction before finishing workers
remains a finding. Custom hooks, opaque callbacks, direct pool-record mutation,
copied headers and unverified lifecycle combinations retain review boundaries.
This is a lifetime model, not a race-freedom proof.

### Scoped borrows and cleanup across iterations

- A generator created with `rand.default_random_generator(&seed)` borrows
  the local state created by `rand.create`. Assigning it to
  `context.random_generator` in the same block keeps that borrow until
  scope exit. Deferred calls retain the context they captured. Returning a
  copy of the generator or context can still expose the expired seed.
- An allocation returned by a helper inside a loop can be released on each
  iteration. Vet drops a finished allocation from the next iteration's model
  only after checking for surviving aliases, outstanding cleanups and task
  references. A destroyed worker handle also needs a completed worker record.
- A procedure can return `rows[0]` and release each other owner with
  `for row in rows[1:] do delete(row)`. Vet follows the individually known
  slots in an exact slice, including in a deferred block. The outer slice
  still needs its own cleanup. Repeated aliases can cause a double release.
  Conditional cleanup and unknown indices use the ordinary loop analysis.

### Test memory tracking

Inside an `@(test)` procedure, vet follows the reviewed
`testing.expect_leaks(t, client, verify)` contract. With tracking enabled it
checks the client first and then the verifier. The verifier can inspect
`len(tracker.allocation_map)` and `len(tracker.bad_free_array)` while the
tracker is borrowed. Unknown callback targets, retained tracker references
and live allocations whose status after the reset is unclear remain
unverified. With `-define:ODIN_TEST_TRACK_MEMORY=false` the harness invokes
neither callback. Vet still checks their bodies independently.

These rules address lifetime and cleanup. A project using worker threads can
still receive an undetermined memory safety verdict.

## Allocator and byte-buffer checks

These checks belong to `lifetime`; they use the same definite/unverified codes
and never add runtime instrumentation or automatic source fixes.

* A release through two proven, different native allocator identities is a
  mismatch. Supported identities include the native heap and specific local
  arena instances. Pointer/slice/string releases use their selected allocator;
  dynamic arrays and maps use the allocator stored in their header. Scoped and
  deferred releases use the context captured at registration. Unknown allocator
  callbacks are not guessed to be distinct or interchangeable.
* Known byte storage has bounded extent/content metadata. Reviewed operations
  include `raw_data`, `mem.alloc`, `mem.copy`, `mem.copy_non_overlapping`,
  `mem.zero`, `mem.set`, byte indexing and unchecked endian reads/writes.
  Definite overruns, negative counts, nonempty operations on literal nil buffers
  and proven overlap in a non-overlapping copy are findings. Zero-byte operations
  do not require readable backing storage. Unknown lengths do not create a new
  definite buffer finding.
* `len(cstring)`, conversion of a C-string to a string, and the reviewed Raylib
  C-string consumers check known termination. Formatting also reads C-strings:
  native `fmt_cstring` converts to a string before dispatching on the format verb,
  including `%p`. A definite finding requires every
  possible tracked buffer to have no zero byte before the physical allocation
  ends. The physical storage can extend beyond a slice's logical end. Unknown
  contents, opaque writes, unsupported layouts and unresolved negative slice
  offsets do not become assertions that a terminator is missing.
* Byte contents use a uniform default plus at most 64 overrides. Branch joins
  retain only common facts. Copies preserve bounded known contents; formatters,
  I/O, summarized writers and asynchronous writers invalidate affected content
  facts. Potential growth invalidates stale extent facts. Encoded addresses keep
  their lifetime edges; partial raw byte copies cannot establish a verified
  ownership transfer merely by copying address fragments.

Cached writers invalidate scalar/branch facts as well as byte contents. The
effect follows forwarded fields and slice views back to their original storage,
including globals and every traversed node in a recursive writer. Readonly calls
and writes to inline array copies preserve the source's facts. A cached writer
cannot leave an old Boolean value that would hide a freeing branch.
Parallel `pmap` callbacks also check runtime branch alternatives rather than
assuming scheduling-time scalar facts hold across repeated callbacks. Comparing
their shared ownership effects ignores scalar-content changes, so writing an
integer alone does not become a shared-reference warning.

Cached summaries carry buffer-size and termination requirements to their actual
callers, including aliases and fixed-offset forwarding. Dependency propagation
has a 128-round limit and a bounded requirement size; unsupported cases use the
ordinary interpreter. These checks are deliberately incomplete for arbitrary
pointer arithmetic, non-byte layouts, external code and data races. Absence of a
finding is not a general memory-safety guarantee.

Call models distinguish named arguments from positional field expressions.
Passing `holder.pointer`, `holder.loc` or `holder.allocator` does not turn the
expression into a cleanup, location or allocator parameter annotation.

The [precision and memory-check validation report](benchmarks/lifetime-memory-checks-2026-11-22.md)
records regression coverage, remaining findings, measured vet costs and the
generated-code comparison for these checks.

## Bounded precision and additional memory checks

Field-only procedure summaries record the scalar fields actually read from a
by-value record, including nested fields and forwarding through aliases, named
arguments and generic specializations. An unused pointer field can be copied
without reading its pointee. Used pointer fields, address bits encoded in
integers, output stores and global retention retain their ordinary provenance.
Summary paths are limited to 16 fields and 32 projections per parameter. Failed
proofs use the interpreter rather than publishing a partial contract.

The separate convention preflight for prospective immutable reference bindings
is bounded to 100,000 abstract value slots, 4,096 procedure contexts and 200,000
proof checkpoints. Exhausting it keeps those reference edits manual; it never
turns a partial configuration or escape proof into an automatic correction.
Current-build validation still gates the advice. Correction validation also has
its own bounded proof. If it cannot finish, vet reports `thor/correction-unknown`
with no automatic edit rather than claiming that the proposed change compiles.
Already validated corrections remain available. These limits do not apply to
ordinary compilation or replace the lifetime/leak analysis and its diagnostics.

Empty slice literals have no backing-allocation lifetime, matching Odin. Empty
views of existing storage still retain their original references.

Loop joins discard completed helper-local slots only after checking remaining
aliases, pending caller expressions, deferred captures, allocator identities and
asynchronous borrows. A narrow two-buffer proof recognizes a verified header
swap followed by `resize(&second, 0)`. It canonicalizes analysis identities when
the buffers have distinct exclusive owners and the same allocator. It never
rewrites runtime swaps or assumes that a procedure named `swap` is trustworthy.
External views or ownership effects block that proof. A private allocation
released on a failure branch and returned as nil is distinguished from a live
successful result; returning or retaining the freed pointer still warns.

The physical-memory model extends the byte checks with:

* Target-aware sizes for supported primitive and fixed-array storage, typed
  accesses through raw pointers, element-scaled pointer offsets, and definite
  alignment violations. Custom/packed record layouts are not guessed. Unknown
  raw sizes, offsets or layouts remain unverified. Array/slice negative indices
  follow Thor's relative-index semantics rather than becoming negative raw
  offsets.
* Reviewed `mem.alloc`, `alloc_bytes`, `alloc_bytes_non_zeroed`, runtime allocation
  equivalents, `slice_ptr`, `byte_slice`, `ptr_to_bytes`, byte copy/fill/zero and
  `free_with_size` contracts. Borrowed headers retain the original allocation;
  a known nonzero cleanup size must match its original byte size. Zero is the
  native unsized-free convention. Unknown sizes are not guessed.
* Up to 64 definitely uninitialized intervals in known non-zeroed heap storage.
  Typed writes, partial callee writes, zero/fill operations and copies update
  those intervals. Byte copies transport known uninitialized ranges without
  treating the transport itself as a typed value read; later interpretation
  still checks initialization. Unknown
  writes discard the affected certainty; they do not prove a particular value
  initialized. This is deliberately separate from Odin's local `---` check.
* Integer overflow/narrowing facts used only when the resulting value feeds an
  allocation or reviewed buffer-size argument. These are unverified intended-size
  warnings, since wrapping can be intentional. Ordinary bit arithmetic elsewhere
  is not a new lint. Unknown runtime sizes do not become definite overruns.

Temporary `fmt.tprint*` and `fmt.ctprint*` results use the current temporary
allocator, including an explicitly substituted allocator and copied contexts.
Resetting that allocator ends the old allocation generations. New formatting
does not revive aliases to earlier strings; an independently cloned string
survives. The default per-thread temporary allocator is runtime-managed and does
not create an individual-delete obligation. Custom formatter hooks remain a
review boundary. Deferred allocator contexts and lexical/callee restoration
also include the temporary allocator.

[Checked workers](../runtime/workers/README.md) use explicit wait and
join operations. A borrower reserves the original allocation through all
aliases. A move retires the old aliases and creates an independent cleanup
obligation at join or receive. For a record, this applies to every owner.
Snapshots also need independent cleanup. Only a completed proof at the
specific result site can discharge the corresponding cleanup finding.

In addition to pools, reviewed `thread.create`, `start`, `create_and_start*`,
`run*`, `join`, `join_multiple` and `destroy` retain borrowed payloads until
completion. Single and polymorphic payloads, aliases and known callbacks share
the existing bounded callback interpreter. `destroy` waits for completion;
`is_done` alone does not prove it. Detached/self-cleaning handles cannot be safely
joined or destroyed, and detached borrows can outlive a local scope. Releasing
an allocation or resetting its arena while a worker may still access it warns.
Caller-provided contexts, unknown callbacks and shared ownership effects remain
unverified. This analysis does not establish race freedom or model arbitrary
foreign callback registration APIs. At most eight native worker identities are
modeled per root; further cases use the conservative boundary.

### Reuse Odin's existing memory diagnostics

Thor forwards these native checks through its original-source projection:

```sh
thor vet -vet-nil-deref -vet-uninitialized -vet-atomic-access
```

They retain Odin's error policy and installed-SDK availability. Native stack
escape analysis, checked bounds/type assertions and sanitizer options also keep
their existing behavior. Thor does not implement a second local nil, `---`,
atomic-access or runtime bounds checker. In particular Odin regards passing a
local's address as initialization; Thor's additional heap/range checks address
only the separately tracked operations above. These facilities remain bounded
diagnostics, not a guarantee about unchecked foreign code or every heap read.

The existing intrinsic catalog supplies the list of atomic operations. Thor
models their reads/writes and retained pointer values for lifetime purposes;
Odin continues to check atomic ordering and ordinary versus atomic access.
Atomic scalar helpers therefore need no opaque-retention warning. Pointer
stores keep their possible escaping references, and atomic accesses to freed or
definitely uninitialized heap storage are still checked.

The [expanded precision and memory-analysis report](benchmarks/lifetime-memory-expansion-2026-11-22.md)
records this round’s regression, upstream and performance validation.
