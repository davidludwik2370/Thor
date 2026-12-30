# Stage 7 · Checking the shipped compiler against the memory model

[Roadmap](memory-roadmap.md) · [Audit](memory-audit.md#7-correspondence-checks) · [Rule inventory](memory-inventory.md) · [Inputs](../practical/correspondence_cases.py) · [Checks](../practical/correspondence.py) · [Source locations](../practical/correspondence_sites.py) · [Reviewed results](../practical/correspondence.json) · [Regression tests](../../tests/test_practical_correspondence.py)

## What this establishes

For these inputs on macOS AArch64 the observed compiler decisions, generated
effects and runtime results agreed with the checks below. The deliberately
invalid functions failed at their original sites. The unsafe caller was
identified by vet and was never run. A program printing the expected result
can still fail the comparison.

The five P7 entries are comparisons with consequences of the formal rules.
Lean checks implications in the model. The Python runner observes real files
and command results. It does **not** derive the full premises of those
implications from a Rust execution. Keep the model inventory at 437 of
626 proved. No production slot is discharged by this comparison.

## Handoffs

Names omit the common `Practical.` prefix. The checker links the entries
to the reviewed declarations, bootstrapping from the
[Stage 6 review](verdict-proof.md), [selected results](../practical/selected.md)
and [ownership results](../practical/ownership.md).

| Inventory item | Model result and required premises | Independent observation and control |
| --- | --- | --- |
| `names-location` | `Seq.captured` evaluates a given ordered operation list like its source specification, with the same initial state and index. It assumes the right operations have been selected. | Two nested negative subscripts log −1 then −2 exactly once, followed by 5. Derive byte offsets, line and column from the raw input, including after inserting a UTF-8 comment. Match the inner value and query helpers, outer helper, capture and local guard. Change a location, repeat the bound or move a helper to the wrong source span. |
| `phase-run` | `Stage.Image.separate` separates reachable addresses of two reconstructions of the same image given two rebuilds, ordered allocation frontiers and paths from roots. It says nothing about sharing *within* one image. | Inspect two `#run` sites for a record holding a dynamic collection of two slices. Check the three allocations per site and both payloads. Mutate row zero of one result and row one of the other. Compare all four rows with independently updated lists. Also substitute the wrong row, initializer or destroy target. |
| `phase-cache` | `Memo.exact_reply` needs a sound disk and a successful read. `Memo.atomic` describes staged chunks, restart and commit in the abstract journal. | Keep source path, byte count and modification time constant. Inspect publication, cache counters, certificates, exact emitted bytes and execution for both inputs. Restore one program with the other program's record under its key. Require repair and agreement with a clean bypass. |
| `tool-errors` | `CheckedFn.Whole.checked` requires checked entry and a visited state. `Verdicts.Guarantee.feasible` equates an unsafe verdict with existence of a confirmed witness. `Verdicts.Report.sound` connects the model report and status to its decision. | Use a live alias and the same alias after release. Require exit 3 and the ordered eight-event trace for the latter, including both aliases, release, callee read and caller. Separately require exit 1 for broken checked functions and invalid spread syntax. Swap opposite-branch cleanup notes under the same primary error. |
| `emit-certificate` | `Own.Composition.callback_after_loop` needs local simulation, a tracked walk, binding, forwarding, range and permission for every selected exit. `Storage.read` needs a fitting member of the accepted branch summary and a valid range. `Cleanup.Review.safe` and `Calls.Table.safe` need successful checks for the actual start and call table. `Generic.dispatch` needs the captured target, arguments, key, entry and body execution. `Exits.reverse_once` needs the actual registrations and completed drain. `Joint.compose` requires readiness, preparation and matching inputs. `Verdicts.Guarantee.clear` requires a safe model decision. | Construct both loop paths before invoking Thor. Check the surviving view, opposite deferred release, final callback, selected flag, returned value and outstanding allocations. Reverse the selection on either or both arms. Independently check exit markers, replacement, captured constants, required versus automatic evaluation and named arguments. Remove a generated package or bind a step to the wrong source with equal output. |

## Request and evidence boundaries

* Hash all active source bytes by file, ordered language options and the
  selected host target. Bind each observation to that request and command.
  Record compiler and Odin versions and binary digests before and after the
  campaign. Use fresh output directories and disposable per-project caches.
* Check the actual manifest, configured collection roots, delivered Odin,
  every source map and each requested certificate. Check copied bytes,
  complete segment coverage and the original and generated locations of
  selected operations. Reopen the delivery after execution. Compare file sets
  and digests across commands on a common input after binding their different
  output roots. The digest of a location map includes the original path.
* Check certificate inventory, byte bindings and the focused control sites.
  Derive control operands from the original headers, bodies, defers and
  returns. Check subtree boundaries against source containment. These
  templates have one control occurrence per source span and no inline
  aggregate types in procedure headers.
  The explicit `-define:LEFT=false` case runs without a certificate and
  must produce 4 instead of 7. Do not count it as certified. Independently
  build successful standalone outputs with native Odin, supplying collection
  paths, the selected define when present and a destination. No edits or retries.
* A guard's local `checked=true` is the source directive. Global
  `-no-bounds-check` still controls runtime bounds checks. None of the
  release controls relies on an assertion to execute an effect.
* Check all unresolved operations against source byte ranges and messages.
  Keep possible leaks, separate lifetime findings, unknowns, compiler
  refusals and feasible unsafe traces distinct. A change in observed output
  does not authorize changing the predictions or replacing the reviewed file.

## Local review

Thor 0.41.12 and Odin dev-2026-10, revision `8169255b9`, on macOS AArch64.
The record includes the exact binary identities. Of 79 requests, 63
exercise vet. Sixteen more repeat eight build and run comparisons with
`-disable-assert` and with `-o:speed -disable-assert -no-bounds-check -no-type-assert`.
There are 78 build, 63 vet, 27 transpile and 43 run commands in this matrix.
Of the 27 standalone requests, five were rejected, 21 delivered a
certificate and one used the explicit configuration.
Within the 79 requests, 69 built executables, 22 standalone Odin
executables and 34 direct runs produced the expected results. Ten cache
executions and twelve allocation checks bring the total to 147 per pass.

The ordinary shell command on this Mac resolved to `~/Thor/thor`.
Its launchers and release compiler matched the reviewed binaries byte
for byte. Five vet reports and three runs from disposable project
directories also matched. These included the two branch selections
(7 and 4), a rejection on the other arm, the unsafe caller and the
four reconstructed rows.

| Vet group | Safe | Unsafe | Undetermined | Rejected by Thor |
| --- | ---: | ---: | ---: | ---: |
| Earlier 42 | 35 | 0 | 6 | 1 |
| Changed premises | 0 | 0 | 6 | 0 |
| Mixed ownership, reconstruction and guard cases | 5 | 1 | 5 | 4 |
| **Total** | **40** | **1** | **17** | **5** |

All original verdicts matched. Each of the six earlier inconclusive cases
and its paired control remained inconclusive. Five pairs have identical
printed results. These results narrow where to investigate. They do not
establish a unique cause for the remaining gaps.

| Pair | Single change | Remaining first boundary |
| --- | --- | --- |
| `inline-field-address` | Replace −1 with the corresponding positive field index | Local borrow through `last` |
| `row-spread` | Read the source row by index instead of the iteration binding | Collection and spread statement |
| `named-zip` | Put the named columns in declaration order | SOA representation |
| `captured-call` | Require explicit compile-time requests, leaving the automatic call at runtime | Generic `outer` call |
| `captured-run` | Change the second captured constant from 4 to 6 | Generic `outer` call, despite the expected change from 8 to 10 |
| `query-parameter` | Replace the unevaluated type query with its explicit type | Local borrow or argument contract for `wrap` |

The deferred-read replay moved both registration-order examples
(`order` and `order-control`) from undetermined to safe. The other five
unknowns were the nondefault callback configuration (no reviewed
initialization profile), both nested results (storage effects of `#run`) and both nested
index examples (statement containing the computed access). The record retains
all 63 explanations and their source spans.

The positive cases `choose`, `replaced` and `access` were safe. Three
opposite-owner variants, a missing named cleanup and the invalid outer
spread on a type query were rejected. The stale alias variant of `access`
produced the expected unsafe trace. In particular, a fault in the arm that
the default caller does not select must still reject the function.

### Additional checks

* **Ten cache states** covered cold, warm, partial pending write beside
  a published entry, abandoned write alone, truncated entry, changed bytes,
  changed warm entry, wrong record at the old key, repaired warm entry
  and an uncached build. Each request also compiled and ran the standalone
  output. Each of the two payloads had consistent evidence across its
  states. Both the generated result and certificate changed with the input.
* **Twelve tracked runs** repeated four programs in three profiles.
  Both branch selections and the fully cleaned nested result ended with
  no outstanding tracked allocations. Omitting the second destroy printed
  exactly the same rows and left one dynamic backing and two slices every
  time. The positive printed result alone would have missed that omission.
* **Lifetime precision** remains separate. The independent lifetime pass
  reported four advisories per selection on the branch-dependent release,
  final cleanup and callback read. It loses the relationship between the
  branch, surviving owner and borrowed view. Even the default safe project
  retains these advisories. The two nested cases each had a possible leak
  at `{rows}` and two unresolved destroy calls. No definite leak or cleanup
  budget stop was reported. Successful selected runs cannot discharge
  these findings for arbitrary arguments. Keep them until a general proof
  covers each site and calling context.

## Issues addressed in the comparison

The first version checked only the first unresolved span. It now checks
and records every reason. A certificate operand could also be inside
the correct file but outside the expression it described. Moving an
operand or a subtree boundary to another valid position now fails even
when the executable still prints the expected result. Cache evidence
also needs the right command and both file digests. These are repairs
to the comparison. No tested request established a compiler defect.

## Replay

Run at the repository root with the current release compiler built and Odin
on PATH. The first command checks the reviewed record offline. The second
runs the complete local comparison in temporary directories. The unit tests
include live controls and deliberately changed evidence.

```sh
python3 -m verification.practical.correspondence recorded
python3 -m verification.practical.correspondence check
python3 -m unittest tests.test_practical_correspondence
```

For new evidence, use `candidate --out <new-file>` instead of `check`.
Review the actual differences before updating the pin. A clean replay uses
new paths and may have new digests. For the same toolchain, compare outcomes,
traces, diagnostics and advisory details after checking the path-dependent
bindings inside each run. On another toolchain only the independent checks
and applicable regression floor carry over. To rebuild the Lean results use
`python3 -m verification.practical.selected check` and
`python3 -m verification.practical.verdict_proof check`.

## Limits

The runner checks focused patterns in controlled snippets. It cannot inspect
the private Rust search state, all possible paths, physical allocation
identities or actual free counts. Cache states simulate interruptions and
say nothing universal about crash timing or filesystem atomicity. Native
Odin execution, Rust and the operating system remain external. The
[production inventory](production-inventory.json) still has one observer
and 28 proofs open. None of these observations licenses a broader safe
verdict or removal of a compiler check.
