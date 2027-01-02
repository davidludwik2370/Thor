# Comparing concrete lifetimes with fn and vet

## Release requirement

`python3 tools/test_tiers.py release` runs the [complete comparison](release_memory.py)
after the Lean audit. The commands below run individual groups for development.

| Group | Programs | Static commands |
| --- | ---: | ---: |
| Baseline | 2,496 | 3,000 |
| Growth, nested storage and loops | 7,488 | 9,984 |
| Composition, exits and specialization | 6,336 | 8,448 |
| Maps, keys, arenas and analysis limits | 2,640 | 2,976 |
| Mixed operations | 10,002 | 13,336 |
| Second mixed seed | 3,072 | 4,096 |
| [Ownership interactions](#ownership-interactions) | 1,212 | 1,512 |
| Total | 33,246 | 43,352 |

The runner checks each source plan, command order, outcome and diagnostic
against the independent model. The five groups from growth through the second mixed seed
share inputs and expected observations with [Lean](memory_cross.py).
Only modeled valid inputs run in the 5,268 native and staged observations.
The release also requires 100 cache observations in order, including edits
and restoration of the original program.

The [regression inventory](release-regressions.json) pins the source plans
and 136 required test methods. A separate [live comparison](correspondence.py)
runs 211 commands across 79 requests, including all 42 programs in the
[disagreement register](disagreements.md), plus 10 cache histories and
12 tracked runs. Each request has its own
expectation. Some explicitly allow an undetermined verdict. A passing release
establishes agreement on these inputs, without extending a proof to arbitrary
compiler executions.

## Ownership interactions

Run the Stage 5 group on its own after building the compiler. Use a new output path.

```sh
python3 -m verification.practical.memory_campaign --round five --jobs 3 --native --out /tmp/thor-interactions.jsonl
```

The [generator](memory_interactions.py) computes storage identities, values
and first faults before invoking Thor. The [regressions](../../tests/test_memory_interactions.py)
check every input with separate formulas. This group adds executable checks.
It does not extend the Lean theorem.

| Cases | Programs | What changes |
| --- | ---: | --- |
| Nested record aliases | 144 | Inline copies, windows, saved field views and deferred reads |
| Recursive factories | 144 | Direct and callback calls, clone independence, independent live results |
| Callback rebinding | 144 | Values, tables and sliced tables, saved targets and late dispatch |
| Arena generations | 192 | Reset, destruction, reinitialization, sibling views and owned copies |
| Relocation | 288 | Reserve, append and resize within or beyond capacity, stale and refreshed records |
| Evaluation order | 144 | Negative indices, short circuits, competing arithmetic stops and defer |
| Checked function entry | 48 | Direct, generic and reassigned callbacks with a bounds check |
| Borrowed returns | 24 | Direct views and projections through generic records and arrays versus clones |
| Contract results | 48 | Recursive consumption, returned views and independent owners |
| Conditional transfers | 36 | Source aliases, destination ownership and both exits |

The 216 checked functions and 84 callers of explicit contracts each exercise
both Boolean inputs. Both `transpile` and `vet` must agree, with the expected
diagnostic at the offending site for an invalid body. The other 912 programs
use one concrete caller each. An unsafe verdict needs a trace linking the
expected owner to the invalidation and final read in execution order.
Abstentions require a reason. Each family has separate minimum decision counts.

### Sliced callbacks and bounds traps

A fixed callback array owns its slots. Copying the array gives the copy
independent slots. Slicing shares the original slots, even after reassignment
of the whole array. Saving a callback captures the target at that point.
The [window tests](../../tests/test_project_callback_windows.py) also cover
overlap, nested slices, unknown indices, iteration and scope exit. If a loop
rebinds its slice to a different window before another load, vet stops.
To keep the loop stable, iterate over a separate copy of the header.

The same 912 procedure calls went from 836 to 892 definite verdicts
(616 safe and 276 unsafe). The release comparison requires 72 safe and 72
unsafe callback decisions, including all 48 window cases.
A checked bounds trap ends a path safely if the other operand is also
known to be safe or to trap. Both independent integer reads are checked
before deciding. Short-circuit operators still evaluate only reachable operands.
The following 20 calls require an undetermined verdict with a specific source
range and reason.

* In 12 calls a stale argument violates a checked function's live-input
  contract, but a bounds check would stop the projected read. Keep the
  storage live through the call and fix the index.
* In eight expressions an unordered sibling could read released storage
  before the other operand traps. Put the reads in separate statements
  and keep the storage live through the last read.

The runner excludes invalid inputs, uncertain stops and definite traps
from native execution. Only positive controls run under checked,
assertion-disabled and unchecked optimized builds, with an additional
`#run` comparison for checked functions. Each native batch preserves the
complete common helper declarations, including multiline contracts.

## Run the baseline separately

Run these commands from the repository root with the native toolchain installed.
Choose a new output path for each run.

```sh
python3 tools/build_compiler.py
python3 -m verification.practical.memory_compare --out /tmp/thor-memory.jsonl --jobs 3 --native
```

The default run checks 2,496 generated source files with 3,000 static invocations.
`--native` also checks the values returned by valid functions and the concrete deferred procedure calls that the model classifies as valid.
The [regular tests](../../tests/test_generated_memory_compare.py) run a smaller
selection and check the generator and comparison code, including deliberately
incorrect results. [TLS tests](../../tests/test_fn_safety_tls.py) check the
highlighted read after unsaved changes.

## What counts as a disagreement

The [model](memory_cases.py) assigns a fresh identity to each allocation.
A copied view keeps its identity and offset even when the original variable
changes. A read requires a live allocation. A release requires the live owner
at offset zero in these programs. Deferred expressions use the bindings at
scope exit, in reverse order. The model records the first fault. Expected
outcomes come from enumerating the concrete inputs without using Thor's parser,
abstract states or diagnostics.

* The model tries each checked entry with its Boolean parameter set to true and to false.
  Either path can invalidate the function. Both transpile and vet must refuse an
  invalid function with the lifetime diagnostic on the actual read. A different
  compile error fails the comparison. All valid functions in this set must
  compile and receive a safe verdict from vet.
* Each ordinary procedure project has one concrete entry. A safe verdict must
  agree with that execution. An unsafe verdict needs exit code 3 and a trace
  ending at the modeled first fault. An undetermined verdict needs an
  explanation. In the current six families even one lost decision fails
  the regression floor. The runner requests lifetime and leak diagnostics.
  The comparison concerns memory access and release, separate from leak reporting.
* Native batches require no modeled faults or outstanding allocations.
  Checked functions run on both inputs. Deferred procedures run only on the
  particular input modeled by each valid entry, since the other input may
  be invalid. Explicit comparisons and panics check results in checked,
  assertion-disabled and unchecked optimized builds. Functions also run
  through `#run`. The tracking allocator observes the final executable.
  It does not establish how the compile-time evaluator managed its own allocations.

## Four additional groups of checks

Run the [extended comparison](memory_campaign.py) independently of the
original 2,496 sources. Each output must be a new file.

```sh
for part in one two three four
do
    python3 -m verification.practical.memory_campaign --round "$part" \
        --out "/tmp/thor-memory-$part.jsonl" --jobs 3 --native || exit 1
done
```

The [first three groups](memory_products.py) enumerate small combinations.
An ordinary procedure has one concrete caller. A checked function must work
for both values of its argument, even when the caller uses only one.

1. Compare a saved view with a refreshed one after growing a buffer. Vary
   spare capacity, offsets, copied arrays, shared rows, loop counts, swaps,
   early loop exits and deferred assignments. For growth beyond capacity the
   model chooses a permitted move. A saved view must work even if the buffer
   moves for a safe verdict to be justified.
2. Track independently returned owners through named and unnamed results,
   helper calls, generic specializations and callbacks. Compare explicit
   return values with reads at scope exit, varying cleanup order.
3. Distinguish map entries from their payloads, set storage from borrowed
   string bytes and an arena's old allocations from its new ones. Exercise
   both sides of existing analysis limits. Compare cold checks with repeated
   same-path edits from valid to invalid and back, including failed builds.
4. [Mix four to nine operations](memory_mixed.py) per sequence. Each sequence
   produces two concrete procedure calls and one checked function. The default
   is 3,334 sequences with seed 73129. Use `--seed` and `--count` to explore other
   inputs. For the first few disagreements of each kind the runner tries
   deleting one operation at a time, recomputing the model and rerunning the
   same command. It keeps the input, fault on each path and discrepancy fixed.

The [regressions](../../tests/test_memory_campaign.py) include deliberately
incorrect verdicts, wrong trace locations, missing positions, changed loop
bounds and a test of the reducer. The default comparison also enforces
minimum counts of correct safe and unsafe decisions separately per family.
An explained `undetermined` result still counts as unresolved. Only valid
inputs are executed. Here `--native` samples up to 12 positive programs
per family, entry kind and helper variant, with the same build modes as
the original comparison.

### What the execution check can establish

The [storage regressions](../../tests/test_vet_storage_composition.py)
check which allocation a read reaches. They also cover cases where a
concrete trace would require guessing.

* An arena can be initialized again after destruction. Older views still
  name the retired generation. A copied map header supports reads while
  its table stays stable. Extracting a slice before removal preserves the
  slice's own identity and offset.
* A copied inline array has its own record slots. Slices share slots.
  A simultaneous assignment reads the old contents of every source first.
* Vet can follow checked straight-line factories that return distinct whole
  integer buffers, including named results and forwarding. It checks the
  actual generic instance and callback target. A checked scalar reader
  must establish the specific access before a stale argument can supply
  an unsafe trace.
* A set table and the bytes of its string keys have separate lifetimes.
  Cloning or combining tables can preserve a borrow. Removing a key only
  ends that table's borrow. Unknown formatting and ambiguous origins for
  equal keys can still block the proof.
* A range iteration consisting solely of a local scalar slice allocation
  and its matching cleanup preserves outer storage. This also holds when
  cleanup is guarded by positive length. Other effects still require
  ordinary analysis.
* For an integer dynamic array with known length and capacity, the check
  follows saved headers, views, and direct single-element append, reserve
  and resize operations. Growth can fail, succeed in place, or relocate.
  A newly acquired view follows the current header. An earlier view might
  still name retired storage.
* An unknown condition requires checking both continuations. A fault
  reachable only under an unproved choice cannot establish an unsafe verdict.
  Narrow integer stores through aliases retain exact values when the
  subsequent conversion to `int` is known. An opaque overwrite drops the
  previous value.

These are bounded rules. The limits remain 32 executions, 16,384 execution
steps, 4,096 structural steps and depth 80. A safe verdict concerns the
checked entry point under the reported configuration. Leak checks remain
separate.

### Results after the storage extensions on macOS arm64

The same 26,466 sources gave 34,744 static checks. Every definite answer
from the earlier run stayed the same. All 18,188 procedure calls received
the modeled verdict, including 6,209 previously undetermined calls. Each
unsafe trace ended at the modeled access. The [comparison](memory_campaign.py)
now requires the full count of correct safe and unsafe calls separately
in every fixed family.

| Procedure family | Safe | Unsafe | Newly safe | Newly unsafe |
| --- | ---: | ---: | ---: | ---: |
| Growth and saved views | 1,248 | 288 | 1,248 | 288 |
| Nested rows and copies | 960 | 960 | 640 | 640 |
| Exact loops and jumps | 768 | 768 | 0 | 0 |
| Returned owners and helpers | 768 | 768 | 720 | 768 |
| Deferred and early exits | 1,152 | 384 | 0 | 0 |
| Specialized calls and callbacks | 768 | 384 | 640 | 384 |
| Map entries | 384 | 384 | 192 | 128 |
| Borrowed set keys | 160 | 128 | 112 | 128 |
| Arena generations | 432 | 144 | 24 | 24 |
| Analysis limits | 336 | 336 | 225 | 48 |
| Seeded combinations | 3,830 | 2,838 | 0 | 0 |
| Total | 10,806 | 7,382 | 3,801 | 2,408 |

Both commands accepted all 3,365 valid functions and refused all 4,913
invalid functions at a modeled read. All 100 cache replays agreed with
their cold references. The native sample matched on 516 paths per build
profile and 312 through `#run`. An additional run of round four with
`--seed 291226 --count 512` matched on 2,048 checks of 1,536 programs.

These figures cover the selected inputs. For example, the dynamic array
tests allow relocation whenever the request exceeds capacity. An unsafe
trace can exhibit this permitted outcome even when a particular native
run happens to grow in place. Tests for unknown branches and other
operations beyond these families still require vet to report uncertainty.

### Before the storage extensions on macOS arm64

Both commands accepted all 3,365 valid functions and refused all 4,913
invalid ones at a modeled read. Vet gave a safe verdict for every accepted
function. The procedure columns below count concrete calls with a single
input. Each unsafe trace ended at the modeled fault. The two rightmost
columns split the cases vet could not decide by the model's prediction.

| Family | Valid fn | Invalid fn | Safe | Unsafe | Undetermined, valid | Undetermined, invalid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Growth and saved views | 480 | 288 | 0 | 0 | 1,248 | 288 |
| Nested rows and copies | 296 | 664 | 320 | 320 | 640 | 640 |
| Exact loops and jumps | 276 | 492 | 768 | 768 | 0 | 0 |
| Returned owners and helpers | 192 | 576 | 48 | 0 | 720 | 768 |
| Deferred and early exits | 480 | 288 | 1,152 | 384 | 0 | 0 |
| Specialized calls and callbacks | 192 | 384 | 128 | 0 | 640 | 384 |
| Map entries | 0 | 0 | 192 | 256 | 192 | 128 |
| Borrowed set keys | 0 | 0 | 48 | 0 | 112 | 128 |
| Arena generations | 0 | 0 | 408 | 120 | 24 | 24 |
| Analysis limits | 0 | 336 | 111 | 288 | 225 | 48 |
| Seeded combinations | 1,449 | 1,885 | 3,830 | 2,838 | 0 | 0 |
| Total | 3,365 | 4,913 | 7,005 | 4,974 | 3,801 | 2,408 |

The 26,466 sources gave 34,744 static checks. No definite verdict
contradicted the model. In particular, the 2,408 unresolved faulty
procedure inputs were gaps in detection at that point. The original 3,000 static
records were unchanged. These are finite comparisons on selected inputs.

The previous compiler refused 96 valid functions after conditional growth,
84 with exact small loops and three with conditional replacement. The
checker now keeps the path-specific owner through shared cleanup and
return, within the existing two alternatives. It uses literal bounds for
simple locals with no other uses and can decide a guard when an exact
index comparison fixes its result. A saved alias keeps its old identity.
Mutable or aliased bounds still need independent evidence.

All 366 input paths of those 183 functions matched the model under
allocation tracking in checked, assertion-disabled and unchecked optimized
builds. A separate sample across the four groups matched 516 paths per
native profile and 312 through `#run`. All 100 same-path checks agreed with
their cold references.

## Shadowing and simultaneous assignments on macOS arm64

The same 1,992 concrete procedure entries now all have definite verdicts.
The independent model and the search limits are unchanged. The 504 checked
functions still give the same answers through both commands. The 240 valid
functions compile and receive a safe verdict. Both commands refuse the 264
invalid functions at the expected read.

| Procedure family | Safe | Unsafe | Newly decided |
| --- | ---: | ---: | ---: |
| Select a view, save it and rebind the slot | 192 | 96 | 72 |
| Release and allocate again under the same name | 96 | 48 | 0 |
| Deferred reads and cleanup order | 192 | 96 | 0 |
| Two-input conditions, switches, loops and shadowing | 384 | 384 | 112 |
| Copied or reassigned callback entries | 108 | 108 | 72 |
| Immediate and deferred owner selection | 144 | 144 | 0 |
| Total | 1,116 | 876 | 256 |

All 140 newly safe and 116 newly unsafe answers matched the concrete
model. Every unsafe trace ended at the modeled first fault. The previous
definite records were unchanged. The three-worker static comparison took
68.24 seconds against 66.62 seconds before the change, one run each.

The native batches matched all 2,496 expected path and build-mode results.
In a separate local check, the 140 newly safe procedure entries each ran
as standalone programs with allocation tracking in checked, assertion-disabled
and unchecked optimized builds. All 420 executions passed.

* A declaration evaluates its initializer before it hides the outer
  binding. Scope exit restores the outer binding between the appropriate
  deferred actions. The allocations remain shared through existing aliases.
* Simultaneous stores read inputs and identify distinct destinations before
  committing a write. Offsets distinguish row slots in a shared allocation.
  A copied callback table has its own slots even if the two tables start
  with identical contents.

The [additional tests](../../tests/test_project_scope_swaps.py) include
multiway rotations, nested cleanup and cases where vet must remain
conservative. Repeated destinations, effectful expressions, unresolved
targets and unknown indices can still prevent a decision. Complete
resolution here applies only to this finite set of inputs.

## Earlier deferred reads comparison on macOS arm64

The same 3,000 static checks on the same sources gave 608 additional safe
verdicts and 412 additional unsafe verdicts. Every earlier definite answer
was preserved. Each unsafe trace ended at the first fault predicted by the
model. Both commands still refused all 264 invalid functions, and all 240
valid functions compiled and received a safe verdict.

| Procedure family | Safe | Unsafe | Undetermined, valid | Undetermined, invalid |
| --- | ---: | ---: | ---: | ---: |
| Select a view, save it and rebind the slot | 144 | 72 | 48 | 24 |
| Release and allocate again under the same name | 96 | 48 | 0 | 0 |
| Deferred reads and cleanup order | 192 | 96 | 0 | 0 |
| Two-input conditions, switches, loops and shadowing | 328 | 328 | 56 | 56 |
| Copied or reassigned callback entries | 72 | 72 | 36 | 36 |
| Immediate and deferred owner selection | 144 | 144 | 0 | 0 |
| Total | 976 | 760 | 140 | 116 |

That pass decided 1,736 of 1,992 procedure entries, including all dedicated
deferred reads. Its remaining 256 cases involved shadowing
in conditional blocks (112), parallel swaps of view slots (72) or swaps
in callback tables (72). Some of these combinations also use `defer`.
The comparison found no false safe verdict. It left 116 modeled faults
without a definite verdict at the time.

Both local passes produced identical static records. All 192 valid deferred
procedure inputs and all 480 valid function inputs matched the model in
checked, assertion-disabled and unchecked optimized builds. The 480 function
inputs also matched under `#run`. Only inputs classified as valid were executed.
The [scope-exit tests](../../tests/test_project_deferred_reads.py) also check
the source location of a stale argument when a bounds trap prevents vet
from establishing that the read executes.

## Initial macOS arm64 comparison

The first two columns count distinct checked functions. The rest count concrete
procedure projects. Each of the 264 invalid functions was refused by both commands.

| Family | Valid fn | Invalid fn | Safe | Unsafe | Undetermined, valid | Undetermined, invalid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Select a view, save it and rebind the slot | 96 | 48 | 24 | 12 | 168 | 84 |
| Release and allocate again under the same name | 24 | 48 | 16 | 8 | 80 | 40 |
| Deferred reads and cleanup order | 72 | 72 | 0 | 0 | 192 | 96 |
| Two-input conditions, switches, loops and shadowing | 0 | 0 | 232 | 232 | 152 | 152 |
| Copied or reassigned callback entries | 0 | 0 | 48 | 48 | 60 | 60 |
| Immediate and deferred owner selection | 48 | 96 | 48 | 48 | 96 | 96 |
| Total | 240 | 264 | 368 | 348 | 748 | 528 |

The previous compiler rejected 96 valid view selections and 48 valid owner
selections. It lost the relationship between separate tests of the same
unchanged Boolean and considered impossible combinations of reads and cleanup.
The checker now keeps that value in the existing two alternatives for a
qualifying Boolean parameter. It forgets conflicting values when merging paths.
The optimization covers direct and negated tests of the first Boolean parameter
when all its uses qualify. It does not speculate about mutable locals or
repeated calls. No search limit changed.

No definite verdict disagreed with the model. In this initial run, vet
could not decide 528 faulty procedure projects, including all 96 faults
in the dedicated deferred read family.
This is bounded evidence for the selected programs. It does not cover
arbitrary inputs, unbounded loops, concurrency or all cleanup mechanisms.
