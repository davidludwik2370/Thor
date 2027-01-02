# Independent translation checks

[Roadmap](../phase3/evidence-roadmap.md) · [Original fixtures](independent_cases.py) · [Indexing fixtures](indexing_cases.py) · [Replay](independent.py) · [Regressions](../../tests/test_independent_translation.py)

The independent release check compares emitted Odin with the
specified transformation for each program. It runs before the separate
project replay. Ordinary builds do no extra work.

## Evidence for each source

1. The current compiler must accept the unmodified source with `thor check`,
   including sources beyond the reader's coverage. A failure retains its
   diagnostic and stops the check.
2. Reconstruct a project from source and actual emitted Odin. Check the file
   sets, token accounting, names, type identities, calls and interface
   contracts. Replay the linked model in Lean with `ThorLink.project`.
3. Ask Thor for a certificate, independently read the delivered files and
   replay it with `ThorCertificate.preserve`. Require the same input and
   output bytes, accounting, resolution and interface evidence on both paths.
   Both paths share the model and readers. A saved compiler claim alone
   cannot satisfy either check.
4. For each negative control, edit one site in the actual output, tokenize
   again and require Lean to establish `¬ ThorLink.Linked` for the changed
   bundle and original plan. A parse failure, timeout, changed baseline,
   token-neutral edit or missing edit site fails the run. These tests check
   the model's ability to distinguish the edit. The changed programs are
   never run.

| Area | Examples of what is checked |
| --- | --- |
| Aggregates | Named fields, nested literals, specialized records, immutable bindings and named aggregate returns |
| Collections | Positional inferred lengths, slices, fixed arrays, map key/value order and discarded binders |
| Generics | Distinct identity and multiplication bodies, specialization guards, typed parameters and helper selection |
| Control flow | Counted loops with simple steps, chained and explicitly nested branches, early exits and continuation |
| Cleanup | Mutable and immutable scoped owners, allocator capture, deferred blocks and the slot released at exit |
| Imports | Explicit selection from a local package, multi-file providers, qualified calls and blank qualifiers |
| Interfaces | Qualified SDK operations, opaque time and duration types, calls in source order and library contracts |

The `combined` case uses all seven areas in one program. A pair counts
only when one verified fixture exercises both labels. The panel currently
exercises 17 of the 94 [rule IDs](../../docs/semantics.json), 40 distinct
rule pairs and all 21 area pairs in 129 positive fixtures. These figures
describe the reviewed examples. They do not establish arbitrary composition
or full coverage of any rule. The report lists every rule, including those
with no fixture. Projects are counted separately.

## Indexed guards and symbolic lengths

The [priority 4.1 audit](indexing-audit.md) records the baseline by expression
and context, including differences between local and project verification.

Both original boundary fixtures now require successful replay. The loop must
skip `a[i]` once `i` reaches the end. The procedure must infer the same
length for both arguments and preserve it in the result.

```odin
for i := 0; i < len(a) && a[i] > 0; i += 1 { continue }
last :: proc(a: [$N]$T, b: [N]T) -> [N]T { return b }
```

* The reader resolves each indexed receiver, bound and result on both
  sides. It distinguishes captures of mutable storage from values. Each
  executed step checks its signed index before continuing to the next
  field or dimension. The target reader follows the actual saved indices.
  Type queries contribute no runtime reads. Lean checks helper bodies,
  captures, locations, normalization and placement in the guard or loop.
* A fixed-length argument binds `$N` to a natural number and `$T` to an
  element type. All uses of the same binder in that call must agree. A
  new call can infer different values. An unresolved extent has no fixed
  layout. A caller can index a specialized array result in a guard.
  [Scalar reads in a generic body](#symbolic-lengths-in-generic-reads)
  also check the helper and the selected instance for every call.
  The [Lean examples](../../tests/translation_read_paths.lean)
  check these boundaries and reduction of skipped and trapping reads.
* Controls include swapping nested indices, repeating an index call,
  changing a short-circuit operator, disabling normalization checks and
  replacing a symbolic length with a constant that fits one call.

One valid fixture still requires `unsupported` on both paths.
`symbol-record` instantiates the read with an array of records. Its result
needs a compound value model. A different stop or a new success requires
review. The earlier `generic-body-read` now requires verification.

## Computed scalar reads

Priority 4.2 covers signed 64-bit native `int` subscripts on the reviewed
read paths. The [source reader](../../tools/translation_flow.py) follows
resolved operands and checks precedence, grouping and left associativity.
The [Odin reader](../../tools/translation_pair.py) follows actual arguments
back from helper slots, checks value versus address captures and reconstructs
the stored expression. The two trees must agree, including operand order and
every use of repeated operands. Examples include `a[i+j]`, `a[i*2-1]`,
`a[-(i+i)]`, `a[p.n+j]` and `a[i+pick(j)]`. The grammar admits decimal
integers, resolved names, captured fields, direct calls with zero or one
integer argument, parentheses, unary signs and binary `+`, `-`, `*`.

The [Lean model](../../proofs/ThorFlow.lean) proves that lowering preserves
the subscript action for any capture table containing its references.
Two uses can share a capture slot and still require two reads. Runtime
arithmetic wraps at native width. Closed arithmetic uses mathematical
integers. A direct `a[K]` retains its name for `K :: 1`. For a negative
constant on a fixed array, the reader checks the replacement position and
resolves each removed reference again in the target scope. On an array of
length three, `a[K-2]` must become `(a)[2]`. The folding lemma requires the
original position to be in range. A runtime binding, including `:>`, cannot
be folded just because its initializer is a literal.

At the end of 4.2, the [64 original inputs](indexing-audit.jsonl) went from
21 to 46 verified. All previous successes held. The 25 additions include
24 earlier unsupported cases and the named-constant mismatch. There were
17 unsupported cases and one mismatch at `a[i] += 1`. The separate release
panel then had 37 inputs and rejected all 46 edits. Native regressions
check 16 expressions over 25 input pairs plus one signed wraparound result
in each of the checked, assertion-disabled and optimized unchecked profiles.

The model takes the meanings of scalar loads and calls from its execution
context. These checks do not establish arbitrary call behavior, expression
order across statements, or support for all Odin integer operators.

## Computed array lengths

Priority 4.3 follows an array length from its declaration through each
call. In this example, the first input binds `N` and `T`, the second binds
`M` and reuses `T`, and the local and result use the same expression.

```odin
join :: proc(x: [$N]$T, y: [$M]T) -> [M+2*N]T {
    b: [M+2*N]T
    return b
}
```

Lengths 2 and 3 give a result of length 7. Reversing the arguments gives
8. Both calls must supply their own bindings. A parameter of type `[N]T`
must agree with the length already supplied by `[$N]$T`, even when named
arguments appear in a different order. A reference cannot supply a missing
binding. An arithmetic expression such as `[N+1]T` works in a local or
result type. Thor and Odin reject the tested second input parameter of
that form.

The [type reader](../../tools/translation_identity.py) resolves decimal
literals, simple integer constants, length references, grouping, unary
signs and binary `+`, `-`, `*`. [Lean](../../proofs/ThorIdentity.lean)
uses exact integer arithmetic for lengths. Each bound length, final count
and array byte size must fit a nonnegative signed 64-bit native integer
on the reviewed targets. Zero is allowed. Unknown operands stay unknown
even in `0*N`. An open or invalid array has no inferred layout.

The [paired reader](../../tools/translation_pair.py) compares type sites,
including local declarations, in source and emitted Odin. It checks
lengths and layouts with the selected [call environment](../../proofs/ThorDispatch.lean).
Replacing `[N+1]T` with `[3]T` fails even when the sample input has length 2.
These checks apply to the supported syntax and dispatch paths. They do
not infer arbitrary constant expressions or evaluate arbitrary generic bodies.

At the end of 4.3, both paths verified 53 of the same 64 inputs, including all 46 earlier
successes. The seven gains were three local array types and four
computed results. Ten inputs remained unsupported and the earlier
compound-store mismatch was assigned to 4.5. The separate 44-program
panel verified 43 and checked the expected stop above. Native regressions
check 12 lengths or sizes and five diagnostic locations in each of the
checked, assertion-disabled and optimized unchecked builds.

The check assumes the parser and reader boundary, the pinned helper and
library implementations, and the existing Lean model. It does not prove
the implementation of SDK functions, sample a real clock, or establish a
theorem for all source programs. [Execution comparisons](execution.md)
exercise observable behavior separately.

## Evaluation order and exactly-once execution

For `a[first()][last()]`, evaluate `first()` once and check the row
before invoking `last()`. A failed row lookup leaves the effects of
`first()` visible and skips `last()`. For `a[pick(first())+last()]`,
the first call finishes before `pick` and both finish before `last`.
For `a[last()+last()]`, both written calls must run on success.

* [ThorFlow](../../proofs/ThorFlow.lean) derives an event list from the
  index expression tree. Under `IndexTerm.Monitor`, primitive reads and
  calls report their labels. Both evaluations append the full list on
  success and a prefix on a stop. The fixed-array step and short-circuit
  laws separately specify exactly when evaluation can continue. The
  [Lean examples](../../tests/translation_read_paths.lean) check the
  retained effects at specific failure points.
* Twelve fixtures specify their own expected order of calls and reads,
  including the conditions controlling the right side of `&&` and `||`.
  Both readers must match that list. It describes potential work. Actual
  execution depends on the branch, loop and bounds checks. Type witnesses
  contribute no events. A nested lookup takes an address for mutable
  storage and saves a row by value for a fixed array parameter. Each
  forwarded capture retains its own mode.
* For an explicit indexed return, the [saved reader](../../tools/translation_certificate.py)
  checks the complete return span on each side. The certificate identifies
  the control transfer. The linked plan checks every operand and helper
  token against the same source operation. Assignments and discarded
  values with the same read produce no return event.
* [Native comparisons](../../tests/test_index_order.py) independently
  predict 478 output lines for 15 expressions over nine input pairs,
  discarded reads and unevaluated arguments. They also check mutation of
  earlier operands, slice header capture, loop termination and early
  returns in checked, assertion-disabled and optimized unchecked builds.
  Eight first-stop cases and one successful skip check output prefixes,
  exit status and diagnostics with bounds checking enabled, including an
  optimized build. No invalid access runs with bounds checking disabled.

These checks establish properties of the modeled operations and test
actual compiler output on the reviewed inputs. Arbitrary procedure
effects and the correspondence of the entire compiler remain open.

## Combined indexing operations

For a sequence of length `n`, a negative index means an offset from
the end. After normalization a slice requires `0 ≤ low ≤ high ≤ n`.
An element requires `0 ≤ index < n`. Omitted bounds default to zero and
`n`. An explicit zero upper bound makes an empty prefix.

```odin
a := [11,13,17]
keys := [1,0]
i,j := 0,1
a[i+j], a[j] = 7,8           // Both select slot 1. The last store wins.
a[keys[-1]+i] += a[j]         // The inner fold uses len(keys).
last := a[i:j+1][-1]          // The final -1 uses the slice length.
fmt.println(a,last)           // [19, 8, 17] 8
```

* [The flow model](../../proofs/ThorFlow.lean) captures fixed integer
  destinations left to right, evaluates the right-hand side values in
  order, then writes the saved places in order. A failing operand stops
  later work. Earlier operand effects remain. A compound store reads the
  saved place after the right-hand expression, even when that expression
  changes the cell. A range binder can retain an ordinary native store.
* The slice model saves the receiver before evaluating bounds and checks
  the interval before evaluating an immediate element index. The
  [paired reader](../../tools/translation_pair.py) compares missing and
  explicit endpoints separately. It follows address, value and query
  helpers, including captures forwarded into a nested lookup. A folded
  inner bound must match its own array length. The surrounding operation,
  operand positions and grouping must agree as well.
* The extension covers modeled fixed-array places, signed integer
  subscripts, and simple sequence slices with an optional trailing read.
  The context supplies slot identities, views and ordinary expression
  effects. The model does not establish a general relationship between
  fixed slots and arbitrary aliased views. Tests exercise writes through
  slices and aliases against the actual compiler.
* [Native regressions](../../tests/test_index_combinations.py) compare
  448 trace lines for 16 input pairs and 24 more for overlapping writes,
  mutation, nested arrays and shared views. Eight additional lines cover
  both switch forms, unsigned indices and generic reads. The profiles are checked,
  assertion-disabled and optimized unchecked. Nine failing paths check the
  exact output prefix and diagnostic category with bounds checks enabled.
  These paths also run with assertions disabled and with optimization.

The 4.5 replay of the [original audit](indexing-audit.md) verified 59 of
64 inputs on both paths. All 53 earlier successes remained. The six gains
were a nested read in a guard, a computed store, two compound stores and
two slices. The old compound-store discrepancy came from the independent
reader. The five remaining stops are two ordinary switch patterns, an
unsigned subscript and two reads in generic bodies. The audit records
what was observed at 4.1 and stays unchanged.

## Symbolic lengths in generic reads

Priority 4.6 checks a direct return from a fixed array parameter.

```thor
item :: proc(a: [$N]$T, i: int) -> T { return a[i] }
tail :: proc(a: [$N]$T) -> T { return a[N-1] }
```

* The [source reader](../../tools/translation_flow.py) ties the length to
  the array parameter's declaration. In an expression `N` is a value.
  Substitution still uses distinct identities for `$N` and `$T`. The
  [type reader](../../tools/translation_identity.py) evaluates closed
  integer constants in their declaration scope, including aliases and
  arithmetic. A cycle, runtime dependency or invalid extent cannot
  supply a layout.
* The [paired reader](../../tools/translation_pair.py) recovers the
  actual index store and captures. For `N-i` both subtraction arms must
  agree. The same selected call supplies all body and signature types.
  Each `read_instances` entry records the concrete length and element
  type for every generic read at that call. One verified call cannot
  supply the types for another. A body with no selected instance stays
  unsupported.
* [Lean](../../proofs/ThorFlow.lean) proves equality of the modeled
  operand evaluation, returned scalar and bounds failure for any supplied
  length. An empty array has no valid index. The [file ledger](../../proofs/ThorLink.lean)
  checks the guard, normalization, returned slot and type query. The
  probe-free subtraction helper is checked token by token. The larger
  core helper uses an exact [library fingerprint](../../tools/program_accounting.py)
  after private namespace normalization. Its record branch is inactive
  for integer extents.
* When `#run` supplies a length, the phase proof checks the folded value
  before the paired pass uses it to measure the array. A separately
  forced runtime call must remain a call. Revision tests change the
  constant, alias or index under the same path and cache. The
  [native tests](../../tests/test_symbolic_lengths.py) compare staged
  and runtime results against 50 independently predicted lines per
  profile, plus a separate scope and evaluation-order trace. Invalid
  bindings and failing `#run` calls check their source diagnostics.
  Runtime trap tests always keep bounds checks enabled.

Both paths verified 61 of the same 64 [audit inputs](indexing-audit.md),
including both generic reads. Two ordinary switch forms and an unsigned
subscript remain unsupported. The positive rule covers signed native
indices with `int` or `bool` results. The formal model assumes the selected
extent and element slots are supplied in its execution context. Binding
and type witnesses check the observed calls. General Rust execution,
arbitrary compound results and unrestricted compile-time interpretation
remain outside this result.

## Diagnostics and command consistency

Stage 4.7 checks which operation failed and where to look in the original
file. [Command tests](../../tests/test_index_diagnostics.py) reuse one
project and cache through changes of the same width. The results below
apply to these indexing and extent cases.

| Observation | Expected result |
| --- | --- |
| Invalid static bound, unresolved operand, wrong destination type or nonconstant extent | `check`, `build`, `run`, `vet` and `vet --apply` exit 1. The range selects the offending expression. Failed fixes leave the files untouched. Native checker errors can follow successful `transpile`. |
| Bounds failure during required `#run` | Emission also fails. The main range selects the staged call and the note selects the full offending bound in its defining file. |
| Runtime subscript outside the array | Compilation succeeds. A checked run terminates with a bounds failure, even with assertions disabled. Only valid programs run with bounds checks disabled. |
| Legal program outside the independent reader | Project verification returns `unsupported` (2) without a theorem. Locations distinguish an unsigned subscript, an ordinary switch value, an unsupported operator, and a compound specialization with its generic read. |
| Changed generated operation | Both comparison paths return `mismatch` (1). The 13 controls cover calculated subscripts, captures, result and local lengths, generic reads, staging and a type alias. |

JSON offsets are UTF-8 bytes. Source columns in the compiler's JSON and
the [editor ranges](../../tests/test_index_diagnostics_tls.py) count UTF-16
units, starting at one and zero respectively. The independent reader
reports one-based Unicode scalar columns. The tests include CRLF, non-BMP
characters, cross-file edits and recovery without saving.

`run` preserves the program's stderr. The normalization helper supplies a
Thor location for checked builds. Odin can omit it with `-disable-assert`.
An index equal to the length is legal as a slice endpoint. If the final
element access or slice traps in native Odin, the test follows its reported
position through the debug map to the original bound or slice.

The [comparison tests](../../tests/test_translation_certificate.py) change
Odin without executing the edited programs. Only after detecting a difference
does the reporter use the expected operation's helper label or a unique
corresponding source group to narrow the range. Ambiguous matches retain
the broader diagnostic. The original [survey](indexing-audit.md) and the
set of accepted translations are unchanged.

## Release audit

Stage 4.8 makes the [original survey](indexing-audit.md#48-comparison)
part of every independent release check. Ten of its 64 programs match
existing fixtures byte for byte. Reusing those results and adding the
other 54 gives **133 distinct programs**, including 129 successes and
four expected stops. All 118 existing edits remain. The new cases add
66 edits. The 87 edits covering survey programs are included in the
combined total of 184.

* The schema 2 report maps each original name to its release fixture,
  original and current status, and number of rejected edits under
  `coverage.survey`. The gate checks source identity, preserves previously
  verified families and requires at least one control per verified survey
  program. A repeated changed output cannot count twice for that program.
* Check subscripts, sections and assignment statements separately. For
  example, `a[i],a[j] = a[j],a[i]` contributes four subscripts and one
  assignment. For calls, check the full evaluation schedule and enough
  call sites to account for it. These are static sites. A conditional
  read can still be skipped at runtime.
* The two equality arms and the unsigned index remain
  [located survey stops](indexing-audit.md#48-comparison). The fourth
  stop, `symbol-record`, is a generic read of a record. It must identify
  the call at `main.thor(6:9)` and the read at `main.thor(3:45)`.
  Each path must report the expected reason without a theorem. The
  separate diagnostic suite also covers a division operator at
  `main.thor(5:22)` in a subscript containing a Unicode comment.
* The report's `local_sites` entries cover 14 expressions with both
  inferred and explicit array lengths. The separate Lean replay checks
  14 array literals, 28 element accesses and two slices. Neither these
  44 pairs nor the three-profile [native comparison](../../tests/test_indexing_audit.py)
  adds to the project count. Inherited Odin and constant folds can keep
  their syntax or use a literal without a runtime helper.

## Running the panel

Use the release toolchain with Rust, Odin and Lean available.

```sh
python3 tools/build_compiler.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/independent.XXXXXXXX")
python3 -m verification.practical.independent run "$D/independent.json"
python3 -m verification.practical.independent check "$D/independent.json"
python3 -m unittest tests.test_independent_translation tests.test_indexing_audit \
    tests.test_index_order tests.test_index_combinations tests.test_symbolic_lengths
python3 -m unittest tests.test_index_diagnostics tests.test_index_diagnostics_tls \
    tests.test_translation_certificate.Certificate.test_index_stops_are_located_and_distinct_from_rejection \
    tests.test_translation_certificate.Certificate.test_wrong_access_points_to_the_subscript_or_extent
```

`run` builds fresh evidence, including the 184 changed bundles. `check`
audits the recorded counts, case identities, compiler and rule fingerprints
without running Lean again. The release tier always runs the full panel and
stores the report under `coverage/independent.json`. On failure, find the
last case in the partial report and inspect its two replay records and the
release log.
