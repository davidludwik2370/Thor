# What the translation checker reads

This is the input boundary for [stages 1 through 10](translation-completion.md).
Use `--operands` to check the values and locations an assignment names.
Use [`--evaluation`](#check-evaluation-and-stores) for the additional
proofs of evaluation order, stores, [structured control](#check-structured-control),
[scalar calls](#check-scalar-calls), [ownership](#check-storage-across-calls),
[contracts](#check-ownership-contracts), [compile-time results](#check-compile-time-results)
and [generated helpers](#check-generated-helpers).

## Check a whole project

Use a development checkout with Lean 4 and Python 3. In an otherwise
empty folder named `example`, save the following as `main.thor`.
Keep the layout shown here. The combined reader checks a narrow source
form, including the names `x`, `s` and the two literal parts of the string.

```odin
package main
scale :: proc(x: int) -> int { return x*2+1 }
main :: proc() {
    x := #run scale(7)
    s := f"answer {x}!"
    defer delete(s)
}
```

Run from the parent folder. Use the first command for a fresh translation.
The others show how to check a saved one.

```sh
thor verify-translation example --whole --json
thor transpile example --certificate --output-dir out
thor verify-translation example --whole --certificate out
thor verify-translation example --whole --odin out/example
```

Look for `status=verified`, `family=pipeline` and `theorem=ThorWhole.sound`
in the first report. The expected value is 15. The checker derives the
value from the source and connects it to the capture, builder and deferred
cleanup. The procedure can also come from the descendant import chain
described under [compile-time results](#check-compile-time-results).
The check invokes `odin check` without running the application.

| Input | What is checked |
| --- | --- |
| Fresh | Check the Thor source, emit a control certificate and reconstruct the complete application output in Lean. |
| `--certificate out` | Also check the saved directory, schema, configuration and digests. Compare its ordered control records with a fresh emission. Lean checks the saved application bytes even if the producer repeats the same error. |
| `--odin out/example` | Check the supplied application package directly. No saved control record is required. |

The checked host profile uses the selected 64-bit SDK and the default
compile-time mode unless you specify `--comptime`. Use ASCII project paths.
The [model review](translation-model.md#whole-project-acceptance) explains
the eight source families and the assumptions in the JSON report. One
derivation must cover the entire application. A supported function next
to an unrelated unsupported declaration can put the project outside the
reader. There is no fallback to site checking or structural accounting.

| JSON status | Exit | Meaning |
| --- | ---: | --- |
| `verified` | 0 | The kernel accepted the scoped theorem and Odin accepted the same application input. |
| `mismatch` | 1 | The proposed output, recorded occurrences, inventory or observed inputs disagree. |
| `unsupported` | 2 | The current checker has no applicable derivation or does not support the requested configuration. |
| `malformed` | 3 | The saved evidence cannot be decoded under the control schema. |
| `error` | 3 | A source, backend, tool or proof check failed. Inspect the diagnostic. |
| `exhausted` | 4 | A timeout or reported computation limit prevented a decision. |

Only a verified result carries a preservation claim. In particular, an
unsupported result says nothing about whether the compiler made an error.
Regular builds do not invoke Lean.

## Reproduce the first assignment check

Save this as `rebind.thor` and use a development checkout with Lean available.

```odin
package main
rebind :: proc(src: ^[]int, other: []int) -> int {
    src^ = other
    return 0
}
apply :: proc(values: []int, b: []int, i: int) -> int {
    s := values
    other := 0
    s[i], other = rebind(&s,b), s[i]
    return other
}
main :: proc() {}
```

```sh
thor verify-translation rebind.thor --operands --json
thor verify-translation rebind.thor --operands --odin candidate.odin --json
```

The second command expects an existing candidate for that same source path.
The checker reads candidate bytes without running the candidate. It reports
`accounted` for an admitted operand derivation, `unsupported` for a missing
production, and `mismatch` when the candidate fails the expected relation.
A mismatch can also mean the producer chose a different spelling or helper
layout that needs a new proof. A tool error or timeout earns no evidence.
This is an opt-in input check. The program and project commands retain their
own scopes and assumptions.

In `apply` the slots for `values`, `b` and `i` are 0, 1 and 2. Copying the
slice header creates slot 3 and the integer local gets slot 4. The destinations
are an address in slot 3 indexed by slot 2, then slot 4. The right side calls
the earlier writer with the address of slot 3 and the header from slot 1,
then reads slot 3 indexed by slot 2. The two occurrences of `s[i]` have
distinct source sites. The evaluation proof determines when those headers
are read and where the writes land.

## Check evaluation and stores

Use the same inputs as above. On a supported 64-bit host, run any one of
these commands in a development checkout with Lean installed.

```sh
thor verify-translation rebind.thor --evaluation --json
thor verify-translation rebind.thor --evaluation --profile unchecked --json
thor verify-translation . --evaluation --json
thor verify-translation . --evaluation --odin ../out/input --json
```

For the last command, use the [two-file package](#check-a-package) and its
saved output. Choose either a saved candidate or fresh emission. Fresh
emission supports the `checked` (default), `debug`, `no-assert`, `release`
and `unchecked` profiles. An Odin file alone cannot attest which compiler
flags will be used to build it.

For example, let `values` be the last two cells of `[3, 4, 5]`, let `b` be
`[8, 9]`, and set `i = -1`. The earlier `apply` assignment works as follows.

| Step | Effect |
| --- | --- |
| Capture `s[i]` and `other` | Save the original array's cell 2 and the scalar slot. |
| Compute `rebind(&s, b)` | Replace the local header and produce 0. |
| Compute the second `s[i]` | Read 9 from the new header. |
| Commit the two stores | The original array becomes `[3, 4, 0]`, `b` stays `[8, 9]` and `apply` returns 9. |

The [Lean proof](../../proofs/ThorEvaluation.lean) derives the following
results for every admitted expression, list length and call depth.

- Each typed child uses visible declaration slots. Induction supplies the
  `Operands` relation used by `ThorTranslation.validated_sim`. The proof
  allows different private scalar temporaries on the two sides.
- The source collects destinations and then values. The target saves
  operands in continuations. Both run each reached occurrence once in
  order, including repeated calls with the same argument. A subscript
  saves the slice before its bound, then forms an absolute address in
  that allocation. An assignment uses that address even if a later
  operand changes the slot or its length. Stores run left to right, so
  the last store to an overlapping cell wins.
- A slice saves its base and evaluates the supplied bounds in order.
  A missing low bound means zero. A missing high bound uses the saved
  length. Negative indices count from the end. A valid endpoint may
  equal the length, while an element index must be strictly smaller.
  Signed runtime negation uses 64-bit wrapping, including at the minimum.
- An early `if` can combine integer equality tests with `&&` and `||`.
  Unselected tests have no effects. On a return or trap later operations
  do not run. An operand failure preserves effects already performed
  and skips every pending store. The model distinguishes a checked
  bounds trap from an invalid unchecked access. It predicts no machine
  behavior for invalid access. Disabling bounds checks grants no new
  permission to write through read-only storage.
- Calls execute the resolved scalar or header-writer body in a fresh
  frame, including selected package members. The comparison includes the
  call trace, stop reason, stores and header changes. A depth cutoff
  produces `limit`. The theorem holds at each depth and does not promise
  termination.

### Reading the result

For the assignment grammar look for `scope: evaluation`, `status: accounted` and one of
`ThorEvaluation.direct`, `ThorEvaluation.generated` or
`ThorEvaluation.package`. The driver first checks the bytes with
`decide +kernel`, then specializes the corresponding general theorem.
The direct case reads both operation lists independently. For generated
code the checked template supplies the target instructions. The package
case also checks the selected files, binding table and output inventory.
A change to a checked capture, call count, guard, store or source location
can fail replay even if a particular test input gives the same result.

To exercise the proof, the negative translations and the independent
aliasing checks locally, run the following from the checkout.

```sh
python3 -m unittest tests.test_translation_evaluation tests.test_translation_structured
```

The claim is relative to the [reader](#what-the-kernel-checks), the
recognized Odin templates and their specified primitive operations.
It assumes well-typed entry values, live input storage, the stated
normalization contract, and Odin's evaluation rules. It does not prove
the native implementation of the runtime, backend optimizations, general
Odin parsing or program termination. The model observes immutable data by
value within this grammar. It has no operation for comparing the physical
addresses of immutable literals. A broader expression or a new helper
shape needs its own input derivation. Ordinary builds do not run Lean.

### Nested expression helpers

Save this file as `lookup.thor` and run
`thor verify-translation lookup.thor --evaluation --json` on a 64-bit host
with Lean installed.

```odin
package main
lookup :: proc(xs, keys: []int, i: int) -> int {
    return xs[keys[i]]
}
main :: proc() {}
```

With `xs = [21, 42]`, `keys = [0, -1]` and `i = -1`, the inner read returns
`-1`. The outer read then returns `42`. Each read uses its own saved length.
The outer helper receives `xs`, `keys` and `i` in that order. The inner
helper receives just `keys` and `i`, now at relative slots 0 and 1. A
repeated use of one binding gets one capture. Every occurrence of a call
still executes according to the source control flow.

Look for `production` equal to `expressions` and `theorem` equal to
`ThorExprReplay.checked`. This single-file path uses the default checked
profile. It reads names, types, offsets and enclosing blocks from the
source, reconstructs the emitted Odin and compares all bytes, including
the helper definitions, references, source locations and imports. It
handles nested integer keys, negation, unary scalar calls, slice-header
replacement, simultaneous assignment and guarded returns in the supported
grammar. A helper in a return arm belongs inside that arm. Moving it to the
procedure body changes the checked output.

The theorem gives the evaluation and store guarantees above for the
instructions assigned to the matched templates. A separate
[structured expression proof](../../proofs/ThorExprTree.lean) applies to
arithmetic, switches, optional results and propagation in the typed model.
That broader tree result does not extend the file reader to every such
combination. In particular, a computed slice base or an arbitrary binary
key can still be outside this reader. The [roadmap](translation-completion.md#shared-expression-work-after-the-indexing-pilot)
lists the native assumptions.


## Check structured control

Save this example in an otherwise empty directory as `main.thor`.

```odin
package main
classify :: fn(x, y: int) -> int {
    if x < y { return y }
    switch x {
        case < 3: 0
        case >= 7: 1
        case: 2
    }
}
main :: proc() {}
```

Run either command in that directory.

```sh
thor verify-translation main.thor --evaluation --json
thor verify-translation . --evaluation --json
```

Look for `ThorStructured.checked` or `ThorStructured.package_checked`.
The early return wins for `(1, 5)`. Otherwise the final switch supplies
the return, so `(3, 1)` yields 2 and `(7, 1)` yields 1. The proof compares
the two executions for **every** admitted input. It does not infer a
rule from those three answers.

The [structured reader](../../proofs/ThorStructured.lean) recognizes
a small ASCII `package main` file with one two-parameter routine followed
by an empty `main`. Both parameters share one `int` declaration.
The package version checks a single active Thor file, including its
target selection and the corresponding Odin path.

- A `proc` can have one named or unnamed `int` result. The grammar covers
  local integer declarations, stores, `+=`, `-=`, nested `if` and `else`,
  conditional loops, typed `int` ranges with variable bounds, local
  `break` and `continue`, delayed local assignments and early returns.
- A scalar `fn` can use an explicit or implicit final value, including
  a comparison switch. Its checked templates cover the type validator
  and the switch scratch setup and teardown. The current `fn` production
  excludes loops, defers, named results and array expansion.
- Expressions include integer variables and small decimal literals,
  one power per factor, one addition or subtraction per binary expression,
  integer comparisons and nested conditional values with parentheses.
  The reader also handles two-element fixed-array extrema with a typed
  first element. A return switch captures one integer variable and uses
  ordered relational cases with decimal bounds and answers and a default.
  Immutable parameters are captured by value. A mutable local is captured
  by address and read once at helper entry. Generated declarations belong
  to the closest lexical block. Diagnostic marker numbers follow file order.
  Comments, arbitrary operator chains and additional helper shapes
  need separate input productions.

The [control model](translation-model.md#structured-control-and-infinite-execution)
is wider than the file grammar. A model theorem about optional tuples or
labeled exits alone does not authorize a file containing them. The
[rule inventory](../semantics.json) records the difference. An unsupported
input remains outside this check. A changed byte in a recognized template
fails replay. Ordinary builds do not invoke Lean.

## Check scalar calls

Save this example as `main.thor` in a directory of its own.

```odin
package main
identity :: proc(x: $T) -> T where T in [int, i32] { return x }
work :: proc(a: int, b: i32) -> int { return identity(a) + int(identity(b)) }
main :: proc() {}
```

```sh
thor verify-translation main.thor --evaluation --json
thor verify-translation . --evaluation --json
```

Look for model `ThorFrames` with `ThorCallInput.checked` or
`ThorCallInput.package_checked`. The two calls select the same declaration
with different input and return types. The second result must be an `i32`
*before* conversion. Replacing `identity(b)` in the Odin candidate with
`identity(a)` would still type-check but must fail replay. The checker
examines the procedures even though `main` never calls them.

The [reader](../../proofs/ThorCallParse.lean) accepts a closed grammar.
Use a single ASCII file in package `main` with an empty `main` last.
The larger program and site checkers have different boundaries.

| Form | Checked here |
| --- | --- |
| Inputs | One `int`, `i32` or `$T`, optionally a second concrete scalar or one callback. Give each formal its own type. Names cannot shadow package declarations. |
| Results | A single result or two results in order, both named or both unnamed. Use explicit returns, or a scalar tail for a checked `fn`. |
| Selection | Exact scalar matches, two-member procedure groups, `where T in [...]` on one or two types, generic substitution, ambiguity rejection. |
| Bodies | Local parameters, one-digit constants, conversion, grouped addition or subtraction, nested calls and a leading zero test with an early return. Recursive calls may be mutual. Generic arithmetic needing a separate record helper is outside. |
| Callbacks | Unary `int` to `int` procedures or checked functions, forwarding, named or positional overrides and a generic inline identity default. The byte check includes lifting, inserted arguments and the checked callback guard. |
| Metadata | Automatic expression, whole-call and location arguments. Expression text uses the original syntax with Odin spacing. This production checks delivery to the parameter. |
| Type queries | In single-file mode, `import ti "thor:intrinsics"` permits a static single or paired result query on a unary scalar procedure. A dependent `$R` may query the preceding callback on the first input. Return the call directly with a local argument and a named target. |

Try the [regressions](../../tests/test_translation_calls.py) for examples,
including deliberately changed Odin and replayed evidence. The
[model boundary](translation-model.md#specialized-calls-and-recursion)
describes the assumptions behind each result. No Windows host is needed.

## Check storage across calls

Save this as `main.thor` and run `thor verify-translation main.thor --evaluation --json`.

```odin
package main
import "thor:pure"

duplicate :: fn(values: []int) -> []int { return pure.clone(values) }

main :: proc() {
    a ~:= make([]int, 5)
    a[2] = 6
    b := a[1:4]
    c := b[1:2]
    copied ~:= duplicate(c)
    c[0] = 7
    value := copied[0]
    _ = value
}
```

Look for `ThorLifetime` and `ThorOwnerInput.checked`. The two projections
resolve to the same generation as `a`. The caller sees 6 in the copy after
changing the original to 7. On exit it releases the copy first, then `a`.
Replacing `duplicate(c)` with `duplicate(b)` or directing both cleanup calls
to `a` must fail the check, even if the changed output still type-checks.

The [source reader](../../proofs/ThorOwnerParse.lean) accepts these forms
in a closed ASCII file in package `main`.

- Use a straight-line `main :: proc()`. Start with `make([]int, n)`
  for a positive decimal literal up to 256. Use `~:=` or `~:>` for a
  scoped owner. The adjacent `a~ :=` spelling also works. An ordinary
  owner can use `delete` or `defer delete`. Include a scoped owner or a
  supported pure function to select this reader.
- Create views with constant slice bounds, including omitted endpoints.
  Read an element into a fresh local or `_`. Write a nonnegative decimal
  integer to a writable element. Use at most nine digits for literals.
  Give locals distinct names. Keep all accesses in bounds.
- With `import "thor:pure"`, define each helper before use. Give it one
  `[]int` argument and one `[]int` result. Return a `pure.clone` of the
  argument or an earlier helper's owned result, directly or through
  one named local. Use an explicit `return`. This reader checks the
  allocator, scratch scope, promotion, caller result slot and cleanups.
- A separate form uses only `import "core:fmt"`, `main`, one declaration
  such as `n := 29` and `fmt.println(f"{n}")`. It checks the expression
  scope, buffer, capture and deferred temporary destruction.
- Use `thor verify-translation . --evaluation --json` for an import-free
  single-file package or the pure clone form. Expect `ThorOwnerInput.package_checked`.
  Check the formatting example as a single file. Library contracts
  are assumptions of this check.

The [storage model](translation-model.md#storage-across-calls) also covers
nested results, moves, relocation and partial allocation. These have a
wider model than the emitted forms above. A source outside the grammar
or without a complete normal cleanup trace is unsupported by this reader.
This result alone makes no safety judgment about the program.

## Check ownership contracts

Save this as `main.thor` in its own directory.

```odin
package main

@(contract={.take(data) if ok, .owns(dst, data) if ok})
put :: proc(dst: ^[]int, data: []int, accept: bool) -> (ok: bool) {
    if !accept { return false }
    dst^ = data
    return true
}

main :: proc() {
    saved: []int
    original := make([]int, 3)
    ok := put(&saved, original, true)
    if ok { delete(saved) } else { delete(original) }
}
```

```sh
thor verify-translation main.thor --evaluation --json
thor verify-translation . --evaluation --profile unchecked --json
```

Look for `ThorStaticInput.checked` or `ThorStaticInput.package_checked`.
The reader checks both possible exits from `put` even though this call
uses `true`. Change the argument to `false` to exercise the other caller
path. Changing the first `return false` to `return true` breaks the promise
on the unused path. Changing the successful cleanup to `delete(original)`
violates the transfer at the call site. Both should fail a regular build.

The [reader](../../proofs/ThorStaticParse.lean) covers one package-level
procedure with an explicit contract and at most one direct call from
`main`. Write ordinary integer slice allocations with literal positive
lengths up to 256, decimal element accesses, assignments, views and
`delete` or `defer delete`. Use distinct names. The supported forms include

- A read, write or exclusive borrow, optionally returning a header or
  suffix view. Finish using an exclusive result before using the owner.
- A final release, an unchanged taken result, an independent allocation,
  a move into an empty slice slot or a full table drain. Use the same
  input and output order as the example for conditional slot transfers.
- Attributes `private`, `no_alloc` and `unused` before the contract in the
  same attribute list. Only `private` remains in the output.
- Separate `thor:workers` examples with a split write, wait and release,
  or one guarded cell. See the [tested forms](../../tests/test_translation_static.py).

The [proof boundaries](translation-model.md#mandatory-checks-and-erasure)
matter here. A failed build gives compiler diagnostics. An unsupported
verification result can also mean a missing replay form or a caller whose
cleanup is incomplete. A changed saved Odin body, status or cleanup for a
supported input gives a mismatch.

## Check compile-time results

Save this as `main.thor` in an empty project. The default comes first on
purpose. Thor selects it only when no other case matches.

```odin
package main
scale :: proc(x: int) -> int { return x*2+1 }
main :: proc() {
    result := #switch 1 {case: #run scale(2); case 1: #run scale(7)}
    _ = result
}
```

```sh
thor verify-translation . --evaluation --comptime=required --json
```

Look for `"status": "accounted"` and `"model": "ThorFresh"`. The selected
call must yield 15. Changing the folded result to 5 in a saved Odin file
gives a mismatch, even though 5 is a valid result of the other call.
To check an existing candidate, run
`thor verify-translation main.thor --evaluation --comptime=required --odin path/to/main.odin --json`.

The [file reader](../../proofs/ThorRunParse.lean) covers these forms.

- One integer parameter and a decimal literal argument. Return the
  parameter, its square or its product with a literal, optionally plus
  a literal. The portable range is 0 through 2³¹ − 1, including intermediate
  values. Write literals with up to nine digits. An explicit scalar
  procedure can reject zero with a leading `if x == 0 { panic("zero") }`.
- One local binding in `main`, followed by a discard or, for a flat slice,
  `delete(result)`. Try `#run`, a plain call, `#runtime` or a local constant.
  A pure `fn` must return an integer here. Compare the four
  [compile-time modes](../../README.md#compile-time-execution) with `--comptime`. Use
  `--profile debug` on fresh emission to test debug selection.
- Nested scalar `#switch` expressions with one tested arm and a default
  in either order. Match a decimal selector against distinct decimal
  alternatives such as `case 1, 4, 6:`, or match `ODIN_DEBUG` against
  one boolean. Each leaf must be an explicit `#run` call.
- For a single explicit call, integer arrays, allocated slices, or
  allocated slices of singleton rows. Use 1–256 elements, initialized
  in order. See the [exact spellings and mutations](../../tests/test_translation_phase.py).

The [package reader](../../proofs/ThorRunPackage.lean) also accepts one
active Thor file per directory along a chain of explicitly aliased local
imports. Each wrapper passes the argument through and can add a literal
to the returned value. The leaf can instead add `len(K)` for
`K :: #load("data")` or `int(K)` for `K :: #exists("data")`. The root
uses an explicit request. Run this check on the host target.

A successful check compares the complete Odin output with an independent
derivation. It does not certify the compiler's on-disk cache or guarantee
cleanup after the example discards a result. See the
[proof and its assumptions](translation-model.md#compile-time-evaluation-and-reuse).

## What the kernel checks

[ThorInput.lean](../../proofs/ThorInput.lean) takes the original bytes.
The [driver](../../tools/translation_input.py) encodes them as lists of
natural numbers. It supplies the actual file path and proposes a fresh name
suffix extracted from the candidate. The driver uses evaluation to choose
a proof, then checks the positive result again using `decide +kernel`.
A producer cannot pass by supplying a different AST or changing a reported
hash. No types, binding choices, site numbers or helper bodies are accepted
as input to the proof.

1. Scan the ASCII bytes, track positions and statement boundaries and match
   contiguous multi-character operators. Consume all tokens. Reject dangling
   names, extra declarations, duplicate parameters and incomplete statements.
2. Give each procedure its own slots. A block restores the outer lookup
   environment while retaining the next free slot. An initializer sees the
   environment before its declaration. Calls can use only a compatible,
   previously parsed procedure that a local binding does not hide.
3. Read ordered destination and value lists separately. Check every event
   against the visible declarations. `operands_typed` and `integer_sound`
   connect that executable check to the inductive integer judgment.
   `destinations` and `write_slot` require a nonempty list, equal arity
   and a writable scalar or slice element. A copied read-only header
   cannot authorize an element write. An address passed to a header writer
   must refer to a writable local slice header.
4. For **direct output**, parse the Odin bytes separately. Compare procedure
   identities, parameter names and types, declarations, block boundaries,
   references, header stores, calls and return operands in order. Accept
   direct subscripts only for nonnegative literal indices. The source checks
   permissions before Thor-only markers disappear. `paired` and `determined`
   establish equality of the two normalized streams.
5. For **generated output**, reconstruct the entire allowed Odin image from
   the parsed source. Check captures by value or by address, the address
   versus read helper, the signed index expression, type witness, normalization
   call, bounds policy, source path, line, column, procedure and imports.
   Require disjoint edits and equality of the final bytes. `reconstructed`
   establishes a source derivation and exact image for the proposed suffix.
   A direct Odin subscript cannot substitute for a computed access. The
   evaluation check adds the semantics of that recognized template.

The single-file mode takes a checked `package main` file with the
assignment and nested-block grammar in the reader. It supports
`int`, `[]int`, a pointer to a slice for header replacement, scalar
initializers, local header copies, `:=`, `:>`, individual `#ro` and `#mut`
slice parameters, grouped ordinary parameters, integer returns, one-input
integer calls and two-input header writers. Decimal literals have at most
nine digits. The generated production covers simple variable bounds,
negated bounds, negative literals and unary integer calls on a variable.
Local slice declarations may project a half-open range with omitted,
literal or supported computed endpoints. An early `if` must have a single
integer return in its body. Its equality tests may use short-circuit
chains. A procedure returning an integer still needs a final return.
Helper reconstruction requires the host layout and a printable path without quotes
or backslashes. Whitespace, line comments and nested block comments
are recognized. A nonempty `:> []int{…}` local with ordinary decimal
elements has a separate static-data production. A mutable copy of a
read-only view fails even if it is never written.

## Check a package

Create two files under a directory named `input`. A direct call and a call
inside a generated bounds helper must both resolve to the selected procedure.

`input/mathops/ops.thor`

```odin
package mathops
pick :: proc(i: int) -> int { return i }
other :: proc(i: int) -> int { return 0 }
```

`input/main.thor`

```odin
package main
import "mathops" / pick, other
get :: proc(xs: []int, i: int) -> int {
    j := other(i)
    return xs[pick(j)]
}
main :: proc() {}
```

From `input`, run the first command for a fresh translation. The other
commands save Odin under a separate output directory and check that copy.

```sh
thor verify-translation . --operands --json
thor transpile . --output-dir ../out
thor verify-translation . --operands --odin ../out/input --json
```

Try changing the call from `.pick(` to `.other(` inside the generated
helper. Both procedures have the same signature. The saved candidate
should now report `mismatch` and exit 1. An unsupported source or helper
shape exits 2. Failure to run the tools exits 3. A successful derivation
exits 0 and reports `accounted`. Running this command never executes the
supplied Odin candidate.

### What the kernel establishes

1. The [package driver](../../tools/translation_package.py) supplies the
   host OS and architecture, directory listings, paths, actual file bytes,
   proposed activity flags and resource observations. The host checks
   the output listing, including unexpected files. It records and rechecks
   the observed sources, output, resources and direct support packages.
2. [ThorPackage.read](../../proofs/ThorPackage.lean) checks selection
   against filename suffixes and supported leading tags. It reads every
   active header and procedure signature before checking bodies. This
   permits a reference to a later declaration or a different file. Native
   members of this grammar must be reproduced byte for byte. Excluded
   members supply no bindings.
3. Each procedure binding includes the declaring file and byte offset.
   `resolved` and `origin` link the visible name to one declaration of the
   required type. `typed` checks event operands, `destinations` checks
   assignment arity and write access, and `protected_slot` excludes even
   indirect grants of write permission to a read-only slot in that frame.
   Every event has a source position. Each recorded position is a token
   start in that file.
4. The reader computes the Odin image from the source plan, including
   paths, generated names, selective import checks, captures, access
   helpers and static data. A proposed fresh suffix may change spelling
   only. The kernel checks the complete ordered image against the files.
   `active_image` links each active output to that source plan.
   `determines` fixes the same plan and ordered resource paths for all
   accepted candidates of one input. A compiler-provided AST or source map
   cannot supply an alternative meaning in this mode.

### Scope for the first assignment proof

Use a checked, ASCII `package main` directory with simple lowercase file
stems and descendant imports. The supported headers cover OS and architecture
suffixes, leading `#+build` alternatives and exclusions, `#+ignore` and
`#+test` in ordinary builds. Imports may be qualified, selective, blank
with a selection, wildcard or opened with a file-level `using`. The reader
admits direct literal `#load`, `#load_hash`, `#load_directory` and `#exists`
declarations before the procedures. A literal view can use package-level
`@(rodata)` or local `@(static, rodata)` storage in Odin. Aliasing a view
does not create new constant data.

The expression grammar is the one above. The package mode checks exact
generated spelling, so a semantically equivalent reformat of the candidate
can also fail. General SDK bodies, arbitrary collections, symlinks, arbitrary
type or expression syntax, generics, general branches and other helper templates
remain outside this byte derivation. Their existing checks have separate
assumptions. Each extension needs its own input derivation before its
behavioral proof can rely on this boundary.

## Check generated helpers

Save this complete file as `main.thor` in an otherwise empty directory.
Keep the spaces, line breaks and final newline as shown. This reader checks
canonical source and exact emitted bytes.

```odin
package main
main :: proc() {
    ns := []int{3,5,9}
    ys := [x*2 for x in ns]
    defer delete(ys)
}
```

```sh
thor verify-translation . --evaluation --json
```

Look for `ThorServiceInput.package_checked` and `ThorServices`. The derived
slice is `[6,10,18]`. The checker verifies the loop source and capture,
the multiplication on every visit, type-only expressions, source locations,
final slice transfer and cleanup. To check a saved file, use
`thor verify-translation main.thor --evaluation --odin <file.odin> --json`.
The source path is part of the location records. Changing the multiplier
in the generated loop while retaining the type witness must fail.

Two other complete inputs use the same command. Each belongs in its own
directory.

```odin
package main
main :: proc() {
    x := 7
    s := f"value {x}!"
    defer delete(s)
}
```

```odin
package main
import "thor:big"
main :: proc() {
    x := Integer(123456789012345678901234567890)
    delete(x)
}
```

These are three families of inputs. In the comprehension, use a nonempty
comma-separated list of decimal literals without spaces. The elements,
factor and formatted integer may each have up to nine digits. In the
format string, put a nonempty printable ASCII literal on either side of
`{x}`, without quotes, escapes or additional braces. The big integer accepts
a nonnegative decimal magnitude without the nine-digit bound. Use canonical
integers without leading zeros except for zero itself.

The [reader](../../proofs/ThorServiceInput.lean) verifies private imports
and generated declarations. Only the twelve hexadecimal characters in the
reserved namespace come from a checked naming hint. The JSON
`interfaces.runtime_contracts` lists the native preconditions and permitted
outcomes. Status `accounted` is conditional on these assumptions. Other
spellings and combinations may be outside this reader even when they are
valid Thor. See [runtime boundaries](translation-model.md#generated-services-and-native-context).

## Broader inputs and assumptions

The [inventory](translation-review.md) requires a specification, rejection
condition, stage and named obligations for each rule. Read the
[open obligations](../language-rules.md) before interpreting a result.
A site in the nested decision inventory may belong to several rules.
The table below records where the general checker still depends on a reader
or an external contract.

| Boundary | What is checked now | What would remove the assumption |
| --- | --- | --- |
| Files and configuration | The host independently selects package members, excludes inactive inputs and compares the certificate configuration and output inventory. Project replay rechecks files, package members and saved output after proof checking. | Derive the complete selection and configuration from an immutable filesystem snapshot and prove the selection algorithm. The current host must supply a stable filesystem during reads. |
| Resources | Artifact accounting compares literal Thor `#load`, `#load_hash`, `#load_directory` and `#exists` calls, the exact input and output spans, the resolved paths and before/after observations. Existence queries only observe presence. | Prove path and collection resolution for every supported host, computed paths, symlinks, native resources and compile-time dependencies. The current check is for simple paths below the source directory. |
| Grammar and locations | The broad reader checks the proposed tree against tokens, byte spans, statement order, assignment and call lists, suffixes, declaration modes and implicit returns. Paired resolution runs the token accounting checks on both trees, including projected target views. | Extend the independent byte derivation to the other productions and prove each target projection faithful to the original emitted file. The general frontend and projection logic are still trusted. |
| Bindings, types and permissions | Closed place replay uses the kernel checks above. General resolution links projected references, types, private names and permission checks under the existing project assumptions. | Extend the derivation to all imports, using declarations, aliases, specialization, overloads, dynamic targets, generated bindings and source maps. |
| Libraries, runtime and host | SDK overlays and generated runtime packages have separate file and interface checks. A hash identifies a reviewed input. | Prove the relevant library contracts or explicitly keep them as assumptions. The host supplies file contents and runs Lean. Odin code generation and the operating system are outside translation soundness. |

The [file tests](../../tests/test_translation_input.py) and
[package tests](../../tests/test_translation_package.py)
alter same-type references, declaration order, cleanup of scopes, helper
captures, bounds, source positions, dependency files and resources.
[Tree mutations](../../tests/test_translation_structure.py) also drop, repeat
and reorder statements. The [nested review tests](../../tests/test_translation_scope.py)
check changed predicates, new operators and roadmap drift. These tests
exercise the boundary. They cannot show that the model matches every valid
Thor or Odin program.
