# Typed production replay

[Core 5](translation-core.md) asks whether a particular translation, including
one retrieved from cache, implements the [resolved program](translation-extensions.md).
There are two levels of evidence.

* **Typed instructions.** For any Core 4 unit and proposed target,
  `ThorProduction.agrees_iff` checks the actual instruction tree and ABI.
  A successful comparison implies source acceptance and the
  [Core 1 refinement](translation-boundary.md), including permitted inputs,
  progress, complete paths, visible effects, exits and cleanup. This part
  applies across the typed model, including native regions.
* **Production files.** `ThorProduction.sound` applies that check to all
  the typed regions recovered by one closed grammar. It also establishes
  exact source, generated Odin, native copy, control and expansion identities
  for the submitted files. Only the [listed fragments](translation-extensions.md#typed-production-replay)
  in this grammar have this new connection. A proof about an instruction
  alone never marks a file verified.

## Try it

Use a source checkout with [the tested Lean toolchain](../../.github/workflows/translation.yml),
Python 3 and Odin. In a new directory, save
the following as `main.thor`. The first reader uses this exact spacing,
including the blank line after the package and a final LF.

```odin
package main

negate :: proc(x: int) -> int { return -x }
echo :: proc(x: $T) -> T { return x }
test :: proc() -> int {
    data ~:= make([]int, 2)
    op :> negate
    data[1] = #run echo(8)
    data[0] = op(5)
    return op(data[-1])
}
```

Optionally include this unchanged `driver.odin` to run the example.

```odin
package main
main :: proc() {
    if test() != -8 { panic("bad") }
}
```

Run these commands from the example directory. Use the checkout's absolute
`thor` path if the command on PATH lacks the developer tools.

```sh
out=$(mktemp -d)
thor transpile . --certificate --output-dir "$out" --cache-report
thor verify-translation . --typed --certificate "$out" --json
```

The first call is forced at compile time. Its computed integer is stored in
element 1. The callback writes −5 to element 0 and returns −8 from element
1. The return value is saved before releasing the slice. The native driver
checks that value when run. The verifier runs Lean and Odin's type checker.
It does not run the driver or the original compile-time expressions.
Ordinary builds do no replay and have no Lean dependency.

| Exit | JSON status | Interpretation |
| --- | --- | --- |
| 0 | `verified` | Kernel proof succeeded, the host Odin check succeeded, and reobserved inputs agreed. |
| 1 | `incorrect` | Evidence disagrees with the source, expected translation or delivery envelope. A changed file or a stale certificate can cause this. |
| 2 | `unsupported` | Outside the declared grammar, configuration or reviewed dependency set. |
| 3 | `malformed`, `error` | Invalid evidence format, unavailable tool, failed proof or backend diagnostic. |
| 4 | `exhausted` | The verifier ran out of time or resources. |

Only success publishes a theorem. Other replay modes have their own
contracts. The checker never falls back to a site count or weaker mode.

## Accepted production grammar

* Checked, normal compile-time policy on a 64-bit host. One active ASCII
  Thor file in `package main`, plus zero or one native driver. Use ordinary,
  distinct identifiers starting with a letter and simple printable source
  paths. If a name contains a candidate private prefix, the checker requires
  the first unused prefix. No user imports, selectors, comments,
  attributes, alternate layouts or additional files participating in the package.
* One or more unary procedure definitions in source order as above. The
  signatures use `int` or `$T` with result `T` specialized at `int`. The body
  returns its argument or its negation. Arbitrary names and declaration
  order are supported. Each procedure has its own checked entry region.
* One final zero-argument procedure with an explicit word result. The first
  binding is `name ~:= make([]int, N)`, where 1 ≤ N ≤ 4096. This limit is on
  replay of a concrete zero-filled vector. It changes no language limit.
  An optional immutable binding captures one named monomorphic procedure.
* Zero or more ordered stores to in-range natural literal indices. Each
  calls a named procedure or the callback on a nonnegative decimal word.
  A named call may have `#run`. Repeated calls and overwrites are allowed.
  An explicit return calls a procedure or callback with one in-range
  indexed read, including from the end. The native driver, if supplied,
  compares this entry's result with a signed word in the form shown above.
  Identity of the driver is checked. Its expectation is a test supplied by
  the user, outside the refinement claim.

## How the check works

1. [The adapter](../../tools/translation_production.py) reads the original
   files and uses the existing [control certificate](translation-certificates.md)
   decoder. It requires the host mode, complete file membership, branch of
   the Rust emitter recorded in the manifest, exact collection bindings,
   source snapshots, partitioned byte maps and file hashes. The delivered
   map inventory must match the generated files exactly. A copied native
   driver must preserve every source coordinate, even for repeated text.
   The adapter checks linked or materialized runtime packages and their
   transitive Thor imports against the reviewed implementations.
2. [The grammar](../../proofs/ThorProductionBytes.lean) reprints every byte
   from names, operation choices, values and the supplied path and salt.
   It reconstructs node numbers, both sides of every control interval, child
   ranges, subtree ends, expansion ranges and helper capture regions.
   `firstUnused` checks the private prefix against the entire source, including
   collisions embedded in longer identifiers. Each skipped prefix must
   occur, and the chosen prefix must be absent. The adapter derives the
   initial salt from the absolute path.
   The checker binds the original allocator and slot address, private imports,
   repeated references, type witnesses, return and cleanup. The negative
   subscript body uses the [existing indexing proof](../../proofs/ThorIndexPlan.lean).
   An extra line or a changed operand invalidates the equality even with
   recomputed file digests.
3. [The typed interpretations](../../proofs/ThorProductionReplay.lean)
   use distinct source and target constructors. The source resolves typed
   candidates, specializes parameters, checks the immutable binding, and
   evaluates forced calls from the selected source bodies. The target uses
   the copied declaration order and callback binding, typed captures, stores,
   snapshots and a protected release. The signed literal in a forced result
   is independently reconstructed. The source and target must agree on
   the complete expression and instruction trees, including sites.
4. [The generic checker](../../proofs/ThorProduction.lean) refuses empty or
   unavailable plans. Kernel reduction proves acceptance of the concrete
   data before applying `sound` and `gates`. Evaluation alone cannot certify
   a translation. Odin checks a private copy of the exact accepted text.
   The adapter rechecks the saved sources, outputs, metadata and dependencies.
   The [regressions](../../tests/test_translation_production.py) also change
   the proposed instructions independently of the file bytes.
5. Every delivery must pass the same comparison. For a fixed plan,
   `unique_delivery` proves that any two accepted images are equal. The
   cache key, hit count and previous success grant no credit. This checks
   what came back, without claiming the cache always returns a result.

The grammar and the meaning assigned to its printed forms are reviewed
model definitions. The adapter's observation of paths, salt derivation,
configuration, snapshot stability, SDK, allocator and runtime behavior,
as well as the interpretation by real Odin, remain assumptions. This
checks the observable choice in the delivered program. It does not prove
an internal sequence of Rust branches, general parsing or resolution,
compilation availability, race freedom of the filesystem, or arbitrary
feature combinations. These remain separate [Core 8 obligations](translation-core.md).
