# Core 8.12b · Integer functions from file bytes to Odin

[Roadmap](translation-core.md#812--production-correspondence) ·
[Proof](../../proofs/ThorScalarDriver.lean) ·
[Compiler](../../rust/src/scalar.rs) ·
[Native tests](../../tests/test_translation_scalar.py) ·
[Kernel tests](../../tests/translation_scalar.lean)

## Claim

For each admitted build request and valid file, the modeled ordinary driver
delivers a valid Odin file. It preserves the package and procedure
interface, accepts every permitted call, produces a result for each call,
and can produce only the result allowed by Thor, with the same caller state.
This is the [Core 1 contract](../../proofs/ThorBoundary.lean) instantiated
by `ThorScalarDriver.production`. It quantifies over every integer input,
supported spelling, sequence of declarations, initial caller state and
modeled history. Translation success, a parser packet, correctness of
the fallback compiler and a successful certificate check are absent from
the premises.

The production implementation is a small, automatic route in
`thor build file.thor`. No verification flag is needed. For instance, save
the following exact text as `tiny.thor`, including the final newline.

```thor
package main
quad :: fn(x: int) -> int {
    result :> 4 * x
    result
}
main :: proc() {}
```

The complete Odin file for that input is

```odin
package main
quad :: proc(x: int) -> int {
    result := 4 * x
    return result
}
main :: proc() {}
```

The executable's entry does nothing. The proof also covers calls to
`quad`. A second form makes the calculation available to other programs.
Use `thor build math.thor -build-mode:obj -no-entry-point -use-single-module`
with a file such as

```thor
package calc
@(export)
scale :: fn(a: int) -> int {
    inverted :> 9 - a
    scaled :> 12 * inverted
    scaled
}
```

The exported procedure uses Odin's ordinary calling convention. The
integration test also imports the **unchanged emitted package** into a real
Odin caller and compares its results with independently calculated signed
values at the extremes of the host integer range.

## Exact domain

The grammar in [ThorScalar](../../proofs/ThorScalar.lean) defines the domain
before running the translator. These restrictions apply to the proof and
the small implementation only. Other Thor code continues through the
general compiler.

* A saved, self-contained `.thor` file of at most 65,536 bytes. ASCII, LF,
  four-space indentation and the exact punctuation, spaces, newlines and
  order shown above. The application form requires `package main` and the
  empty entry point. The object form requires a named package, `@(export)`
  and no entry point.
* Exactly one pure function with one named `int` parameter and one `int`
  result. One or more immutable inferred bindings, each with a decimal
  literal on the left, `+`, `-` or `*`, and the preceding name on the right.
  The first reads the parameter. The final implicit return reads the last
  local. No leading zeros apart from `0`. One through nine digits.
* Names start with an ASCII letter, then contain ASCII letters, digits
  or underscores. The parameter, function and every local are distinct.
  The checked `reserved` list excludes keywords and special names. Package
  names follow that same list except for the application package.
* One normalized, valid host file build, with ordinary resource and path
  requirements. An explicit `-file` is optional. Accepted backend options
  are `-out:…`, `-o:none`, `-o:size`, `-o:speed`, `-use-single-module`,
  `-disable-assert`, `-no-bounds-check`, and `-no-type-assert`. The pair
  `-build-mode:obj -no-entry-point` selects the library form. Ordered
  options are preserved. Output and cache directories and disabled caching
  are exercised separately. Duplicate, incompatible or malformed options
  and invalid output paths have no successful backend guarantee.
* Everything else is outside this family. Examples include other spelling,
  comments, extra declarations, imports, alternate literals, other types,
  explicit returns, mutable storage, branches, calls, compile-time execution,
  directory and multi-file projects, installation runtime sources, generated
  input, overlays, editor information, maps, active memory tracking, policy
  checks, target overrides, cache reports and clearing, other build modes
  and other commands including `run`, `check`, `vet` and `transpile`.
  A refusal of the scalar route is never itself a language error.

## How the result is obtained

| Boundary | Argument |
| --- | --- |
| Source and target | `exact_read` and `unique` recover the unique valid file in either grammar. The final comparison covers every byte, including the operand and tail names skipped by the cursor. |
| Native operations | [ThorScalarNative](../../proofs/ThorScalarNative.lean) proves word splitting, cursor progress, name validation after scanning and recognition in both directions. The native loop advances even on malformed input. The proof's recursion bound follows from input length. |
| Serialization | [ThorScalarRust](../../proofs/ThorScalarRust.lean) interprets the same instructions as byte appends and as Rust source. `installed` checks the whole Rust module, including reserved names, against the rendered text and fixed operations. `compiled` connects the program to the independently specified grammar. |
| Execution | [ThorScalarExecution](../../proofs/ThorScalarExecution.lean) compares mathematical residues to fixed-width operations for widths of at least 32 bits. Each literal fits signed 32-bit `int`. The target interpreter performs lexical lookup. `chain` produces the exact ordered trace of local initializations. `fresh` proves they occur once and cannot rebind the parameter. The result is interpreted as signed. |
| Publication | [ThorScalarDelivery](../../proofs/ThorScalarDelivery.lean) replaces the selected file and retires stale outputs by physical identity. Earlier files, parser caches, repeated retirements and alternate spellings of the live file cannot change the delivered bytes. The model consumes one `-file` target with the ordered options and backend additions. |
| Driver | [ThorScalarDriver](../../proofs/ThorScalarDriver.lean) derives selection from option spellings and composes the path with the Core 1 theorem. The proof audit reads five delimited sections of the real CLI and project driver and submits their text to Lean. The accepted flag alternatives are generated from the modeled list. The inventory also pins the surrounding files. |

The distinction between checking Rust text and proving its execution matters.
Lean checks the restricted programs and equality of the reviewed Rust text.
Their interpretation still relies on the fixed Rust idioms doing what the
model says, including slice and collection operations, short-circuiting,
loop execution and primitive I/O. The excerpt loader supplies literal inputs
to the kernel. Review covers the extraction boundaries. A formal semantics
of arbitrary Rust and a proof about compiled machine code remain outside
the theorem. CLI normalization and host services are explicit boundaries.
Publication assumes a stable input, distinct source and output, a writable
managed directory, correct file identities, successful atomic operations
and no interfering writers. The SDK, ordinary backend options, available
resources and Odin integer and ABI behavior must meet their contracts.
The theorem ends at the bytes consumed by Odin. Native compilations and
executions independently test that boundary.

## Architecture decision

Keep the scalar route small. Generate the regular parts of lowering and
printing from typed instructions that also have a Lean interpreter. Use
direct proofs for reusable algorithms such as cursor progress, binding,
arithmetic and publication. Extending a parallel grammar one spelling at
a time would duplicate the production frontend and leave interactions
unchecked. In 8.12c take the byte recovery and uniqueness obligations to the
shared scanner and parser. In 8.12d–f replace the closed binder, dispatcher
and printer with the shared implementations as their proofs become
available. Reuse the same file, history and observation tests in 8.12g–h,
including paths which bypass this route. Retire the special route when the
general compiler discharges the same obligations. No whole-language
obligation is closed merely by matching this family.

## Recheck

Use the repository Lean toolchain and a local Odin installation.

```sh
python3 tools/build_compiler.py
THOR_TEST_PREBUILT=1 python3 -m unittest tests.test_translation_scalar
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 tools/translation_gate.py check
```

The regression suite mutates translations, the Rust source and driver
sections. It also checks stale contents, equal timestamps, case-only renames,
truly obsolete files, unsafe output destinations, fallback diagnostics,
and the actual bytes at invocation on POSIX hosts. Checked, assertion-disabled
and optimized unchecked builds use observable results for their verdicts.
