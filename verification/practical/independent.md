# Independent translation checks

[Hardening roadmap](../phase3/hardening-roadmap.md) · [Fixtures](independent_cases.py) · [Replay](independent.py) · [Regressions](../../tests/test_independent_translation.py)

The release check for Stages 4 and 4.5 compares emitted Odin with the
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
exercises 13 of the 94 [rule IDs](../../docs/semantics.json), 29 distinct
rule pairs and all 21 area pairs in 26 positive fixtures. These figures
describe the reviewed examples. They do not establish arbitrary composition
or full coverage of any rule. The report lists every rule, including those
with no fixture. Projects are counted separately.

## Indexed guards and symbolic lengths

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
  A computed read inside a still-polymorphic body can require an additional
  type-dependent dispatch helper and remains outside this check.
  The [Lean examples](../../tests/translation_read_paths.lean)
  check these boundaries and reduction of skipped and trapping reads.
* Controls include swapping nested indices, repeating an index call,
  changing a short-circuit operator, disabling normalization checks and
  replacing a symbolic length with a constant that fits one call.

Two valid fixtures require `unsupported` on both paths. `extent-expression`
uses a computed result length `[N+1]T`. `sum-index` reads `a[i+j]` with two
variable operands. Current read paths include signed literals, a variable
with an optional sign and literal offset, and a direct zero-argument call.
Multiple dimensions such as `a[i][j]` are separate reads. A different stop
or a new success requires review. Promote a newly supported case by
specifying its required evidence and controls.

The check assumes the parser and reader boundary, the pinned helper and
library implementations, and the existing Lean model. It does not prove
the implementation of SDK functions, sample a real clock, or establish a
theorem for all source programs. [Execution comparisons](execution.md)
exercise observable behavior separately.

## Running the panel

Use the release toolchain with Rust, Odin and Lean available.

```sh
python3 tools/build_compiler.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/independent.XXXXXXXX")
python3 -m verification.practical.independent run "$D/independent.json"
python3 -m verification.practical.independent check "$D/independent.json"
python3 -m unittest tests.test_independent_translation
```

`run` builds fresh evidence, including the 30 changed bundles. `check`
audits the recorded counts, case identities, compiler and rule fingerprints
without running Lean again. The release tier always runs the full panel and
stores the report under `coverage/independent.json`. On failure, find the
last case in the partial report and inspect its two replay records and the
release log.
