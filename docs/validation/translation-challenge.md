# Core 6 translation challenges

[Core 6](translation-core.md) tests the correspondence between the
[resolved model](translation-extensions.md), emitted files and real execution.
The counts below are exhaustive **only for the listed finite products**.
They do not extend a theorem, change an assumption or close any of the
189 open obligations. A disagreement fails the test even if both Lean
machines agree with each other.

## Reproduce

From a development checkout with Odin and the [CI Lean toolchain](../../.github/workflows/translation.yml),

```sh
python3 tools/build_compiler.py
THOR_TEST_PREBUILT=1 python3 tools/test_compiler.py --match '^tests\.test_translation_challenge\.'
```

The [generator and reference calculation](../../tests/test_translation_challenge.py)
and [Lean experiment](../../tests/translation_challenge.lean) are pinned as
review inputs. The regular translation suite discovers the tests. They use
disposable packages and caches. No generation or replay runs during builds.

## Control, binding and ownership

The deterministic product comprises 2 × 4 × 4 × 2 × 2 × 2 = 256 cases.

| Choice | Values |
| --- | --- |
| Inner spelling | fresh name, shadow the outer name |
| Loop exit | fall through, continue, break, return from inside |
| Call | direct negate, generic identity at int, immutable callback to negate, callback reassigned from negate to identity |
| Backing | full writable view of the outer slice, separately scoped allocation |
| Seed | ordinary procedure call, explicit `#run` |
| Branch | negative seed −7, positive seed 7 |

Each procedure has a zeroed two-word slice. The second word receives the
seed. One loop iteration writes the inner slice's last word using the
selected call on −7 or 13. Its two deferred actions observe the result,
overwrite it with 41 and observe it again. The outer handler records the
loop post marker and the outer word. In particular, an early return must
save the value **before** cleanup. With an alias, a later return should
see 41. With separate storage it should see the original seed.

Three implementations are checked against a Python result computed directly
from the choices, without simulating the loop, stack or heap.

- The native runner compiles eight packages of 32 procedures apiece.
  It records four observations in order, the returned word and outstanding
  bytes under a tracking allocator. Extra or missing observations fail
  even with assertions disabled. All 256 run in checked, assertions-disabled
  and unchecked optimized builds, for 768 native executions.
- Lean constructs resolved source units, checks their interfaces and builds
  typed instructions. The two machines must have equal final states and
  agree with the reference trace on acquisition, selected calls and arguments,
  replies, writes, cleanup, retirement, terminal outcome and live generations.
  The same 256 inputs run under three model policies. No case may remain
  pending after 100 steps. Native code tests actual name resolution and
  callback reassignment. The model starts with resolved identities and targets.
- In the checked model only, refuse the outer allocation in all 256 cases,
  refuse the inner one in the 128 separate-owner cases, and replace the
  four exit choices with a single panic in 64 cases. The trace must stop
  at the expected site and preserve preceding effects. The test does not
  force allocator failure on the host.

The model also checks an invalid immutable write in an inactive static arm
and in a runtime arm, and rejects an out-of-scope result. It challenges each
normal program with a changed operand, return, cleanup order, evaluation
phase, callee and duplicated call. A seventh change binds the inner view to
the outer allocation in the 128 separate-owner programs. All 1,664 changes
must remain admissible, complete with a result, produce different observations
and fail agreement with the original source. Agreement alone would miss
a common mistake in the two semantics.

## Exact production and history

The second product is inside the [Core 5 file grammar](translation-production.md).
It crosses two declaration orders, two callback bindings, runtime or forced
evaluation, overlapping or distinct writes and a positive or from-end final
read. Each of the 32 packages includes a generic call and a native driver
with an independent expected result. Overwriting the selected word invokes
the same sign operation twice, so the answer must be 5. Otherwise it is
−7 or 7 according to the callback.

At a fixed project path, compare the first emission of each revision, an
immediate repeat and a cache bypass. All three must agree on output bytes,
certificate digest and the complete inputs to Lean. Unrelated source edits
may reuse a forced result. The test requires actual hits and misses across
revisions, prepared hits on repeated forced calls and bypasses with caching
off. Run the emitted Odin with the manifest's collection flags. Check the
typed return and retirement, then require kernel acceptance and apply the
Core 5 theorems to the same image.

For each image, separately change the callback binding, argument, deferred
cleanup or final call. Preserve lengths and update digests. Even edits
that leave the answer unchanged must fail exact replay. All 128 incorrect
images are checked by kernel reduction and never executed. A separate
one-word case edits `#run echo(7)` to `#run echo(8)` and back, checking
stale output in both directions, including after recomputing hashes.

## Minimized map regression

A one-element slice, one identity declaration and one read suffice.
No callback, store, forced evaluation or driver is needed. Previously,
a manifest declaring incompatible map versions or extra shared maps could
produce the same replay input. The map reader also treated JSON `true`
and `1.0` as version `1`. The [minimal witness](../../tests/test_translation_challenge.py)
checks an unchanged valid emission, then changes one field at a time.
The verifier requires integer version 1 in each map and both manifest
version fields, and the supported local map inventory.

Two further cases keep every emitted Odin byte unchanged.

- Add an unlisted `*.odin.map.json` at the output root or inside the
  package. Both collection and rechecking a saved snapshot must notice it.
- Split one exact segment in the unchanged native driver at a space. The
  split alone must pass. Point only that space at another space in the
  same source. Byte equality still holds, but the origin is wrong. Every
  native segment must be marked as a source copy with identical coordinates.

These mismatches receive `incorrect` without a theorem. These are delivery
checks in the adapter. They do not prove arbitrary debugger metadata or
the adapter itself.
