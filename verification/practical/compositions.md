# Generated programs across ownership and evaluation boundaries

[Hardening roadmap](../phase3/hardening-roadmap.md) · [Generator and model](compositions.py) · [Runner](composition_run.py) · [Tests](../../tests/test_compositional_generation.py)

Each seed connects a runtime callback, an ownership decision and a compile-time
evaluation in the same program. The checker must accept both possible returned
owners. The caller must use the right owner after a conditional transfer. The
compiled program must print the values and evaluation order predicted by the
model and leave its tracking allocator balanced.

See [Stage 3](execution.md) for independent Odin, source rewrites, cache histories and live editor comparisons.

## Reproduce a case

Run from a checkout with the native compiler and Odin available.

```sh
python3 tools/build_compiler.py
python3 -m verification.practical.composition_run show 63
python3 -m verification.practical.composition_run show 63 --model
python3 -m verification.practical.composition_run show 63 --exclude moved-read
python3 -m verification.practical.composition_run show 64 --exclude moved-view
python3 -m verification.practical.composition_run show 159 --exclude discard-peer
python3 -m verification.practical.composition_run inventory
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/compositions.XXXXXXXX")
python3 -m verification.practical.composition_run run "$D/report.json"
python3 -m verification.practical.composition_run check "$D/report.json"
```

Use `--start 20261230` with `inventory` or `run` for the second review window.
Any 160 consecutive unsigned 32-bit seeds cover the six factors. Use the
reported start to reproduce the same batching. A batch key such as
`56/unchecked` means seeds 56 through 63 in one program. The path number
is zero-based within that batch. Each seed contributes four lines in
`(flag, accept)` order, with false before true. `show` produces a single
seed in isolation. The report records the input digest for each batch,
the model digest for each seed and the matching output digest for each build.
`check` validates a saved run against this compiler, host, generator and
expectations. Only `run` compiles and runs fresh programs.

## Coverage

The fixed release set is the full product of these choices.

| Factor | Alternatives |
| --- | --- |
| Results | One slice, a forwarded slice and scalar, a direct slice and scalar, or two slices and a scalar with distinct or repeated backing in the producer |
| Owner selection | `if` or statement `switch` |
| Return | Assign named results and use bare `return`, or supply operands (unnamed results for direct calls) |
| Initial callback | First or last element, reassigned on one path |
| Contract | `.take` and `.owns` guarded by `ok` or `!failed` |
| Caller | Successful arm first or failure arm first |

Both inputs vary independently at runtime. Each producer allocates two
rows, calls a generic reader with the selected callback, and evaluates a
switch expression using its result. The switch straddles a known threshold.
The returned value needs a read from the other row before its deferred
release. The first 64 seeds preserve the original single-result and
forwarding-helper programs. Seeds 64–95 unpack an owned slice and a scalar
in the procedure that calls the contract. Seeds 96–127 also return a fresh
second slice. Seeds 128–159 return the selected slice twice. In both
two-owner layouts the initial callback choice also reverses slot order.
Changing the peer's first element must leave the transferred row intact.
The digest includes both values so an accidental shared backing is visible.

A shallow copy made **after** return still refers to its original allocation.
The direct cases pass either that copy or the original to the contract. Success
leaves only the destination usable. Failure leaves the full owner available
for cleanup and its slice view readable. The second owner remains live in
either case. [Compiler tests](../../tests/test_multi_result_contracts.py)
also exercise independent transfers of both outputs, type aliases, exact
generic specializations, assignment to existing names and cold/warm edits.
The contract checker needs a completed proof for the exact checked fn, with
scalar or flat numeric slice parameters and results. It does not infer this
from a callback signature, an ordinary procedure, or a different specialization.
Nested owning elements and default arguments remain outside this summary.

The staged call computes a digest of the three row elements. The runtime
call computes the signed digest after the transfer decision. A separate
scoped observer uses the result through immutable bindings, aliases and
nested expressions from the [earlier grammar](programs.py). Output contains
the staged digest, observer result, signed digest and ordered effect sites.
The trace checks LIFO scope exits and early returns. The allocator checks
outstanding allocations and bad frees at the procedure boundary. The model
tracks the identity of each surviving owner. The runtime checks observe it
through distinguishable contents and effects, without inspecting physical
addresses or all internal scratch allocations.

The matrix covers 160 configurations and 640 paths. Each path runs in
checked, assertion-disabled and unchecked optimized builds. Observer syntax
counts include lazy operands even if a particular run skips them. The
report lists modeled dispatch, owner and destination combinations separately.
These measurements describe this bounded grammar. They do not prove a
property for arbitrary combinations of Thor features.

## Exclusions and rejection checks

The model must reject eight deliberate changes for every seed, four more
for direct calls and another two when a second owner is present.
No compiler result chooses the valid inputs. An unexpected rejection of a
positive program fails the run.

| `--exclude` | Change |
| --- | --- |
| `missing-cleanup` | Omit cleanup of the row left behind |
| `released-result` | Release the returned owner on the way out |
| `moved-read` | Read the original binding after successful transfer |
| `wrong-release` | Defer cleanup through the original binding after transfer |
| `wrong-type` | Substitute a Boolean for an integer |
| `out-of-scope` | Use a caller-local name in the producer |
| `moved-alias` | Read a shallow copy after successful transfer |
| `moved-view` | Read a pre-existing slice view after successful transfer |
| `alias-release` | Release the transferred storage through a shallow copy |
| `view-transfer` | Pass a borrowed view where the contract requires ownership |
| `discard-peer` | Discard the second owner with `_` |
| `lost-peer` | Omit cleanup for the second owner |
| `'effect in fn'` | Inject a logging operation into a pure expression |
| `'empty view'` | Index after three successive tail operations |

For each result layout, the runner checks all applicable source mutations
at both opposite corners of the other five factors, even for rotated windows.
It uses `thor check` on 92 invalid programs and requires 94 errors at the
predicted files, lines and columns with matching messages and diagnostic
codes where available. A released repeated result requires two distinct
slot diagnostics on one return, in either order. Bad producers
are isolated from secondary errors in callers that would need the missing
proof. Controls have no entry calls or explicit staged request and the
runner never executes a control binary. The final two exclusions are
model-only. Their replay prints the excluded tree. No compiler rejection
is claimed for them.
