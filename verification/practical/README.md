# Measuring Thor verification coverage

[Published baseline](baseline.md) · [Evidence](baseline.json) · [Generated programs](generation.md) · [Roadmap](../phase3/practical-roadmap.md)

For current compiler checks, start with [fast and release runs](replay.md)
and [fixed and rotating comparisons](continuous.md).
See [generated lifetime comparisons](memory-differential.md),
[independent safety evidence replay](safety-evidence.md) and
[nested ownership and dependency edits](deep-ownership.md) for the fn and vet checks.
Read the [independent comparison and rewrite rules](comparisons.md),
[ownership bounds](bounds.md) and [mutation results](mutations.md) for
their separate scopes. Reconcile those campaign reports offline with
`python3 -m verification.practical.validate recorded`.

The [Step 9 audit](selected.md) includes the [ownership pilot](ownership.md),
the [full proof inventory](selected.json), and [additional compiler observations](selected-runs.json).
Use `python3 -m verification.practical.selected check` to rebuild the selected
proofs and `python3 -m verification.practical.closure recorded` to check
the saved results. These measurements are separate from the coverage baseline.

The baseline counts the reviewed Step 2 tests. The [Step 3 sample](generation.md)
has separate denominators for valid routes and invalid builds. Adding the two
counts would double-count related behavior and mix different units.

Start with a rule, family, interaction, or syntax context. These commands run
from the repository root. They reconcile the recorded results with current
sources and test discovery. They do not rebuild the compiler or rerun Lean.

```sh
python3 -m verification.practical.measure check
python3 -m verification.practical.measure show --key fn-callback
python3 -m verification.practical.measure show --key ownership
python3 -m verification.practical.measure show --key 'Branch-sensitive reads'
python3 -m verification.practical.measure show --key syntax/format
```

Omit `--key` to export the full JSON view, including all per-rule and per-family
command cells. For example, `fn-callback` has evidence for individual signature,
binding and dispatch obligations. Its scopes say exactly which callback types
and invocation patterns each result covers. An empty matrix means there was
no dedicated command probe for that key.

## How to interpret a result

| Unit | What earns credit | What stays separate |
| --- | --- | --- |
| Rule | A named test linked in the [specification](../../docs/semantics.json) or [joint exercise list](interactions.py) passed. | A test can check rejection, tools, a model or runtime behavior. Test discovery alone earns no credit. |
| Family | Count each linked method once within that family. | A method can serve several families. Adding rows would double count. |
| Model obligation | The [reviewed inventory](../../docs/validation/translation-status.md) lists a model, and a fresh Lean audit checked the declarations and signatures. | Each scope and its assumptions still apply. Open obligations and production proofs remain separate. |
| Replay | A linked method checked the relevant source, Odin, program or project fragment. | A replay test exercises specific inputs. Only a successful check of a particular output can certify that output within its model. |
| Interaction | A reviewed method exercises two or more rules together. It has a focus context and an area from the definition audit. | Shared citations, separate proofs or matching labels do not establish the general composition property. Generator sizes are input bounds, not extra passing methods. |
| Command | One command, profile, compile-time policy and cache history on the recorded target. Runtime observations also count each pair and input once. | Only the named fixtures earn mode credit. A short-circuited operand may intentionally have no effect. Other targets have no result here. |
| Project | Fresh replay and saved-certificate replay agree for that project and compiler. | Project coverage does not measure vet, safety, build success or language coverage. A first unsupported form may mask further limits. |

**Status meanings.** Passed and failed come from direct outcomes. Skipped
means the runner explicitly declined a test. Archived methods are excluded by
the native runner. Unsupported marks a known boundary with a reason. A missing
observation invalidates a capture. No sample is assigned where a table shows a
dash. An expected vet verdict of `undetermined` checks CLI behavior only.
The [conditional theorem](../phase3/conditional-step-b.md) retains its original
assumptions and unfilled production obligations.

## Reproduce the measurements

Use a matching checkout with the test dependencies, Lean, the Odin SDK, Rust
and the 22 local projects in `$HOME/Code/Thor`. The other 30 projects are
bundled. The published baseline is local to the recorded Mac target. No
remote host is used. Replays use the ordinary checked, normal policy.

```sh
set -e
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/step2.XXXXXXXX")
python3 tools/build_compiler.py
python3 -m tools.translation_gate check
python3 -m unittest verification.practical.test_measure tests.test_assertion_hygiene
python3 -m verification.practical.batch "$D/native" 5
python3 -m verification.practical.modes "$D/matrix.json"
python3 -u tools/check_vet_proof.py --compiler rust/target/release/thor-rust \
  --premises "$D/premises.json" > "$D/proof.log"
python3 - "$D" "$HOME/Code/Thor" <<'PY'
from pathlib import Path
import sys
from tools import translation_gate as gate
gate.corpus(Path(sys.argv[1]), gate.projects(), Path(sys.argv[2]))
PY
python3 -m verification.practical.measure capture --raw "$D" \
  --local-projects "$HOME/Code/Thor" --output "$D/view"
python3 -m verification.practical.measure check --output "$D/view"
```

The batch runs the native compiler tests, including all release-selected
methods, all cited methods and the [additional modules](roster.py). Use
1–8 workers. Modules stay intact. Workers share only fresh Lean imports in a
temporary directory and check the input and artifact identities again at
the end. Each replay still runs through Lean. For serial execution without
shared imports, create `$D/native` and run
`python3 -m verification.practical.suite "$D/native/tests.json"` instead.

The [matrix](modes.py) uses a temporary directory per command, profile and
policy. A warm request repeats in the same directory. A cold request starts
with an empty Thor cache. Reported syntax hits can also come from reuse within
one command. The run oracle compares values and ordered effects with the
[Python reference](../../tests/test_evaluation_order.py). The build fixture
executes the binary and checks its output, including when assertions are
disabled. Vet checks explicit owner transfer and the unsupported optimization
flag. Run and build use the full unchecked profile. Vet omits optimization in
its unchecked profile and separately checks rejection of the release request.

Keep raw logs outside the published snapshot. Review any failure before
publishing. After a test-only correction, an explicit `--rerun PATH` on
`capture` accepts a single additional native report for *all* selected tests
in every failed module on the same compiler and floor. To make that report,
pass a JSON array of those exact IDs as the second argument to
`python3 -m verification.practical.suite "$D/repeat.json" "$D/repeat-names.json"`.
The first results remain visible. For a changed compiler or floor start a
fresh measurement. Omit `--output` on capture only when deliberately replacing
the published baseline. This is a development measurement. The separate
[release gate](../../docs/validation/translation-gate.md) also checks other
conditions such as performance.

## Repairs during the first measurement

* Five project checks compared the generated raw pointer against an obsolete unqualified spelling. The checker now requires the exact builtin qualification. Tests change it to both an unqualified name and an unrelated qualifier.
* The scalar driver review now checks the shipped output-path calculation. A negative test restores the earlier expression.
* The runtime rendering context already had three projections. The coverage floor was missing the binding and tool-diagnostic links. The grammar signature matched the previous digest exactly when changing just 614 links back to 612. The extension inventory test still expected 323 contexts and 600 links. It now checks the current 332 and 614, including the specific runtime projections. The archived initial Step 2 report retains that test's first failure.

The Step 2 corrections concern verification and its reference data. Step 3
changed the compiler's [diagnostic option handling](generation.md#saved-failure).
The published baseline uses a fresh measurement on the corrected compiler.
All 1,462 selected methods passed on their first run. The language rules,
production proof claims and toolchain assumptions are unchanged.
