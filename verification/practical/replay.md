# Reducing failures and replaying the result

[Roadmap](../phase3/practical-roadmap.md) · [Runner](validate.py) · [Reducer](reduce.py) · [Tests](../../tests/test_practical_replay.py)

Run from a source checkout with Rust, the reviewed Odin SDK and the Thor
build prerequisites. The commands below use a fresh output directory so
that a retry cannot silently overwrite a failure.

```sh
set -e
python3 tools/build_compiler.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/practical.XXXXXXXX")
python3 -u -m verification.practical.validate fast "$D/fast" --jobs 3
python3 -u -m verification.practical.validate release "$D/release" --jobs 3
```

| Command | Scope |
| --- | --- |
| `fast` | The small independent, rewrite and bounded samples, nine supplementary controls and a fresh replay on the ordinary release compiler. |
| `release` | All Step 3–6 schedules, clean control and isolated mutation builds, automated minimization of both known failures, reconciliation and fresh replay. |
| `collect "$D/release"` | Reconcile separately completed runs on the current host and compiler, then replay the saved witnesses. Use the same names as in the release run and an output directory without a summary. |
| `recorded` | Recheck the published reports against the current plans, without running any compiler. This checks consistency only. |

Release groups positive differential cases by 48 seeds, rewrites by five
rule combinations and successful ownership checks by six families. The
ownership rejection batches retain one family each. Every expected
diagnostic is matched at its rebased line, including multiple errors in
one procedure. Each value row still has a separate expectation in order.
The original 16-seed generation campaign, vet cases, individual negative
controls and guard programs keep their original boundaries. With at least
four workers one lane runs the isolated mutations and reductions in order
while independent comparisons proceed.

Use `--original-groups` with `release` for the earlier partition. The
standalone suite commands and fast sample also keep their original group
sizes. Reconciliation checks the exact schedule and rejects mixtures of
the two partitions. Compare observation counts and identities across
partitions, since the number of compiler invocations changes. The
reducer recognizes the `pack-` labels in the new reports.

[CI](../../.github/workflows/practical.yml) runs the fast check on pull
requests and the extended check on main, version tags and manual runs. Both
run the regression modules and the [Step 9 inventory controls](../../tests/test_practical_selected.py).
The fresh Step 9 Lean build and additional compiler panel are separate
[local checks](selected.md#reproduce). The [fixed and rotating comparisons](continuous.md)
run separately in CI and in the local release tier. Invoking the standalone
`validate` commands above only runs the selected campaign. CI keeps the
JSON and JSONL evidence, rotating summary and small generated failure
sources with their recipes for 14 days. Every job uses a bounded input schedule, a fresh source directory
and temporary compiler storage. No generated executable or per-case cache
is an artifact. The runner retains only the first short error excerpt per
failed observation. Use a new output directory for each local campaign.
The [coverage baseline](README.md) and the full translation proof gate
remain separate.

## Reproducing a failure

The JSONL rows contain case names, commands, profiles, compile-time modes
and the two observations. Rebuild a case from the named suite plan and
call `checks.observe(job)` to rerun just that pair. For Step 3 use
`python3 -m verification.practical.campaign --seed 0 --fault out-of-scope`.
The [configuration table](../../docs/validation/translation-cases.json)
gives the exact flags. Reserved compiler variants build from the locked
offline dependency cache. The runner only writes inside temporary copies.

```sh
python3 -u -m verification.practical.reduce run "$D/reduction.json"
python3 -m verification.practical.reduce replay "$D/reduction.json"
```

Reduction has two explicit domains. For the diagnostic, prune clients,
isolate the producer, simplify the slice and shorten the function name.
The declaration stays in a nested block. Moving it into scope must make the
program check. Both compiler versions must point at the actual out-of-scope
use in checked mode. Only the old optimized build must instead give the
specific unresolved-type diagnostics there. Never execute a negative case.

For the wrong-index translation, discard groups of complete programs.
Every surviving seed still has its generated owner, both routes and the
same rule-derived results. Require the same seed, same route, same expected
and actual output, and agreement with the corrected compiler in both cache
histories. Refusals, timeouts and a different failing seed cannot stand in
for the original mismatch.

Both methods accept only strict reductions, stop at a fixed point under
their proposals and replay the winner in a new temporary directory. This
gives a small witness, without claiming global minimality. Other errors
remain recorded in the raw campaign for manual investigation. The replay
command reconstructs the examples from the templates and validates the
reduction record before running the fixed compiler.

## A new wrong-output report

For a value mismatch in a generated group, a rewrite group or a valid
ownership batch, give [the reducer](witness.py) the suite name, exact job
label from its JSONL row and the complete JSON report. Keep the JSONL
beside it. Add `--fast` for the fast schedule. For example, if a fast
run failed at `thor-0/run/checked/normal`, run the following commands with
that same compiler, then use the final command after rebuilding with a fix.

```sh
python3 -m verification.practical.witness shrink differential thor-0/run/checked/normal \
  "$D/fast/differential.json" "$D/case.json" --fast
python3 -m verification.practical.witness reproduce "$D/case.json"
python3 -m verification.practical.witness fixed "$D/case.json"
```

The reducer validates the full report and raw observations together.
It reconstructs jobs from named plans and preserves the selected
command, switches, policy, histories, failing function or seed, route
and output difference. A bounded row contains both route values.
The reduced record stores the surviving IDs and command settings.
`reproduce` requires the original mismatch. `fixed` requires clean results
on both histories. Non-reproducible errors and other failure classes are
left for investigation.

## Recorded run on macOS ARM64

The [release receipt](release.json) pins the six reports after comparison
to the raw records. Each of 420 generation pairs, 1,170 comparison pairs,
170 rewrite pairs and 380 bounded pairs completed both histories. The
fast schedule has 18 comparison, 6 rewrite, 36 bounded and 9 additional
pairs. The counts overlap across schedules. Compiler variants and reduced
programs have separate records.

The [replay record](reduction.json) has the options, reductions and
observations. Seed 0 shrank from 2,558 bytes to 104, retaining the invalid
use at line 4, column 12. The prior optimized failure reproduced. With
the deliberately changed index emitter a three-seed group reduced to
seed 0. For input false the expected folded value was 16 and the observed
value was 14. The runtime value and trace stayed unchanged. The original
compiler passed both minimized checks in fresh directories. A separate
run of the report reducer on the wrong-index compiler recovered the
same single seed and confirmed the fix with the release compiler.
The workflow has been exercised locally on the Mac. A hosted Linux
workflow result is separate evidence.
