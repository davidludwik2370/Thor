# Independent comparisons and equivalent programs

[Roadmap](../phase3/practical-roadmap.md) · [Seed grammar](generation.md) · [Observation code](checks.py)

## Step 4 — compare implementations

The [independent Odin generator](odin_reference.py) consumes only the typed
trees. It emits explicit temporaries and branches. Arithmetic replaces
the selected function value. Direct reads replace the polymorphic reader.
Odin computes the expected fold at runtime. Its main procedure runs the
producer and the caller under a tracking allocator. It shares neither Thor
rendering nor expected values with the Python evaluator.

For each of the [96 seeds](generation.md#fixed-sample), both input values
are checked against the same independently evaluated observation, including
the folded result, return value, ordered sites, final newline and successful
termination. Matching both implementations to the same predicted line also
compares them to one another. The Odin reference has no compile-time policy.
Its ten profile/history combinations run once each. Thor uses all 40
profile/policy/history combinations.

* `build` requires a newly produced executable and runs it.
* `run` compares ordinary Thor output directly.
* `transpile` must produce an Odin file in the requested directory. Invoke
  Odin on those exact bytes once, with the same profile, the input and output
  locations and the two required runtime collection paths. For the
  [Step 9 callback tests](selected.md), an emitted import from
  `__thor_project` also requires the emitted directory as that collection's
  root. No repair pass, compiler retry or extra behavioral option is allowed.
* `vet` checks the generated packages, a checked owner transfer, a valid
  alias read, and a stale alias read. The latter is inspected statically.
  It requires a definite lifetime diagnostic at the use. When bounds checks
  are active it also requires exit 3 and a trace connecting release and use.
  Disabling bounds checks makes the overall verdict undetermined even when
  there is a separate finding. Each undetermined verdict must explain itself.
  An undetermined result gives no safety credit.
* Five invalid changes on three seeds run only through `build` and `vet`.
  Require a single expected primary diagnostic in the source file, on
  the expected line, and exit 1. Never execute a negative fixture.

A cold/warm pair shares a private temporary directory. No compiled program
survives a pair. A warm observation includes a repeated invocation even if
a compiler optimization bypasses the cache. On `vet`, the optimized profile
must reject the unsupported `-o` flag with exit 2. The unchecked profile
uses all its safety flags without optimization. The standalone Odin paths
are `-collection:__thor_runtime=runtime` and `-collection:thor=runtime`,
resolved from this checkout. A missing dependency is a failed observation.

### Reproduced compiler error

Reinstating the [previous option handling](isolated.py) only in a temporary
build reproduces the [saved seed 0 failure](regressions/scope-diagnostic.json).
The prior compiler gave three inconclusive lifetime errors for the optimized
out-of-scope case in both cache histories. The checked control and the fixed
compiler in both profiles gave the undeclared name at line 51, column 17.
Only the diagnostic selection changed. Both compilers rejected the invalid
program. The original file and [six-line reduction](regressions/scope-diagnostic.thor)
remain regression controls.

### Reproduction

Run from the repository root. Use `--fast` for the small scheduling test or
omit it for release coverage. A fresh directory protects earlier evidence.

```sh
set -e
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/comparisons.XXXXXXXX")
python3 tools/build_compiler.py
python3 -m verification.practical.differential run "$D/diff.json" --jobs 4
python3 -m verification.practical.differential verify "$D/diff.json" --raw "$D/diff.jsonl"
```

The runner records the expected plan fingerprint, compiler identity, host,
and counts by family, command, profile, policy and history. The local JSON
lines log contains the individual case outcomes. Verification with that log
checks unique cases and both histories against the reported counts and digest.
Without the log it checks consistency with the fully successful plan. Neither
form of report verification executes a compiler.

## Step 5 — rewrite side conditions

[Rewrites](rewrites.py) accept only unchanged positive trees from the bounded
grammar. A rule with no applicable site fails. The sample contains exactly
the 11 Step 3 seeds with a scoped receiving owner, a generic read, a known
callback read and a direct final-element read. Every selected seed admits
all seven rules. The other 85 remain in the original comparison sample.

| Change | Reason it preserves behavior here |
|---|---|
| Rename bindings | Fresh names, no shadowing, all uses in the same tree |
| Extract return expression | Evaluate a whole scalar operand once at the original return, before cleanup |
| Replace scoped owner with deferred deletion | Register immediately in the same scope, with no reassignment or competing cleanup |
| Specialize a generic reader | All element types here are `int`, with the same callback signature |
| Replace callback with direct call | The converted function is the known `first` or `last`, with no effect in target selection |
| Replace negative last index | The nonempty slice is a stable local identifier, so repeated header reads have no effects |
| Elide final return keyword | The final expression of the pure producer is a complete owned result |

Recheck the structural changes in the evaluator. Compare each native result
to the original oracle on both routes. Include the identity, seven individual
rules, all 21 pairs and one seven-rule composition. Higher subsets and other
rewrite orders lie outside the sample. Four controls demonstrate two invalid
moves. Duplicating an operand changes its call count from one to two. Hoisting
an operand out of a skipped arm changes its call count from zero to one.
Both pairs preserve the numerical result. The counter distinguishes them.

Run `python3 -m verification.practical.rewrites run "$D/rewrites.json"` and
`python3 -m verification.practical.rewrites verify "$D/rewrites.json" --raw "$D/rewrites.jsonl"`.
These are normal-policy run comparisons in the five build profiles, each
with cold and warm history.

## Reading the counts

The [comparison report](differential.json) includes 1,170 cold/warm pairs.
Each of build, run and standalone output has 7,680 expected lines across
the full schedule. Independent Odin contributes 1,920 more. Each line
covers both a folded value and a runtime observation for one input route.
The negative cases account for 600 rejected builds and 480 vet rejections.
There are 48 expected safe verdicts, 24 expected unsafe verdicts and 216
expected undetermined verdicts across the valid vet inputs. A further 192
vet invocations check the unsupported optimization option. Repeated modes
exercise the same cases and must not inflate the number of distinct inputs.

The [rewrite report](rewrites.json) includes 170 cold/warm pairs. The
equivalent forms contribute 6,600 expected lines across all profiles and
histories. The controls contribute 40 more. Only one compile-time policy
is used for this schedule.
