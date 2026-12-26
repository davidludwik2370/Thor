# What a passing translation release check means

Start with the [rule table](translation-status.md). Find the rule, read its
model limit, then check the typed file column and the linked restrictions.
For example, a word store in the [production grammar](translation-production.md)
can receive a typed replay proof. A different array expression in an
otherwise valid file may fall outside that grammar. An ordinary build
does not run Lean or certify its output.

## Three distinct claims

1. **Model theorem.** For every accepted, resolved, typed unit in the
   [extension model](translation-extensions.md), the modeled translator
   produces a valid typed Odin unit. It preserves the public interface and
   accepts every permitted source call. Each such call has a target execution
   and every target observation is allowed by the source. This includes
   divergence in the modeled execution semantics. For deterministic behavior
   the observations agree. The modeled builder succeeds exactly on the
   accepted domain. The [release statements](../../tests/translation_gate.lean)
   use the actual Lean theorems and spell out the requirements independently.
2. **Checked output.** A successful typed production replay additionally
   connects the submitted source and target bytes, control records, unchanged
   native driver and each recovered region to the model. The connection
   requires the specific grammar and successful check. Older linked project
   and saved certificate checks use separate theorems with their own
   assumptions. Their results never confer typed file coverage.
3. **Outside the check.** Unsupported inputs receive no claim. The
   [assumption ledger](translation-boundary.md#reviewed-inventory) covers
   language intent, trusted tools and external behavior, temporary dependencies
   and evidence handling. The [case table](translation-extensions.md#case-inventory)
   and [obligations](translation-coverage.md#individual-rules) spell out
   restrictions. Translation correctness alone does not establish that the
   source is memory safe.

## What blocks a release

The [workflow](../../.github/workflows/translation.yml) runs on pull requests,
main and manual requests. The portable, patch and installer refresh workflows
must wait for this same job before preparing or updating assets. The check
runs on Linux for the source revision. It makes no claim that a platform
binary uploaded later is identical to the tested Linux binary.

- Recompute the classified source inventory. Compare the reviewed
  [floor](translation-floor.json) with the current inventory and, when present,
  the first parent's floor. The first revision introducing the floor has
  no parent floor to compare. Each rule retains its model boundary, proof
  links, tests, cases and typed replay coverage. New coverage in one rule
  cannot compensate for loss in another. A digest records reviewed text or
  a structured claim. It cannot judge the truth of that claim.
  The second floor format also tracks open scopes, implementation
  requirements and the [8.12a review](translation-correspondence.md).
  An earlier first-parent floor still checks all the claims it recorded.
- Check the reference and implementation inventories. Rebuild the Lean
  modules, audit dependencies and axioms, compare generated tables and
  guards and run the compiler comparisons. Compare elaborated theorem
  and structure signatures and export `premises.json` alongside
  `coverage.json`. Run assertion hygiene, the
  translation and semantic test modules, including the [finite generated
  challenges](translation-challenge.md), and every test cited as replay
  evidence by a proof obligation. Replay tests in other modules are
  selected by exact name and run once even when several proofs cite them.
  The floor records the combined selection. Its test modules are reviewed
  inputs. Missing, skipped, repeated or failed tests block release.
  Use `python3 tools/check_semantics.py --run` separately to exercise all
  rule-linked tests, including ones cited only as examples or regressions.
- Replay the bundled projects twice, once from fresh output and once from
  newly emitted certificates. The runner checks each identity, compiler,
  mode, status and theorem. Each path must match the other and the reviewed
  [project roster](translation-corpus.json). A missing, repeated, timed out
  or mismatched project fails even if another project is unsupported.
  The external local projects are opt-in because CI has no checkout of them.
- Benchmark `comptime_modes`, `parallel` and `scoped_owners` with one Odin
  thread. Both compilers build the same candidate inputs. Each cold sample
  has an empty Thor cache. Warm samples reuse separate primed caches. Output
  directories are always fresh. Compilers alternate which goes first in
  each pair. Every workload and cache state must have a median
  candidate/reference time ratio at most 1.05. CI takes ten pairs per
  cell. This is a regression signal on one host, with toolchain and OS
  caches already primed. Inspect the raw pairs for noise.
- Check the compiler and reviewed inventory again before writing a passing
  summary. The workflow uploads the report directory even on failure.
  Partial logs are useful for diagnosis. Only a successful job with
  `mode = release` in `summary.json` counts as a release run.

## Reproduce or extend

Use the pinned Lean and Odin versions from the workflow. Build the candidate
and a separate prior checkout with `python3 tools/build_compiler.py` in each.
Let `ref` point to the prior checkout. Use an output directory that does
not exist yet.

```sh
python3 tools/translation_gate.py check
python3 tools/translation_gate.py run --sdk "$(odin root)" \
  --baseline "$ref/rust/target/release/thor-rust" --baseline-root "$ref" \
  --previous-floor "$ref/docs/validation/translation-floor.json" \
  --output dist/validation/translation-run
```

Omit `--previous-floor` only for the initial comparison with a revision
that predates the floor. Add `--local-projects "$HOME/Code/Thor"` for the
22 additional projects. For development `--core-only` selects the current
typed verification, inventory and semantics modules and labels the report
`local-core`. No previous success report is accepted as input.

Follow the [source review](translation-review.md) when implementation,
evidence or rule definitions change. After reviewing and pinning those
changes, use `python3 tools/translation_gate.py propose NEW_DIRECTORY`.
Review both generated files against the maintained versions. Install
additions in this directory, review the new floor fingerprint and rerun the
checks. Changing only the current floor cannot override a lost parent claim.
A genuine reformulation or retirement requires a separately reviewed
migration of the comparison, including the old and new theorem statements
and tests establishing what is retained.

## Decision after Core 7

Keep the typed release checks and expand by rule where it improves the
connection to production code. The most useful next step is to connect
more real source bindings, type choices and emitted expressions to the
existing typed model. A universal source-to-output guarantee would also
need to discharge every temporary assumption, including external parser
and resolver behavior, native implementation, runtime, caches and delivery
under every supported configuration. That is the separate Core 8 goal.
The current evidence does not justify declaring it complete or replacing
these checks with an unconditional compiler claim.
