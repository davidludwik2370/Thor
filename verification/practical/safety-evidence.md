# Independent replay of function and project safety decisions

[Priorities](../phase3/evidence-roadmap.md) · [Source programs](evidence_cases.py) · [Runner](evidence.py) · [Regression tests](../../tests/test_safety_evidence.py)

The [memory comparison](memory-differential.md) checks final answers across a wide range
of programs. This check takes a smaller set and also asks how the compiler got its
answers. For example, two callbacks have the same type, one reads the first argument
and the other reads the second. The original owner of one argument has been released.
Dropping the second target from the analysis can change the answer. Even with two live
arguments, the checker rejects evidence that loses a target or mixes up their effects.

## Limit comparisons

[The independent calculation](limit_replay.py) generates 76 small projects.
It enumerates allocation choices in preorder and separately computes the
costs and stopping locations for straight-line work, loops and call chains.
It derives the expected events from the fixture parameters and source
offsets. For each project the regular compiler and an isolated observer
must return identical diagnostics and exit status. Replay also checks the
order and contents of the observer's events.

* Four allocation choices require 31 attempts including splits. Five
  require 63. The 33rd queued task is still pending when the 32-attempt
  allowance runs out. An independent structural check can establish safety
  from the entry point. An unsupported operation on the remaining branch
  keeps the outcome undetermined if that check also fails.
* The work cases cross 16,384 steps per execution and 4,096 shared steps
  for the structural check. Call chains cross both nesting limits of 80.
  The separate cleanup analysis reaches its cutoff between 408 and 409
  assignments in the repeated block. The latter adds a cleanup budget
  stop, with zero leak findings.
* The other inputs distinguish a reachable violation from a candidate
  with unresolved feasibility, a bounds stop from an unchecked entry,
  and a proven jump from a missing observation. The [CLI tests](../../tests/test_limit_coverage.py)
  also check the lifetime finding, its source location and the effect of
  replacing a loop continuation with a switch break.

The 152 invocations yield 32 safe, 11 unsafe and 33 undetermined projects.
The observer records 936 queued tasks examined, 919 executions started,
39 structural attempts and 35 limit events. Replay rejects 28 altered
records, including credit for a partial path, a lost sibling and a
reset budget. [The Lean model](hardening.md#stage-5--incomplete-paths-and-vet-limits)
states the general verdict rules and their assumptions.

## Composition comparisons

The [source generator](compose_cases.py) uses two generic calls between
the outer caller and the actual read. It varies the read position, the
argument permutation at each call, the scalar type and six ways of passing
results on. These cover direct forwarding, reversed positions, aliases,
named returns and retaining either owner while freeing the other. There
are five cleanup choices per combination.

For the 480 checked-function programs the [independent calculation](compose_replay.py)
predicts 192 acceptances, 96 expired inputs at the call, 96 expired outputs
at a subsequent read and 96 named owners without cleanup. It checks argument
origins, published and reused summaries, result positions, deferred cleanup,
the remaining live owners and the final diagnostics. In particular, a
complete read summary cannot stand in for a successful cleanup check.
The release check also requires rejection of 36 altered records.

For the 96 cases where both inputs stay live, a separate procedure invokes
the wrapper directly. Ordinary vet and the isolated observer must agree.
The observer must show the expected call site, specialization and exact
sequence of owners and inline results. [Native tests](../../tests/test_compose_coverage.py)
check returned values in three build modes. Only valid fixtures execute.
The [proof](hardening.md#stage-4--composing-checked-calls) covers arbitrary
finite stacks in its model. The compiler comparisons sample concrete chains.

## Callback comparisons

The [source generator](dispatch_cases.py) specifies the selected reader for
both values of a flag independently of the resolver and Lean. Ten ways to
store or copy a callback combine with three concrete and generic signature
pairs, two scalar types, positional or reordered named arguments, and three
cleanup choices. That gives 360 programs. Exactly 180 require rejection
because a reachable reader needs an argument that has been released.

The [replay](dispatch_replay.py) compares ordinary transpilation with an
instrumented build and runs ordinary vet. It checks the declaration, type
bindings, argument origins in parameter order, consumed read effects and
call span. A valid program must receive a safe verdict without findings.
An invalid one must get the exact function error at the call. Each run
also challenges the comparison with 21 altered records, including missing
targets, swapped inputs, incorrect substitutions and a false safe verdict.

[Native tests](../../tests/test_dispatch_coverage.py) run both flag values
for the 120 cases with both inputs live. Each of the 240 choices is checked
using ordinary calls and forced runtime calls in checked, assertion-disabled
and unchecked optimized builds. Further cases cover parenthesized generic
arms at compile time and runtime, different substitutions of one declaration,
real overloads and the eight-target limit. Rejected fixtures are only
analyzed. See the [corresponding proofs](hardening.md#stage-3--callback-selection-and-specialization).

## Nested alias comparisons

Stage 2 pairs the [projection and growth proofs](hardening.md#stage-2--nested-aliases-and-growth)
with an [independent source generator](alias_cases.py) and a [compiler comparison](alias_replay.py).
The model reports the actual child generation for each allocator choice.
The compiler summarizes those alternatives for a checked function and explores
individual choices in the scalar project analysis. The comparison checks each
representation against expectations computed from the source.

* **576 functions** vary which container grows, reserve, resize or append,
  whether the request fits, the selected slot, six ways to reach a child,
  replacement and release before the read. For each input, compare the
  ordinary compiler's transpile and vet decisions with the source expectation.
  A separately instrumented compiler must give the same transpile result.
  Check every analysis pass, old and new owner, capacity bound, exact length
  when known, projected read, cleanup, return and diagnostic span. A capacity
  bound in the function analysis can be smaller than Odin's actual capacity.
* **18 procedures** distinguish the old slice, current buffer and refreshed
  slice. Compare ordinary and observed vet decisions, including the trace.
  Check each path, allocation outcome, slice offset, length, capacity, index
  and stopping reason. A concrete violation ends exploration. Otherwise every
  required alternative, including failed allocation, must be present.
* **20 changed records** exercise missing or changed paths, owners, offsets,
  liveness, lengths and cleanup. Some retain both the original verdict and
  the original event count. The replay must reject every change.
* [Native checks](../../tests/test_alias_coverage.py) exercise valid functions,
  reloading a shared slot, shrinking and re-expanding, branch joins and
  generic instantiations. They check values with explicit conditional panics
  in checked, assertion-disabled and optimized unchecked builds. Invalid
  programs are analyzed only. No production search limit changes.

## Branch and early-exit comparisons

The release check also applies the [paired Stage 1 proofs](hardening.md#stage-1--deriving-branches-and-early-exits)
to an independent test plan. The [source generator](branch_cases.py)
specifies a truth table for each of twelve forms. For each pair of input
booleans it predicts an arm, then the surviving owner. Two arms can return
the same owner, so checking the returned value alone would miss some errors.

* The Lean grid compares all four selections, owner identities and whole-body
  acceptance for 336 combinations of form, allocation choice, cleanup timing
  and fault. Forty-eight are valid. Each other case either omits cleanup
  on one reachable arm or releases the returned owner there.
* The [compiler comparison](branch_replay.py) runs ordinary and observed
  `transpile` and `vet` for each program. It checks emitted bytes or diagnostic
  packets for agreement, and independently predicts exit sites, owner
  generations, remaining liveness, cleanup locations and order within each
  arm. Six further programs check abrupt stopping prefixes and both normal
  exits of `or_return`. A stop skips deferred cleanup. The failure edge
  of `or_return` performs it.
* The second report, `branches.jsonl`, is mandatory. Seventeen changes to
  recorded evidence must be rejected even when the final verdict stays
  unchanged. They include a repeated arm in place of another that returns
  the same owner, reversed releases and a missing stop.
* [Native regressions](../../tests/test_branch_coverage.py) run all 192 valid
  input selections and an independent sequence of observable effects in
  checked, assertion-disabled and unchecked optimized modes. Invalid
  fixtures are compiled only.

The following 100-case panel additionally checks certificate packets. All five
panels use one isolated observer build and separate temporary output trees.

## How the evidence is produced

The following describes the original 100 inputs. Each additional group
above uses the same compiler and isolated observer with its own schedule,
comparison rules and controls.

1. Generate 100 distinct single-file inputs. Check the reviewed plan digest before
   invoking either compiler. The [function checker](evidence_functions.py) and
   [project checker](evidence_projects.py) independently read the generated source.
   They calculate the expected observations before seeing any compiler answers.
2. Take an isolated copy of the compiler sources. Check its revision and insert
   [read-only probes](evidence_probes.py) at unique reviewed sites. Build it offline
   with the locked Cargo dependencies. A changed hook fails the job. Only the test
   copy contains these probes.
3. For each input run the regular binary through `transpile`, `vet` and `vet` with
   `THOR_VET_PROOF=1`. Run the observer through `transpile` and the same certificate
   request. Compare emitted Odin bytes or the build error, the JSON diagnostics,
   verdict, witness and available proof input. Both binaries use the same source
   path and separate temporary caches and outputs. Only the analyzer runs on
   deliberately invalid programs. No generated program is executed by this check.
4. Require the complete event sequence for each pass. A warm project check still
   needs the original safety analysis. The cold analysis also has a helper pass
   on the single-slice factories in this set. Four consecutive revisions change
   one byte at a time while preserving the file, byte length, modification time
   and cache. Their expected results are accept, reject, reject, accept.
5. Reconstruct the observations offline and reject 26 deliberate changes to the
   actual records. Controls include an omitted exit, an incorrect specialization,
   a previous revision's read effect, duplicate release, an incorrect result slot,
   missing deferred work, a truncated search and a fabricated safe decision.

The existing opt-in packet supplies source identity, checked function instances,
identifier bindings and the project decision route. Its optional operation term
is absent for most of these inputs. The observer supplies the internal events.
A matching packet or a completed internal summary alone never earns a pass.

## Checked scope

| Inputs | Count | Required evidence |
| --- | ---: | --- |
| Conditional ownership | 8 | Both exits, aliases, immediate and deferred release, returned owner |
| Paired results and forwarding | 16 | Slot order, whole owned results, explicit transfer and cleanup |
| Repeated factories | 8 | Separate live identities from repeated calls to the same allocation sites |
| Generic readers | 4 | Exact `int` and `u8` specializations and input effects |
| Joined choices | 4 | Every selected owner or target at the shared read |
| Two-input callbacks | 12 | Each possible callee's read mapped to its own actual argument |
| Scoped bindings | 8 | Implicit returns, read-only aliases and reverse cleanup with `~:=` and `~:>` |
| Same-path edits | 4 | Context-dependent read effects and rejection after a one-byte change |
| Callback tables | 16 | Current versus saved targets, deferred dispatch, subviews and generic forwarding |
| Allocation branches | 8 | Successful and empty results, checked stops and branch-dependent reads |
| Invalid functions | 8 | Missing cleanup, double release, expired read or returning a released owner |
| Invalid callers | 4 | Ordered origin, release and read witness through a callback |

In checked functions, the input contract supplies valid storage on entry. Each
modeled read requires a live owner. The checker derives both arms of a symbolic
condition and checks each normal exit independently. Only whole, distinct
results can carry an owned allocation out. A missing required cleanup is still
a build error even when the internal liveness summary is complete.

For the project proof, the checker independently enumerates successful and
empty allocations. Each fork must have both continuations unless the analyzer
finds a concrete violation or switches to a separate proof. A checked bounds
stop ends the path before an invalid read. Cleanup is required on normal exits.
When production falls back to structural reasoning the checker requires fresh
evidence from the beginning of `main`, including checked calls and their type
arguments. It also independently runs the entire modeled tree. The search
prefix contributes no evidence toward the structural result.

The current panel expects 59 complete path proofs, 19 structural proofs,
18 rejected functions and four unsafe caller witnesses. The 19 structural
proofs have 124 independently enumerated terminal paths, including 73 bounds
stops. The internal event counts include repeated work before forks. They
are separate from the number of programs, the earlier differential corpus and
the Lean theorem counts.

## Reproduce

After building the current compiler with `python3 tools/build_compiler.py`, use
a fresh output directory. The local release tier and practical CI also run this job.

```sh
set -e
python3 -m unittest tests.test_safety_evidence tests.test_alias_coverage tests.test_branch_coverage tests.test_dispatch_coverage tests.test_compose_coverage tests.test_limit_coverage
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/safety.XXXXXXXX")
python3 -u -m verification.practical.evidence run "$D/report"
python3 -m verification.practical.evidence check "$D/report"
```

The report records the input fingerprints, observed events and recomputed
totals. Inspect the first mismatching case and event before changing an
expectation. When the compiler gains a new proof strategy or traversal order,
review its facts and update the replay explicitly. Keep the negative controls.

This is bounded executable evidence. The reader admits only the pinned
generated grammar. General loops, recursive summaries, arbitrary user types,
custom allocators, foreign calls, parallel execution and other proof routes
remain outside this panel. Some other checks cover these separately. The
observer uses the same analyzer source in a different build. Matching outputs
on these inputs checks for observable drift but cannot prove that instrumentation
is transparent for every input. Offline replay checks record consistency and
cannot attest that a particular executable ran. The related Lean results concern the structured model. No assumption about
Thor's correctness is introduced.
