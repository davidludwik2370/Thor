# Pairing proofs with compiler checks

[Progress](../../docs/validation/translation-progress.md) · [Previous review](../practical/obligation-review.md)

For each stage, prove a reusable statement, independently predict what a real compiler invocation must account for, test the shipped implementation against those predictions, and deliberately change the evidence to check that omissions are visible. Keep production search limits and normal build costs unchanged. Use targeted checks during development. Estimates are active engineering time.

| Stage | Focus | Deliverable | Initial estimate |
| --- | --- | --- | --- |
| 1 | Complete branch and early-exit coverage | Derive paths and stopping prefixes from structured control flow. Check continuations, return snapshots and cleanup against an independent oracle and actual compiler decisions. | 4–12 h |
| 2 | Alias preservation through resizing and nested containers | Relate nested projections to live generations, including growth with and without relocation. Compare aliases before and after updates. | 6–16 h |
| 3 | Callback targets and generic specialization | Relate captured and reassigned targets to the complete specialized call set. Check each alternative against observed selection. | 8–20 h |
| 4 | Composition of checked function guarantees | Compose callee entry, result and ownership proofs at actual call sites. Check forwarding and discharge of obligations across calls. | 8–20 h |
| 5 | Incomplete information and vet limits | Show how an unknown operation, missing path or exhausted budget affects the verdict. Test conservative outcomes at the existing limits. | 6–16 h |
| 6 | Evaluation order across more transformations | Extend exactly-once, ordering and stopping proofs to additional transformations. Compare observable effects and diagnostic locations. | 6–15 h |

## Stage 1 completion criteria

* Replace a supplied list of paths with a derivation from the structured program. Cover correlated choices, nested scopes, multiple arms, ordinary continuation, early return, abrupt stop, loop back edges, break and continue. Check finite observations at arbitrary depth. An incomplete exploration must remain visible.
* Account for all and only the cleanup registered on each route, in reverse scope order. Relate the resulting paths to the existing ownership and return proofs. Check both omitted exits and spurious fallthrough.
* Pair the proofs with an independent language-level calculation and checks on the actual compiler. Include positive and negative cases, normal and exceptional control, and changes that preserve other outputs. Never execute intentionally invalid fixtures.
* Record measured results, limitations and the inputs that still need production correspondence. A model theorem and sampled observations cannot establish a universal property of the Rust frontend.

## Stage 1 review

Completed on the local Mac, 2026-12-31. The initial estimates above are planning estimates. Stage 1 reused the return, dispatch and cache proofs and the isolated compiler observer. The elapsed time was about 25 minutes.

1. [Model and proof boundaries](../practical/hardening.md#stage-1--deriving-branches-and-early-exits). Added 23 general theorems and 15 concrete controls. All 152 earlier declarations retained their statements and axiom lists. The hardening family now contains 92 general theorems and 98 checked examples. The model grid agrees on 8,032 rows.
2. [Compiler comparisons](../practical/safety-evidence.md#branch-and-early-exit-comparisons). The new 342 inputs produced 51 acceptances, 146 missing-cleanup errors and 145 other expected function safety errors. All matched. The observer recorded 390 analysis passes, 1,162 returns, 1,156 cleanup operations and four stops. All 17 deliberately changed records were rejected. The 100 earlier programs and 26 earlier controls also passed. Native checks covered 192 selections per mode and an ordered scope trace in each of three modes.
3. [Regression tests](../../tests/test_branch_coverage.py). A valid switch produced one incomplete lifetime finding and three possible cleanup findings. The lifetime pass now joins a falling case with the next body's direct entry after unwinding the case. The project evaluator follows the next body without evaluating its selector. Both modes retain the existing search limits. The ordinary Mac command also traced an invalid read after a deferred release.
4. The evidence addresses the structured control model and the tested compiler cases. The mapping from arbitrary source to this model is still a production obligation. The language-wide counts remain 437 of 626 scoped obligations and 28 open production proofs. No placeholder was filled by assuming a compiler result.

One precision limit belongs with Stage 5. In a loop over `0..<2`, let case 0 fall through to case 1, which continues the loop. Put an empty default arm before a cleanup following the switch. The cleanup is unreachable. The project evaluator verifies a single release after the loop, while the lifetime pass can still warn about a possible second release. A future improvement should distinguish a proved unreachable site from a site simply absent from a trace. Suppressing all such warnings would erase genuine uncertainty.

Stage 2 is next. Use aliases that remain live after growth as a positive control alongside aliases that require refreshing after relocation.

## Stage 2 completion criteria

1. Derive nested reads from a root header and a list of projections. Distinguish a copied child header from a view through its enclosing storage. Account for slice offsets, index bounds at each step, shallow copies, replacement of one slot, independent siblings and shared children.
2. Characterize successful operations within capacity, in-place growth, relocation and failed growth. Show which aliases survive, which need refreshing and why later operations cannot revive a retired generation. Include shrink and re-expansion. Tie the read results to the checked storage model and Stage 1 paths.
3. Compare the formal transitions with independent source-level expectations. Check real function diagnostics, project decisions, alias provenance and growth observations. Include accepted and rejected cases, changes that keep the final answer unchanged, and native checks of defined behavior in all three build modes.
4. Keep search limits fixed. Record what the proof assumes about source extraction, allocation and the runtime, plus any remaining differences in precision.

## Stage 2 review

* [Nested alias model](../practical/hardening.md#stage-2--nested-aliases-and-growth).
  The projection, growth and alias modules add 36 general theorems and 25
  concrete controls. All 190 earlier declarations keep their statements and
  axiom lists. The 8,032 earlier grid observations are unchanged. An additional
  594 rows check each allocator choice and the resulting generation or failure.
* [Independent compiler comparisons](../practical/safety-evidence.md#nested-alias-comparisons).
  The compiler and observer must agree with predictions made from the source.
  Function checks include nested aliases and early cleanup. Procedure traces
  cover failed growth, in-place success and relocation. The release check
  rejects a missing panel, changed inputs or stale compiler identity.
* [Compiler regressions](../../tests/test_alias_coverage.py).
  The checked function analysis used to lose length on reserve. At a join it
  also discarded all information about spare capacity if the lengths differed.
  It now keeps the lower bound for matching capacities, consumes that bound
  on append and keeps the write index unknown. For instance, lengths 2 and
  3 at capacity 5 allow two further single-element appends on both paths.
  The third may move the buffer. Reading through an older slice at that
  point still fails. A private checked buffer with an independent view also
  triggered redundant lifetime findings. Vet now uses the exact checked
  specialization for those standalone growth operations. It retains findings
  for caller-owned objects, uncertain storage and ordinary procedures.
* The search limits are unchanged. The model presupposes a resolved path,
  generation identities and ordinary allocator behavior. The compiler
  comparisons test that correspondence on finite inputs. The language-wide
  counts remain 437 of 626 scoped obligations and 28 open production proofs.

Completed locally on the Mac, 2026-12-31, in about 35 minutes. The release
compiler accepted 402 functions and rejected 174 at the expected spans,
including 12 with separate parent and child diagnostics. Vet classified 15
procedures as safe and identified the three stale reads. All 20 modified
alias records were refused. The 100 earlier safety cases and 342 branch cases
also passed, giving 1,036 programs, 3,632 compiler invocations and 63 rejected
controls across the panels. One intermediate branch comparison differed at
`static-10-0`. Two full branch reruns and ten fresh individual comparisons
agreed. The original cause was not reproduced. The comparison remains strict.

The 313 distinct targeted tests passed. Native runs covered the 402 valid
functions plus branch, generic, shrink and three-level alias controls in all
three modes. The regular shell command accepted a safe build, verified the
three positive projects, rejected two stale function reads and reported an
unsafe project with exit 3. No Windows or full release-suite run was involved.

## Stage 3 review

Completed locally on the Mac, 2027-01-01. The production search limits
are unchanged, including the limit of eight callback alternatives.

* [Callback proofs](../practical/hardening.md#stage-3--callback-selection-and-specialization)
  add 13 general results and 22 concrete checks. A selected function is
  identified by its declaration and complete ordered substitution. The
  collector accounts for every reachable key on completed paths, including
  earlier copies that survive reassignment. The earlier body checks apply
  to each key. The preceding 251 statements and axiom lists are unchanged.
  All 8,986 Lean observations matched the independent calculations.
* [Compiler comparisons](../practical/safety-evidence.md#callback-comparisons)
  matched on all 360 new programs, with 180 accepted and 180 rejected at
  the predicted call. The observer recorded 780 planned calls and 780
  consumed summaries across 540 analysis passes. All 21 altered records
  were rejected. Across all four panels, 1,396 programs produced 4,712
  compiler invocations and 84 rejected controls.
* [Function safety](../../rust/src/fnsafety_expr.rs) used overload ranking
  across possible values of a callback. A concrete function reading the
  first input could hide a generic one reading the second. With the second
  input released, the earlier shell command issued a warning and still
  printed a safe verdict. The compiler now plans each known runtime target
  separately. Incomplete plans fall back to checking all inputs under the
  declared contract. Actual overload groups still use overload ranking.
* [Conditional lowering](../../rust/src/lower.rs) put parentheses around
  generic procedure references. Odin could then select the same arm for
  both flag values. Bare procedure references now receive the destination
  signature directly. Other expressions keep their grouping.
* [Regressions](../../tests/test_dispatch_coverage.py) cover both fixes,
  reordered named inputs, specialization-dependent reads, real overloads
  and both sides of the limit. The native runs check 240 choices in each
  of three modes. The installed shell command rejected the missed read,
  accepted a saved copy and built and ran the two-arm example with both
  `#run` and `#runtime`.

These proofs start from resolved locations, structural signatures and
specialized bodies. Source correspondence is tested on finite inputs.
The wider counts remain 437 of 626 scoped obligations and 28 open production
proofs. No Windows or full release-suite run was involved.

## Stage 4 review

* [Composition proofs](../practical/hardening.md#stage-4--composing-checked-calls)
  add 13 general results and 31 concrete checks. All 286 earlier statements
  and axiom lists are unchanged. All 9,466 model observations matched the
  independent calculations. Given a valid entry and an accepted chain,
  every selected body's normal returns restore the caller with results in
  position after deferred cleanup. Each received owner is retired or passed
  on exactly once. For an outer caller returning only inline values, the
  live allocations at return are exactly those live at entry.
* [Compiler comparisons](../practical/safety-evidence.md#composition-comparisons)
  matched all 480 checked functions and 96 procedure callers in 1,632
  invocations. Thor accepted 192 functions. It rejected 96 expired inputs,
  96 expired results and 96 missing cleanups at the predicted spans. The
  observer recorded 1,344 calls, 1,344 summary uses and 2,592 cleanups.
  All 36 altered records were rejected, including changes to intermediate
  facts that preserve the final verdict.
* [Project verification](../../rust/src/memory_arrays.rs) previously stopped
  when a procedure bound a checked generic function's two slice results
  and a scalar. Vet now checks the specialization, inputs and exact result
  layout before tracking each returned owner. Named arguments can be
  reordered when they are local identifiers. Unproved expressions, missing
  owners and unsupported nested layouts stay out of this rule.
* [Targeted tests](../../tests/test_compose_coverage.py) cover grouped and
  named results, selection between concrete and generic callbacks, reordered
  inputs, aliases, partial forwarding, compile-time calls and diagnostics.
  Native checks exercise 96 live cases with ordinary and forced runtime
  calls under checked, assertion-disabled and unchecked release settings.
  A procedure that reads a released result still gets a lifetime finding.
  Missing cleanup alone remains a separate leak finding.

The proof covers finite chains of modeled frames. It assumes resolved
argument maps, specialized bodies and continuations in execution order.
The source comparisons sample that mapping. The language-wide counts
remain 437 of 626 scoped obligations and 28 open production proofs.

Completed on the Mac on 2027-01-01. The five comparison panels and their
replay passed on 1,972 programs with 6,344 compiler invocations. They
rejected all 120 altered records. The 476 distinct targeted tests passed.
The ordinary shell command went from undetermined to safe on the named
return example. It rejected a checked call with an expired required input,
retained a lifetime diagnostic for a procedure reading a released result
and passed both build and run. Search limits are unchanged. There was no
Windows or full release-suite run.

## Stage 5 review

* [Incomplete paths and vet limits](../practical/hardening.md#stage-5--incomplete-paths-and-vet-limits)
  adds 17 general results and 24 concrete checks. The earlier 330
  statements and axiom lists are unchanged. All 10,482 model observations
  matched, including 512 verdict cases and 504 histories of jumps.
  A feasible violation in the visited prefix takes precedence. Safety needs
  at least one complete method from the original entry. Two successful
  partial checks cannot fill in each other's missing paths.
* [Compiler comparisons](../practical/safety-evidence.md#limit-comparisons)
  matched 76 programs in 152 invocations. The expected outcomes were
  32 safe, 11 unsafe and 33 undetermined. The checker distinguished 919
  started executions from 936 tasks removed from the queue, checked 39
  structural starts and 35 limit events, and rejected all 28 altered
  records. The allowances remain 32 executions, 16,384 steps apiece,
  4,096 structural steps and a nesting limit of 80 for both methods.
* The Stage 1 loop now passes without a redundant lifetime finding.
  [Vet](../../rust/src/memory_execution.rs) records the actual transfer
  after an `if` or `switch` in `main`. For this rule the immediate next
  expression must be the only site of a pending unverified lifetime
  finding. Every observed transfer must skip it and path exploration must
  be complete. Unvisited helpers, missing observations, possible leaks
  and cleanup cutoffs remain separate.
* [Regression tests](../../tests/test_limit_coverage.py) vary the trip
  count, switch subject, `break`, `continue`, comments, diagnostic modes,
  unrelated owners, queued siblings and unresolved operations before
  or after the jump. Native checks on the live examples exercise checked,
  assertion-disabled and unchecked release modes.

The proofs cover the structured model. They do not establish the
classification of every Rust operation or its exact cost from arbitrary
source. The wider inventory remains at 437 of 626 model obligations
proved with 28 open production proofs.

Completed locally on 2027-01-01. The six comparison groups and offline
replay passed on 2,048 programs with 6,496 compiler invocations. All 148
alterations were rejected. The 489 targeted Python and five Rust tests
passed. The installed command reported safe without the old warning for
two iterations, unsafe with exit 3 for three, and undetermined on a
pending branch with unsupported work. Build and run passed on the safe
case. No Windows or full release-suite run was needed for these checks.

## Stage 6 review

[Order](../practical/hardening/HOrder.lean) relates compositional evaluation
to an explicit operand stack. The continuation theorem applies to recursively
nested expressions, arbitrary incoming stacks, observable writes, branch
selection, type-only queries and exits through generated calls. Entry and
exit controls also cover a saved named result and one deferred effect. The
proof model uses natural numbers and one mutable cell. It assumes the
operand rule is already known.

The [independent oracle](../practical/order_cases.py) supplies expected
values, exit sites, final storage and effect sequences without using the
target machine. The [production checks](../../tests/test_order_coverage.py)
exercise the same cases in emitted programs and compile-time evaluation.
Each of 384 rows runs through three source contexts and three build
profiles in both modes. Mutations remove cleanup, evaluate an erased
witness or duplicate a call while preserving the numeric result.
Diagnostic checks compare the original file, line, byte boundaries and
UTF-16 columns under LF and CRLF.

A range helper could swallow an operand's `or_return` and let the
enclosing procedure continue. Other helpers could reject legal operands
or direct a loop exit to the wrong scope. The compiler now carries the
status outward, restores optional result inference, and keeps the actual
failing location for a deferred `#branch_location`. The follow-up below covers
mixed transfer targets in a single generated expression. A tracked
string fixture checks cleanup after the second or third operand exits.

The release proof record adds 14 theorems and 24 controls. The 371
previous declarations retain their statements and axiom lists. All
10,866 observations are compared independently. These proofs and tests
leave the separate 437 of 626 rule inventory and 28 open production
proofs unchanged. The model assumes correct extraction and the compiler
checks sample that boundary.

Completed locally on 2027-01-01. All 337 targeted tests passed in the
final groups, including the assertion audit and the production index
handoff. The ordinary shell command reproduced the original range error
before installation. After replacing only its tested executable, check,
build, run and a 384-row staged replay passed. The six paired stages
are complete at the stated model and test boundary. No search limits
changed. The full release suite and Windows were outside this run.

### Stage 6 follow-up · [Mixed early exits](../practical/hardening.md#mixed-early-exits)

A generated helper with more than one destination now preserves the
first failure and dispatches in the original caller. Labels distinguish
two loops even if both exits use the same operator. Single destinations
retain the original status representation. The 13 additional theorems
cover route collection, decoding, nested propagation and cleanup order.
The 15 controls and 216 independent predictions include deliberately
wrong route, error, site and cleanup choices. The separate production
proof inventory is unchanged.
