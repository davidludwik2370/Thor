# Selected properties of Thor translation

[Targets](../phase3/practical-proofs.md) · [Exact statements and dependencies](selected.json) · [Ownership pilot](ownership.md) · [Source comparisons](cases9.py) · [Open production claims](../phase3/conditional-step-b.md#proof-inventory)

These are local theorems. A compiler path listed below is the code being
compared, outside the kernel proof. In particular, giving a sequence of
resolved terms, effects or addresses does not prove the Rust frontend
chooses those terms, or that native Odin executes them that way. Each section
identifies the correspondence that remains open. Names in the text are
relative to the namespace at the top of the linked module.

## 9.2 Evaluation order

1. [Sequential capture](proofs/SeqCapture.lean). For a finite list of
   state-dependent operands with explicit effects and exits, `invariant`
   and `captured` relate a reverse temporary stack to recursive source
   evaluation. `positions` counts even silent operands by position and
   `abrupt` excludes every suffix after a structured exit. No assumption
   that two occurrences of identical source text have the same effect.
2. [Saved places](proofs/SeqPlaces.lean). Given stable cells and one
   value per expanded destination, `assignment` derives exact trace order
   and the final value of every cell. `last_write` and `overlap` allow
   partial overlap. `saved` preserves the original address even if the RHS
   changes both base and index. `no_commit` excludes stores on RHS escape.
   Invalidated storage, concurrent changes and failing stores are outside
   this result. See [assignment capture](../../rust/src/access.rs#L734).
3. [Indirect and lazy expressions](proofs/SeqPlaces.lean). `target` and
   `cancelled` take the target read and actual argument behavior as local
   premises. Only normal arguments lead to dispatch, with the saved key
   and current state. `lazy_skip` and `lazy_run` cover either Boolean
   polarity including failed guards. See [call lowering](../../rust/src/lower.rs#L1124).
   [Kernel controls](proofs/SeqChecks.lean) distinguish omissions, duplicates,
   reversals, partial writes, late addresses, rereading a callback and
   evaluating skipped code.


[Source bridge](proofs/SeqSource.lean). `ordered_path` derives a
`Control.Runs` judgment for any continuation from one run per reached
operand, threading heap and serial. `places` connects exact arity to
the existing ordered store fold. `callback` assumes the selected action
runs after its arguments and `skipped` has no unselected run premise.
`live` constructs a nonempty path. Process termination and divergence
require separate rules. The `operands` program and seven altered programs
exercise these distinctions with ordinary build, run and unchanged emitted
Odin. Connecting each resolved operand, cell layout and dispatch action to
the shipped paths still belongs to `commands.valid` and `link.emitted`.

## 9.3 Control flow and delivery

1. [Control](proofs/FlowExit.lean). `search_path` accumulates the effects of
   failed tests and remembers a default, given individual guard runs.
   `chain_exit` and `fall` distinguish a structured exit from entering the next
   body without testing it. `selected_path`, `nested` and `route` handle any
   list of enclosing labeled blocks. They consume exactly a matching break.
   Continue propagates to the loop, whose post step is covered by the existing
   [loop rules](../phase3/P3GeneralStatements.lean). Compare
   [switch lowering](../../rust/src/switches.rs).
2. [Cleanup](proofs/FlowStack.lean). `lexical` captures the environment
   binding at registration. `reverse_once` proves exact reverse order,
   using a separate entry per registration, including silent actions.
   `Drain` requires each action to return normally on the preceding
   action's output heap. `early` skips future registrations.
   `branch_cleanup` and `snapshot` carry the chosen exit and its site
   through the active cleanups. Traps and process exit bypass this rule.
3. [Delivery](proofs/FlowPack.lean). `components` and `packed` derive arity
   and order from individual post-cleanup reads for named positions and
   snapshots for unnamed positions. `publish` uses the existing publication
   contract to preserve logical bytes, types and nested references through
   scratch closure. `survives` also needs the independent whole-owner
   judgment. Bytes alone cannot authorize deletion.
   [Controls](proofs/FlowChecks.lean) cover native, promoted, pre-specialization
   and non-Odin conventions, hidden fields, saved slots, default-before-hit,
   reversed order and wrong-label consumption.

The earlier [entry rule](../phase3/P3GeneralSpecEntry.lean) reloaded named
results for **every** pure function. The [delivery rule](../../docs/language-rules.md)
and native compiler snapshot a plain scalar. A mixed owned pack reloads
scalar siblings and a result type unresolved at the declaration retains its
promotion convention even when the eventual argument is an integer.
The model now separates the two paths. The [header rule](../phase3/P3FinalHeaders.lean)
computes unresolved positions before substitution. See
[result classification](../../rust/src/semantics.rs#L427) and
[slot promotion](../../rust/src/purelower.rs#L357). The comparison programs
exercise labeled continue, break, return, fallthrough, shadow-free late reads,
both possible surviving rows and both static refusals. Source correspondence
for general layout, declaration resolution, real publication and the actual
child process remains open under `commands.valid` and `commands.run`.

## 9.4 Required work and reconstruction

1. [Schedules](proofs/StageOrder.lean). `dependency`, `agree` and `shared`
   assume a deterministic local equation for the same keyed computation,
   acyclic selected inputs and a unique entry per scheduled key. Induction
   on the first ledger's rank gives equality wherever both schedules have
   an answer. The second can contain unrelated work. `source_edge` derives
   precedence and uniqueness for a required dependency from the actual
   source `Scheduled` judgment. Compare [scheduling](../../rust/src/evaluationschedule.rs).
2. `log_preserved` erases only silent work and requires the same relative
   order of observable jobs. [Host](proofs/StageHost.lean) `required`
   reconstructs the exact ordered reads and effects for an accepted plan in
   one world. `coherent`, `merge` and `changed` reject contradictory responses
   and stale observed inputs. `failure` and `origin` keep the demand primary
   and a separate trap site related. These are abstract host effects, not
   permission for arbitrary I/O inside a pure function.
3. [Images](proofs/StageImage.lean). `payload`, `endpoint`, `separate`
   and `first_stays` use closed decoded graphs, valid reconstruction, disjoint
   increasing generation ranges and retention of older cells. They preserve
   bytes, field offsets, path endpoints and the first allocation's ticket.
   See [value reconstruction](../../rust/src/values.rs) and
   [input snapshots](../../rust/src/evaluationinputs.rs).

[Controls](proofs/StageChecks.lean) include a shared diamond in both
orders, premature and duplicate work, conflicting snapshots, reversed host
effects, stale pointers and reused generations. The compiler tests compare
forced and runtime answers, swap independent tasks and ordered operands,
mutate one of two reconstructed slices and check a required failure under
all policies. [Same-path replay](live9.py) changes one asset byte and restores
its timestamp, repeats it, and returns to the original bytes.
Proofs of the frontend graph, purity classification, local execution and
serialization still belong to `coverage.classified`, `coverage.agreement`
and `commands.valid`.

## 9.5 Specializations and callbacks

1. [Generic.instance_key and specialized](proofs/GenBinding.lean) preserve
   declaration occurrence, prefix lookups, independent binder order, every
   type projection and the resolved key. Omitted defaults read the declared
   expression in the prefix. Supplied values use a separate compatibility
   check. See [defaults](../../rust/src/defaults.rs) and
   [specialization](../../rust/src/specialization.rs).
2. [Generic.dispatch](proofs/GenCall.lean) derives the actual control path
   from target capture, any finite chain of entered forwarding headers,
   ordered arguments, the unique module lookup and selected returning body.
   It keeps the substitution in every parameter slot and does not read the
   target again. See [callback lowering](../../rust/src/purecallbacklower.rs).
3. [Generic.owned_pack and borrowed](proofs/GenPack.lean) compose two
   consecutive valid publications with matching inventories. Every nested
   reference stays at its result path with a whole owner, bytes and type
   order survive, and a loan forbids a non-read demand or write destination
   in a checked call. See [promotion](../../rust/src/purelower.rs).

[Controls](proofs/GenChecks.lean) include missing earlier parameters,
runtime captures, conflicting projections, missing and duplicated
specializations and invalid owner inventories. Compiler cases include
independent integer widths, runtime reassignment, aliases, dependent
result shapes, a rejected returned view and a staged callback.
Producing these bindings, tables, control runs and valid inventories from
arbitrary source remains under `coverage.grounded` and `commands.valid`.


## 9.6 Overloads and type queries

1. [Pick.priority and independent](proofs/PickOrder.lean) derive a
   permutation of the surviving headers from any two complete resolutions.
   The feature baseline and best set commute with reordering. The single
   winner satisfies applicability, substitution and clause checks and
   strictly outranks each different survivor. Native grades, the visible
   alternatives and the resolved layouts are inputs.
2. [Pick.tie, unsatisfied and at_use](proofs/PickReject.lean) turn distinct
   equal maxima or an entirely failing group into a specialization refusal
   at the original use. A missing required clause value prevents both
   selection and a justified refusal. See [ranking](../../rust/src/overload_policy.rs).
3. [Pick.static_only](proofs/PickQuery.lean) inverts the application rule.
   Every winning derivation gives the same result type. The query skips
   execution on any incoming state, with no effects, staging log or access.
   `surface` checks the result pack and independence from host evaluation.
   See [intrinsic types](../../rust/src/intrinsictypes.rs).

[Controls](proofs/PickChecks.lean) vary scores, order, constraints and
field names. Real calls use side effects, unrelated integer types,
a generic fallback and reversed declarations. Both bad groups require
the diagnostic at the call in both orders. Reconstructing complete
candidate data and producing the right diagnostic for every source
remain under `coverage.faults`, `coverage.agreement` and `commands.invalid`.


## 9.7 Cache reuse

1. [Memo.fresh](proofs/MemoKey.lean) compares logical inputs to the
   uncompressed task. Equal installation, ordered flags, target, layer,
   source, helper, mapping and resource inputs, and equal answers on the
   first adaptive read path, preserve the full computation. Unread
   resources need no agreement. See [key construction](../../rust/src/evaluationcachekey.rs).
2. [Accepted reads](proofs/MemoRead.lean) recover the actual published
   bytes, decoded key and dependency trace. Under packet provenance they
   preserve bytes, effects and mapped diagnostics. A decoding failure,
   displaced key or invalidated read gives the fresh path. See
   [record handling](../../rust/src/evaluationcache.rs).
3. `atomic` derives publication for arbitrary lists of chunks, even a
   decodable prefix. Restart leaves the old visible slot. `published`
   covers histories from a sound disk with admissible commits. It
   distinguishes no read from replay with a valid trace. See
   [bucket writer](../../rust/src/diskcache.rs).

[Controls](proofs/MemoChecks.lean) include lost effects and diagnostics
despite equal bytes. [Same-path observations](live9.py) also exercise
changed source, options and dependencies, partial and misplaced records,
abandoned writes and a now-invalid input. Logical input completeness,
concrete decoding and real publication under the host filesystem are
open under `link.services`, `commands.valid` and `commands.invalid`.
No assumption that equal digests establish packet provenance.


## 9.8 Transformations and typed locals

1. [Expr.cell and read_after_bound](proofs/ExprIndex.lean) compute the
   normalized location or checked stop on any live view after evaluating
   the bound. This uses the captured base even when index evaluation
   changes the contents. The existing `ThorIndex.compose` also propagates
   abrupt and divergent operands. See [index plan](../../rust/src/index_plan.rs).
2. [Expr.emitted](proofs/ExprRepeat.lean) proves the low-bit loop by
   induction on emitted slots, including skipped high chunks. `delivery`
   recovers the source bytes, byte limit and nominal type.
   [Expr.operand_order](proofs/ExprSource.lean) plugs it into the actual
   constant-expression clause for either order. The loop must have
   enough slots, including the full-width 128-bit case. This claim concerns
   the [doubling path](../../rust/src/repetition.rs), not the separate
   balanced concatenation used in unresolved generic signatures.
3. [Expr.declaration](proofs/ExprIndex.lean) uses the existing checked
   source/target file grammar and consumes a successful signed read in
   an integer local. All earlier effects and non-normal exits are
   preserved. `different` rules out a different accepted delivery for
   the same inputs, independently of filenames supplied in the record.

[Controls](proofs/ExprChecks.lean) cover first, last and outside positions,
reordered evaluation, mismatched output, too few bits, and size boundaries.
[Ordinary examples](cases9.py) include changed operands, Unicode bytes,
an observable bound and the unchanged emitted file. Arbitrary emission,
local contexts and frontend correctness remain open under `link.emitted`,
`commands.locals` and `commands.valid`.


## 9.9 Delivery and vet edits

1. [ExitTrace](proofs/ExitTrace.lean) locates the actual link, publish and
   spawn events in the same terminating prefix. [ExitHandoff](proofs/ExitHandoff.lean)
   uses the existing build/run checks and physical retention to relate
   those events to the terminal disk or child and its entire invocation.
   A finite sequence of parent cleanup steps ending in a relaying
   instruction preserves the observed child status. A child that never
   exits is not claimed to terminate. See [driver](../../rust/src/project.rs).
2. [ExitApply](proofs/ExitApply.lean) proves bytewise projection is
   idempotent, identifies untouched and changed sources on the retained
   disk and shows that even a different configuration cannot freshly write
   a subset of the same final targets. A new target is outside that result.
   Actual candidate stability and semantic preservation are separate
   obligations. See [vet corrections](../../rust/src/vet.rs).
3. Observation is indexed by executable, revision, boot inputs and
   attempt. A terminal log without this provenance cannot identify the
   invocation. `identifies`, `no_substitute`, `wrong_boot` and `missing`
   reject substituted evidence. A byte-identical log can recur in a new
   attempt. [Controls](proofs/ExitChecks.lean) include this case, changed
   output and status, a missing file, duplicate paths and changed edits.

[Native comparisons](live9.py) use a real exit code, a path with spaces,
a flag-looking child argument, a failed output and two directions of a
configuration change. The mapping of real executions, disk snapshots,
arguments, parent instructions and applied edits to these judgments is
still open under `link.returned`, `commands.build`, `commands.run`,
`commands.edits` and `live.consistent`.

## 9.10 Held-out panel

Frozen before measurement. [Control definitions](reserved9.py) and
predictions have plan fingerprint
`19dda1c2a09ba504e48e09ffd7632ed57e94e8a19c70f0a69391b291518f24fb`.
Each changed compiler must produce its specific predicted output and
exit code, cold and warm, with an isolated baseline for the same input.


Both histories gave each of the four predicted observations. Adding one
to the saved bound changed the two selected values from `12 3` to
`11 17`. Skipping the low bit removed one copy from the odd repetition
counts and left the zero counts alone. Reversing child arguments put
`--apply` before `two words`. Adding one to the reported status produced
24 instead of 23 without changing stdout. These are now regression
cases. The [earlier panel](mutations.md) has its own denominator.

## 9.10 Composition and limits

[Joint.compose](proofs/Joint.lean) links two derivations on one actual
argument. Read `Ready`, `Prepared` and `InputMatch` as its three premises.
`Joint.projections` recovers each of the nine conclusions and the link
between them. The quantifiers range over the model data below.

* [Call](proofs/JointCall.lean). Given the separate target and argument
  runs, forwarding path, successful lookup and entry, prove read permission
  on the argument heap from owner, path and extent evidence. The body
  premise requires this permission. Its return heap feeds the registered
  cleanup runs. The conclusion gives the saved arguments, slots, key,
  permission limits, return values and exact order of cleanup effects for
  the indirect expression. For any supplied ranking with this single
  winner, permuting candidates preserves the dispatch key.
* [Edit](proofs/JointEdit.lean). A staged plan has an accepted derivation
  and a particular trace. A sound disk contains a decoded packet whose
  dependencies occur in that trace. A batch of proposed changes touches
  none of those reads. After applying it, the trace still fits, the packet
  is reusable, and fresh evaluation agrees with the reply. With enough
  doubling slots, repeating the reply produces the source byte sequence.
  A second identical projection preserves the edited input and the hit.
  This part uses the same program and key. A dependency edit, new flags
  or a different source key needs a new check.
* [Join](proofs/Joint.lean). Assume a source argument decodes to the
  borrowed path and contains the reference repetition result. The
  specialized callee then has an actual local with that path whose bytes
  agree with the transformed fresh computation **after** editing. No
  equality about this local or the emitted recurrence is a premise.
* [Nonempty example](proofs/JointChecks.lean). A real model heap with a
  twice-projected view, callable value, one argument and two registrations
  combines with a file read, committed cache record and disjoint edit.
  The closed witness needs no caller-supplied type environment. Other
  declarations detect different bytes, incorrect cleanup order, tied
  ranking and a write to the dependency. The last change loses the cache
  hit and the expected fresh result. The ranking example uses concrete
  scoring inputs. `Joint.selection` connects the same function to
  `Selection.best` for an arbitrary frontend.

The linkage proves a specific cross-feature implication. It does not
derive call entry, body behavior, a complete candidate list, cache input
completeness, edit authorization or the source argument from raw text.
It does not establish arbitrary sequential composition. The separate
delivery and error lemmas retain their own premises. None of the 28
[production proofs](../phase3/production-inventory.json) can be removed.

## Accounting

| Part | General lemmas | Instance or control declarations | Extra cold/warm pairs |
| --- | ---: | ---: | ---: |
| 9.1 Ownership | 48 | 24 | See bounded campaign |
| 9.2 Order | 18 | 3 | 36 |
| 9.3 Cleanup | 19 | 6 | 46 |
| 9.4 Staging | 18 | 4 | 95 |
| 9.5 Calls | 11 | 4 | 49 |
| 9.6 Selection | 14 | 3 | 62 |
| 9.7 Reuse | 7 | 3 | 26 |
| 9.8 Transformations | 12 | 3 | 43 |
| 9.9 Delivery | 16 | 4 | 18 |
| 9.10 Composition | 5 | 8 | See held-out panel |
| **Total** | **168** | **62** | **375** |

The [proof inventory](selected.json) includes the 72 ownership declarations
once. General lemmas include supporting facts. A concrete declaration may
contain several checks or supporting facts about a fixture. Twenty
declarations depend on no axioms. The others use only Lean's standard
`propext`, `Classical.choice` or `Quot.sound`. Neither native execution
nor the [2,789 finite ownership comparisons](ownership.md) is counted as
a proof. The latter compare Lean computations with a separate enumeration.

The [additional comparisons](selected-runs.json) cover 49 distinct source
texts. Of 375 command pairs, 279 expect a match and 96 expect refusal at
the specified location. The 83 same-directory observations comprise 48
asset, 22 cache and 13 delivery or edit cases. These totals exclude the
[release campaign](release.json), including its 380 bounded pairs over
1,224 programs. Do not add these counts to the [coverage baseline](baseline.md)
or interpret them as a percentage of all programs.

## Reproduce

From the repository root on a configured development machine, use the
reviewed Lean toolchain, Odin and a freshly built Thor. The proof check
builds the required Phase 3 and Step 9 modules in a new directory and
reuses the content-checked Phase 2 import cache. The compiler replay
requires a fresh destination and includes the earlier extended run.

```sh
python3 -m verification.practical.selected check
python3 tools/build_compiler.py
D=$(mktemp -d)
python3 -u -m verification.practical.closure run "$D/evidence" --jobs 3
```

To check only the recorded inventories, run
`python3 -m verification.practical.closure recorded`. This compares the
pinned statements, hypotheses, dependencies, plan identities, sources and
observations. It cannot attest to execution. The independent replay is
needed for a changed compiler. An incomplete campaign cannot earn credit
through an archived success.

