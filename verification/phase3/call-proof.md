# Calls, callbacks and recursion

[Memory roadmap](memory-roadmap.md) · [Lean sources](../practical/calls/) · [Recorded statements](../practical/calls.json) · [Replay](../practical/call_proof.py)

## Result

At a checked call in the model, **every possible active target must
qualify at the actual entry**. Knowing that two callbacks have the same
type is insufficient. A target that only reads a slice header can accept
an expired backing under the established exception. If the other target
reads through an alias on just one path, the call fails the check.

[The running example](../practical/calls/CallExampleChecks.lean) has two
specializations of the same declaration, chosen before the callback is
copied. The original slot is then overwritten. Both alternatives are
reachable. For each, Lean derives a callee entry at every activation
serial, checks the body, and checks three caller continuations that
release, defer release or forward the result. The first specialization
passes its owned generation 2 back. The second copies to generation 3.
The resumed releases identify the correct object and generation in each
case. Removing a target, changing a substitution and retiring the input
each independently invalidate the check.

## Where the evidence comes from

1. [Selection](../practical/calls/CallTargets.lean) uses separate rules for
   evaluating one possible target and checking the alternatives. The
   checker is exact on known expressions built from literals, slots,
   choices and binding by value. Success on an active expression implies
   at least one possible value. A known nil requires a guard. The indirect
   instruction traps with the actual argument stack. A skipped call
   creates no edge. An opaque active value or missing slot gives no proof.
2. [Binding](../practical/calls/CallBinding.lean) starts from successful
   specialization, overload and argument rules. They recover the selected
   declaration, substitutions, erased inputs, values, constraints and
   parameter order. A copied procedure keeps the selected signature for
   dependent defaults. The [source link](../practical/calls/CallSource.lean)
   requires successful raw assembly and matches the independent choices
   against the written calls and catalog. The catalog requires one row
   per requested key. The caller's slot type is a separate premise.
3. [Entry](../practical/calls/CallJoin.lean) combines the matching caller
   site, signature, activation serial and the handles passed at this
   invocation. [Ledger.carried](../practical/calls/CallLedger.lean) reads
   the ordered places from the reached store and reconstructs prior debts
   from recorded binding events starting with an empty ledger. It follows
   each still outstanding name through relocation, the intervening call
   and every normal continuation, including a name lost to overwrite.
4. [Activation](../practical/calls/CallBody.lean) obtains the body
   predicate from the [Stage 3](cleanup-proof.md) check at the actual
   heap and inputs. [Scan.argument](../practical/calls/CallScan.lean)
   accepts a present, current input or requires an inspected body whose
   **every** attempted operation avoids that backing. Branch coverage
   comes from the machine's choice theorem. An exhausted bound, unknown
   operation or missing branch gives no successful certificate.
5. [Dispatch](../practical/calls/CallDispatch.lean) checks the argument
   and result representations and checks every selected continuation.
   A trap ends a prefix. A normal result requires a restored caller
   frame and a checked publication. Each reachable returned reference
   incurs a debt at a distinct destination on the resumed heap. The
   [continuation](../practical/calls/CallResume.lean) must also account
   for prior caller debts. An allocation ban checks both listed effects
   and generation changes on attempted steps.
6. [Contracts](../practical/calls/CallContracts.lean) look up each
   declared summary independently of the recorded history. Target,
   call site, activation, starting heap and any conditional outcome
   must agree. Replay checks connected, legal operations and identified
   routes before deriving agreement and payment. For an execution claim,
   use two adjoining recorded segments from that execution. Checking
   an isolated history cannot establish its provenance or completeness.
7. [Recursive groups](../practical/calls/CallStack.lean) must justify
   every local move. On a push the child must meet its entry condition.
   On a pop every possible poststate must reestablish the caller's
   invariant. Induction covers every finite prefix, including executions
   with no eventual return. The [finite checker](../practical/calls/CallTable.lean)
   tests the requested root and input, closure, all moves and actual
   return rows independently of the search for a stable table. A cycle
   of guesses, absent successor or work limit yields no certificate.
   [Cycle](../practical/calls/CallCycle.lean) instantiates the rule on a
   concrete changing heap. Passing an owner revokes old views. Every
   normal root exit consumes that owner. This gives no termination claim.
8. [Batch](../practical/calls/CallBatch.lean) checks each callback on
   the preceding publication heap and proves that any completed prefix
   can be drained exactly once in any order. [Pool](../practical/calls/CallPool.lean)
   uses an immutable registration per job and one read-only input.
   Submission and completion agree on job, allocation generation,
   argument, selected callback and slot. Independent range reservations,
   wait tokens and inline fallback have [separate rules](../practical/calls/CallWorkers.lean).

## Boundaries for later stages

* The model starts with resolved expressions, choice coverage, slots,
  layouts, caller histories and helper effects. A caller prefix must
  itself be justified. Stage 5 still needs to derive these inputs and
  their coverage from acceptance of a whole function. A catalog check
  at one input cannot stand in for validating a different invocation.
* The concrete dispatch adapter handles byte-slice arguments and
  Boolean or owned byte-slice outputs, including multiple results.
  Other aggregates, erased representations and borrowed contract
  outputs require their own representation or frame evidence. The
  general header and path lemmas alone cannot validate those adapters.
* Recursive closure is relative to the supplied local transitions and
  legality predicate. The ticket protocol and alternating handlers are
  concrete instances. Arbitrary recursive Thor bodies still need a
  connection to those transitions. The finite checker can decline a
  safe program. No production search limit changed.
* Map, reduce, membership, formatting and sorting use the indicated
  helper and continuation premises. The proofs assume the correct
  choice of helper at each use and a permutation for shallow sorting.
  They do not establish the complete implementation of a library or
  the native scheduler. Worker result publication is serialized in the
  model. General shared mutation and external code remain outside it.
* These results leave the wider language inventory, vet verdict theorem
  and shipped Rust correspondence open. There is no new production
  assumption, compiler check or runtime cost.

## Replay

Run `python3 -m verification.practical.call_proof recorded` to check
the saved types, dependencies, module fingerprints, controls and
inventory. Run `python3 -m verification.practical.call_proof check` for
a rebuild. The release proof tier runs the same kernel replay after
the earlier proofs using their fresh imports. The 24 modules contain
101 theorem declarations, including 15 control theorems, and 24 labeled
guard groups. The permitted Lean dependencies are `propext`,
`Classical.choice` and `Quot.sound`.

The independent Python calculation checks the entire ordered output
from Lean, including the identifying inputs and expected refusals. A
refusal here includes missing information as well as invalid inputs.

| Family | Accepted | Refused | Cases |
| --- | ---: | ---: | ---: |
| Target choice, nil, copies and rebinds | 312 | 200 | 512 |
| Return, explicit and deferred release, read and omission | 38 | 218 | 256 |
| Current, retired and reissued inputs across callbacks | 11 | 53 | 64 |
| Recursive rows, delegation and bad continuations | 1 | 127 | 128 |
| Independent worker intervals | 286 | 1,010 | 1,296 |
| **Total** | **648** | **1,608** | **2,256** |

## Stage 4 handoffs

The [inventory](memory-inventory.md) labels each item by its original audit classification. All references use the namespace `Practical.Calls`. The scope column states what each connection requires.

| Item | Class | Lean statements | Control | Scope |
| --- | --- | --- | --- | --- |
| `names-scope/interaction` | P4 | `Binding.placed SourceLink.frozen Join.enters` | `Example.entries` | Given ordered arguments and a typed slot, each local uses its formal binder, the selected substitution and this activation serial. A later rebind leaves the copy alone. |
| `binding-slice/extent` | P4 | `Rules.borrowed Scan.argument Dispatch.access` | `Boundary.header` | A current, present root and a chain of projections preserve backing and deny release. Check each passed handle against its own entry. |
| `expr-membership/interaction` | P4 | `Graph.effects Dispatch.access Rules.uncharged` | `Boundary.effects` | For a comparator called after materialization, use that entry heap and the reached effect graph. An allocation ban also requires the dynamic check. |
| `expr-constraint/interaction` | P4 | `Binding.captured Binding.substitution` | `Boundary.dependentType` | Given successful condition selection and copies, recover the allowed lowest rank, checked signature and substitutions. The type witness performs no call. |
| `format-helpers/interaction` | P4 | `Rules.formatted Rules.uncharged` | `Jobs.helper` | A selected helper needs a listed effect. Given owned formatted bytes at a delivery link, publication preserves those bytes and checks the continuation. |
| `call-default/extent` | P4 | `Binding.omitted Binding.placed` | `Boundary.defaultProvider` | Direct omission needs an allowed provider and preserves its copy. Evaluate written terms before placing arguments and supplied extras. |
| `call-default/interaction` | D4 | `Binding.captured Targets.every` | `Example.missing` | Both typed copies keep the selected overload. Enumerate choices in a forwarded default before dispatch. |
| `call-type/interaction` | P4 | `SourceLink.generic Graph.unique` | `Example.missing` | A resolved instance and an active choice require the same full key and a unique row in the requested family. |
| `call-query/extent` | P4 | `Binding.captured Binding.nested` | `Boundary.dependentType` | A successful query of the captured signature supplies its dependent type using only bindings and types. |
| `call-query/interaction` | P4 | `Binding.nested` | `Boundary.nestedQuery` | Under slice and array constructors the index still selects the supplied declaration after any prior bindings. There is no invocation. |
| `fn-input/interaction` | P4 | `Join.enters Activation.valid Scan.argument` | `Boundary.indirect` | Check every zipped input of each selected invocation, including aliases and the branch that traps. Inspect all paths for a header-only exception. |
| `fn-result/interaction` | P4 | `Dispatch.resultShape Dispatch.transfer Resume.imported Resume.remaining` | `Example.observed` | A normal return must fit the signature. Every published path acquires a debt in the actual continuation. A copy uses the published generation. |
| `fn-callback/extent` | D4 | `Targets.every Targets.sufficient Targets.inhabited SourceLink.source` | `Example.reaches` | For the expression language, check exactly the known possibilities against assembled calls and the independent catalog. Unknown active choices fail. |
| `fn-callback/interaction` | P4 | `Join.enters Binding.nilGuard Dispatch.access` | `Example.bypass` | An active choice needs a compatible slot and checked activation. A known nil requires a guard and traps at the indirect instruction. |
| `fn-specialize/extent` | P4 | `Binding.substitution Graph.selection SourceLink.generic` | `Example.entries` | Successful raw instantiation supplies the erased, type and value bindings. Match the complete key before using an activation. |
| `fn-specialize/interaction` | D4 | `Stack.invariant Stack.returns Table.safe Cycle.inductiveStep` | `Recursive.reject` | Given body transitions and an initial row, require closure for every group member and resume outcome. A stable guess alone is insufficient. |
| `contract-check/extent` | P4 | `Contracts.holds Contracts.recorded` | `ContractChecks.accepted` | Use adjacent segments with identified routes, checked flat clauses and fully settled debt to derive body and continuation agreement. |
| `contract-check/interaction` | P4 | `Contracts.actual Join.agreement` | `Boundary.secondContract` | For indirect calls, require a separately checked history for every selected key as well as typed dispatch. |
| `contract-read/interaction` | P4 | `Contracts.recorded Rules.borrowed` | `ContractChecks.loans` | Identify each input route in a connected history. Read authority does not grant writes or ownership to a projection. |
| `contract-write/interaction` | P4 | `Contracts.holds Contracts.recorded` | `ContractChecks.loans` | Check live write permission and preservation on the supplied argument and history, including later accesses. |
| `contract-exclusive/interaction` | P4 | `Contracts.holds Work.apart` | `ContractChecks.loans` | Check exclusion among all represented arguments. Overlapping independent worker accesses must both be reads. |
| `contract-take/interaction` | P4 | `Contracts.holds Cycle.successor Cycle.noOldAlias Cycle.consumed` | `Boundary.renewal` | Honor the observed guard in a checked frame. In the recursive ticket protocol each transfer invalidates old aliases and final return consumes the ticket. |
| `contract-return-view/interaction` | P4 | `Contracts.holds Rules.borrowed` | `ContractChecks.provenance` | Given actual output paths and the continuation, check lineage, epoch, nonownership and retention through the last read. |
| `contract-return-owned/interaction` | P4 | `Dispatch.transfer Batch.append Contracts.recorded` | `ContractChecks.ownership` | Check fresh deliveries against earlier generations. Check taken returns against guarded frame ownership and subsequent payment. |
| `contract-guard/extent` | P4 | `Contracts.recorded Contracts.actual` | `ContractChecks.staleGuard` | Match the supplied observation including result, polarity and revision. The call, serial and result lifetime must agree. |
| `contract-worker/extent` | P4 | `Work.preserved Work.prefixSafe Work.joined Work.drain` | `Jobs.waits` | With limits in backing coordinates, every accepted prefix preserves independence. A drained run contains the matching waits. |
| `attr-no-alloc/extent` | P4 | `Graph.noAlloc Rules.uncharged` | `Jobs.helper` | For an accepted effect graph, each listed selected edge preserves the allocation ban, including through cycles. |
| `attr-no-alloc/interaction` | P4 | `Dispatch.access Scan.generation` | `Boundary.effects` | Check attempted steps against the actual generation supply, even when the effect list omits an allocation. |
| `basic-map/extent` | P4 | `Batch.observed Batch.accumulated Batch.drain` | `Jobs.prefixDrain` | From a fresh heap, each completed callback contributes distinct owners. Any prefix can be drained once after refusal. |
| `basic-pmap/extent` | P4 | `Pool.completion Pool.settled Work.fallback Work.waitForLane` | `Jobs.correlation` | For a fixed registry of independent read jobs, bind completion to the reserved argument, target and slot. Check joins including inline fallback. |
| `basic-sort/interaction` | P4 | `Batch.drain Rules.uncharged Dispatch.access` | `Jobs.slots` | A shallow permutation of completed owners preserves one release each. Apply comparator checks at the actual entry with its effect policy. |
| `basic-reduce/interaction` | P4 | `Dispatch.access Dispatch.transfer Ledger.exactEntry Ledger.carried` | `Boundary.derived` | Recover arguments and earlier ownership from the caller's prefix. Each helper checks all attempts and carries unpaid obligations to normal exits. |
| `emit-private/extent` | P4 | `SourceLink.source Binding.omitted SourceLink.frozen` | `Boundary.defaultProvider` | A lifted helper needs its allowed capture and an entry in both assembled and checked call rows. |
| `emit-private/interaction` | P4 | `Binding.captured Rules.formatted Dispatch.transfer` | `Boundary.resultShape` | Check copied target, actual effects and returned representation of generated helpers under the same call rules. |
