# Phase 3 verification workbench

[Plan](../../docs/validation/translation-phase3.md) ·
[Checkpoint](../../docs/validation/translation-progress.md) ·
[Reviewed proof templates](../part_c/README.md)

**Current plan.** [Nine steps](practical-roadmap.md) · [Conditional Step B and open proofs](conditional-step-b.md) · [Coverage](../practical/baseline.md) · [Progress](step-b-progress.md)

Lean checks the implication from the obligations to the user guarantee
with the same fixed external meanings. The observer, 28 proofs and actual
binding to the host, Rust and Odin remain open. Conditional Step B
does not confer production approval.

[Five-stage compiler checks](../practical/disagreements.md) record the original
disagreements, current answers and outstanding vet limits. The repairs below
refer to the tested Mac compiler. The Lean source reader has separate coverage.

**Background.** [B9.4c](b9-environment.md#b94c-integrated-statement-and-audit)
combines [deployment](P3Deployment.lean), [Rust](P3RustOperations.lean)
and [Odin](P3OdinOperations.lean) in the [joint statement](P3FinalStatement.lean).
The [declaration](production-theorem.lean.in) requires a single observer
across four Cargo recipes. The [inventory](production-inventory.json)
keeps the observer and 28 proof slots separate from the missing
independent definition of the external language and deployment rules.
The [signature check](production-signature.lean.in) elaborates the draft
locally. The [completion audit](b-completion-audit.md) adds a separate
obligation to show delivery of the executable and vet edits on the physical
disk at command exit. The proof-only handoff and release remain blocked.

[B8](b8-audit.md) follows the [B7 compiler repairs](compiler-repairs.md)
with checks of the external assumptions, slice permissions, operators,
overload queries and standalone SDK dependencies. The production proof
remains open. Earlier reports of recursive layout and type query issues
still require separate review.

The [inner statement](P3FinalShipped.lean) is `Shipped i` for one
installation. [B9.1](P3FinalEnvironment.lean) derives that installation
from the external environment. The [worksheet](step-b-progress.md)
lists the six source coverage and eleven command obligations that remain
to be proved. Its placeholders never enter the audited Lean imports.
The [B5 audit](claim-audit.md) identifies source rules and compiler
behavior that must change before these proofs can close.

## Reproduce

Use the reviewed toolchain from the checkout root. No network or Windows
host is needed.

```sh
python3 verification/phase3/check.py --goals
python3 verification/phase3/check.py --production-inventory
python3 verification/phase3/check.py --claim-worksheet
python3 verification/phase3/check.py --ordinary-worksheet
python3 verification/phase3/handoff.py --status
python3 -m verification.phase3.definition_audit
python3 verification/phase3/handoff.py
python3 verification/phase3/check.py
python3 -m unittest verification.phase3.test_workbench verification.phase3.test_definition_audit verification.phase3.test_pilot verification.phase3.test_b8
python3 -m verification.phase3.dependencies
python3 verification/phase3/standalone.py
python3 -m verification.phase3.standalone_sdk
python3 -m verification.phase3.import_paths
python3 -m verification.phase3.permissions
python3 -m verification.phase3.operator_diagnostics
python3 -m verification.phase3.metadata_edit
```

The last six commands are independent compatibility checks. The first
three invoke Odin directly on the generated output. The next two check
permission and operator diagnostics without executing the disputed code.
The last compares program output before and after an edit. See the
[B8 results](b8-audit.md) for the scope of these checks. Use
`check.py --fresh` to rebuild the reviewed imports too.
`check.py --require-complete` refuses production approval.
Build intermediates live in temporary directories. The reviewed dependency
cache is shared with Phase 2. None of the generated Lean modules is used by
the Thor executable.

## Ordinary commands as a separate proof target

The [command duties](P3Services.lean) can be proved for one invocation
at a time. Each concerns a particular physical request and fair attempt.
A successful build has to publish the right executable. A run has to
start the right image with the original inputs and obey the child
status rules. Vet has to deliver a sound report that matches the
analysis. All three require the checked Odin result on valid inputs,
the ordered original causes on invalid inputs and no user source writes.

Use `check.py --ordinary-worksheet` in this directory to print the six
[proof fields](P3ExtensionFields.lean) for those commands. The checked
version rehearses each field without admissions. The draft needs a fixed,
independently reviewed `Provision.Process.Station`. It takes no compiler reconstruction
or missing source definition as an argument. This is an alternative
route to part of the outer theorem. The existing 77-field worksheet
remains available for the five-pass proof.

Both worksheets derive the [process interface](P3ProcessHost.lean)
from one [installation](P3Station.lean). It contains the deployment,
an external Odin reader, a compiler process service and the transitions
that interpret the pinned binary. A kernel supplies transitions, never a whole child observation
or a relation declaring which outcomes the parent forwards. The
[process laws](P3Process.lean) recover finite runs, silent divergence
and productive output from the loaded bytes. After a spawn only the
waiting state for that exact child can resume. It receives an exit,
abnormal termination or continued execution. An internal fault, a
second external action in the silent wait or a swallowed status cannot
establish the required forward. This is a model of the external
instruction interface. An implementation must still justify its
interpretation of each instruction and observable action.

The [compiler interface](P3Station.lean) takes executable bytes, platform,
attempt number, working directory, arguments and the selected files.
The ordinary model and isolated sender share this service. A request
requires a snapshot and consumes an invocation number even on failure.
Only the compiler transition can record an invocation or a linked image.
The [response proof](P3StationProofs.lean) identifies the exact capture
for an identical request. The [origin proof](P3StationOrigin.lean)
recovers a successful build response in the same execution as the
published or executed image, given the ordinary command duties.
[Controls](P3StationCases.lean) include failed or incomplete calls
with a leftover file, a changed executable, duplicate tools, stale
snapshots and attempts to insert a link event without a compiler call.
This leaves the contents of the external service and correspondence
with actual Rust execution to be justified. The model does not equate
different requests just because both commands succeeded.

The [launch invariant](P3StationHistory.lean) keeps the selected tree
and invocation count synchronized with the log through abandonment,
cache reads, diagnostics and retries. A [cut at a given position](P3StationCut.lean)
and [two adjacent steps](P3StationReplay.lean) recover the actual reply
in a terminating modeled process, even on a failing command. The
[ledger](P3StationLedger.lean) checks every isolated response against
its own retry, repair or acceptance reason. The [comparison](P3StationRoutes.lean)
transfers that response to an identical request at the same position.
Different paths or different numbers of retries still require the
semantic comparison. [Examples](P3HistoryCases.lean) distinguish a
repeated command over modified bytes from a stale second attempt.

[Analysis events](P3ProcessVet.lean) record queue decisions, reasons
and cleanup categories separately from the displayed fields. A discard
closes one analysis. A later print must use a new one. [Provenance](P3ProcessOrigin.lean)
splits the actual execution at that print, carrying both the initial
state of the compiled image and the suffix up to the original terminal
log. The [three command consequences](P3ProcessDelivery.lean) use
only the primary duties. [Negative controls](P3ProcessCases.lean)
include a parent reporting zero after exit 7 and a display that counts
a cleanup budget stop as a possible leak.

Both worksheets now require [an independent installation](P3Provision.lean)
with at least one supported 64-bit host. The catalog sees the platform,
tool table, SDK and environment before seeing a project. For a bare
request it must support the default Odin at that site. Additional
collection roots are declared in their original order. The supplied
tool table records how command spellings resolve, including PATH lookup.
The selected spelling must identify one nonempty sequence of bytes.
Failure to resolve the tool cannot count as a diagnostic from Odin.

[Two raw files](P3InstallInputs.lean) force all six obligations to apply
even if the installation has never successfully built Thor. The
[activation proof](P3InstallDelivery.lean) derives a real compiler image
and terminal observations from the six duties for every past cache
history and every finite scheduling prefix extended fairly. The
[negative controls](P3ProvisionCases.lean) show how an empty installation
used to satisfy the ordinary claim and why a missing compiler now
contradicts it.

[Dispatch](P3Invoke.lean) checks the selected Odin executable at every
observed invocation, including retries and cache continuations. A
mismatch fails the observation. It cannot produce a source rejection.
[Erasure](P3HostTrace.lean) proves that the six duties imply the
ordinary guarantee on the original host, including command status,
published images, child completion and source writes. For vet the last
native check and report belong to the same process. These results are
conditional on the independent host model. Binding Rust execution to
the observed events and justifying the SDK, catalog and Odin semantics
remain open.

[The extended split](P3ExtensionFields.lean) uses agreement on the **whole** decision
across every completion of the missing source rules. A common verdict
or a few identical executions would be insufficient. Lean proves that
the following three claims jointly imply the original theorem, and that
the original theorem implies all three.

1. `Settled` covers ordinary requests whose source decisions are fixed.
2. `Remaining` requires ordinary duties where unfinished rules still
   affect the result, after those rules have been specified.
3. `Rest` retains the general translation, error, editing and example
   obligations. These overlap the first two where an input also requires
   a translation result.

### Source interpretation

The [active specification goal](source-progress.md) starts at abstract
constructs and uses the existing semantic relations. The reader and
command checks described below are deferred. Extending their executable
coverage is outside the current estimate.

Start at [the original request](P3GeneralSourceInput.lean). Keep the
parsed tree and original file together. [Package lookup](P3GeneralSourceCatalog.lean)
and the [local path](P3GeneralSourcePath.lean) select declaration sites.
The same [structural fold](P3GeneralSourceStructure.lean) reads
[constants](P3GeneralSourceConstants.lean), [types](P3GeneralSourceTypes.lean)
and [call operands](P3GeneralSourceOperands.lean). Expand an alias in
its defining scope. Only a successful lookup with no declared binding
can fall through to a predeclared name.

[Commands.read](P3GeneralSourceCommands.lean) starts at the original
input and exposes the determined options and assessment. Its finite,
infinite and missing cases follow the staged job semantics. A ready
machine determines the ABI and the allowed execution and memory
observations shared across commands. [Examples](P3GeneralSourceCommandCases.lean)
exercise delivery, rejection and incomplete requests.

[The coverage test](P3GeneralSourceAudit.lean) quantifies over
alternative completions of the source rule. For a fixed depth of
argument selection they agree exactly when the request never reaches
a missing case. [ArgumentDepth.covered](P3GeneralSourceArgumentDepth.lean)
allows this depth to depend on the input. A single finite derivation
independent of those completions suffices. The test follows imports and actual job replies. A failed
job that ends the request and a job that never finishes both leave their
continuations unreachable. [The controls](P3GeneralSourceAuditCases.lean)
include an admitted object build which needs distinct entry rules.
Semantic fidelity and runtime coverage require separate review.

[Deadlines](P3GeneralSourceDeadline.lean) parse decimal seconds
through binary64 and round a positive duration to at least a nanosecond.
A zero setting uses the unbounded host rule. For a positive limit,
`Platform.budget (Deadline.slot ordinal ns)` fixes how many transitions
of that execution have been serviced when polling first observes
completion or reaches the deadline. Ordinals start at zero in demand
order. The [poll condition](P3GeneralSourceTiming.lean) describes the
required link to external observations. It never equates a time unit
with a transition. A timeout terminates compilation at its own request.
A shorter trial bound can leave a result unknown, but cannot turn it
into a timeout. [Checks](P3GeneralSourceTimingCases.lean) cover two
independent deadlines, early failure, recursive work and suppressed
requests. Relating real host service and cache hits to these records
remains a production obligation.

An import has two identities. The path as written supplies its default
qualifier. The resolved package supplies the original declaration, so a
qualified use and a selection share a mutable slot. [Opening checks](P3GeneralSourceOpenings.lean)
use the same static answers and active export table as successful lookup.
Only a complete interface can justify rejecting an absent selection.
[File lookup](P3GeneralSourceReview.lean) preserves each exposed binding
through the other imports and sibling files. A [definite conflict](P3GeneralSourceCompiled.lean)
reaches the command result before executing a host initializer.
During static selection [the catalog](P3GeneralCatalog.lean) first uses
the whole scope. On failure it can try the requested spelling alone,
keeping every competing declaration of that name, including reserved
names. A qualified member also needs a unique active provider entry.
A successful whole scope stays unchanged for every requested name.
Final acceptance still requires the whole scope of each file.

The [controls](P3GeneralSourceImportCases.lean) use source files on the
modeled filesystem. The small installed and rebound `thor:basic` packages
exercise resolution and execution of available bodies. They do not cover
every runtime export. Mixed qualifier and member collisions, unresolved
static guards and partial wildcard interfaces still require care.

[Package conditions](P3GeneralSourceWhen.lean) need an earlier
derivation whose bindings survive completed lookup. [Local conditions](P3GeneralSourceLocal.lean)
use the collection and statement scopes in turn. An unresolved guard
cannot select the other branch. An unreachable inner guard needs no answer.

[Zipped views](P3GeneralSourceColumns.lean) use the same lookup and
alias expansion as other declarations. Only a reference that resolves
to `soa_zip` has this meaning. Evaluate each argument once in source
order. Bind labels or positional names to those values, take the minimum
element count and borrow that prefix from each backing. Indexing a field
of the view borrows that column. Indexing a row and selecting a field
directly reaches the same place. Copying the row or binding it in a
[loop](P3GeneralSourceArrayIteration.lean) reads its elements at that
point. The [source controls](P3GeneralSourceColumnCases.lean) use the
shared command model. This fragment handles inferred rows of inline
elements. Explicit row declarations, reference iteration, general
storage of the whole view and promoted fields remain open.

[Assembly](P3GeneralSourceAssembly.lean) proves that positioned forms
with defined local equations have exactly the same domain as the
dictionary-based specification. [Direct calls](P3GeneralSourceDirect.lean)
use one operand per written expression, including expressions delivering
several results. Convert scalar defaults in the declaration's environment
and [fill only omitted positions](P3GeneralSourceDefaults.lean).
[Linking](P3GeneralSourceLink.lean) checks the complete
header at the chosen key. The [activation rule](P3GeneralSourceCalls.lean)
applies to every matched argument list.

[Type-only calls](P3GeneralSourceProbes.lean) use the same
[argument routing](P3GeneralSourceRouting.lean) as direct calls, including
named arguments, multi-result packs and default placement. A query
requires a checked call. Its [result shape](P3GeneralApplication.lean)
depends only on the selected outputs. A callback type keeps nested
[parameter and result names](P3GeneralSourceFields.lean) separately from
signature equality. A name can therefore survive a returned callback
without changing which procedure values have compatible types.
[Source checks](P3GeneralSourceProbeCases.lean) follow aliases through
their declarations. [Request checks](P3GeneralSourceProbeRunCases.lean)
observe the enclosing graph and host jobs. A type position adds neither
execution nor cleanup. Only the installed type-query service is projected
out of the physical files here. Ordinary providers still need their bodies.

A [local type annotation](P3GeneralSourceBindings.lean) can use
ordinary expression placement for a query whose arguments need more
than a signature lookup. Keep each such call as a type-only occurrence.
[Reference checks](P3GeneralSourceObligations.lean) still see the names,
and [permission checks](P3GeneralSourceViewAccess.lean) still see the
conversions. [Executable uses](P3GeneralSourceBodies.lean) exclude it.
[Erasure laws and controls](P3GeneralSourceExaminedCases.lean) compare
the surrounding scope with and without these occurrences.

For an [indexed callback query](P3GeneralSourceIndexedQueryCases.lean),
use the table's declared element interface. The initializer still has
to supply a compatible procedure. Its labels do not replace those of
the table. The index must have integer type and any known fixed bound
applies under the file's indexing policy. Preserve static references
through the initializer, selector and arguments without introducing
a call. A failure to check an actual cannot fall back to the output
type of a known declaration.

[One formed call](P3GeneralSourceFormation.lean) determines the
provider, any required instance, and the output pack. The
[provider law](P3GeneralSourceQueryReading.lean) connects that pack
to the type returned by the query. A fixed array expanded with
`**` contributes one position per element. A record contributes
its fields in declaration order. A multi-result call contributes
its outputs directly. A zero-length array expanded by `**` occupies
one written position and supplies no arguments. A void call cannot
be used in its place. [Restoring positions](P3GeneralSourceRest.lean)
preserves the ordered list of occupied parameters.
[Controls](P3GeneralSourceExpansionQueryCases.lean)
also distinguish those forms from a slice with a runtime length.

[Table parameters](P3GeneralSourceTableParameterCases.lean) carry
the same element interface into subsequent parameters, result types
and body annotations. Indexing gives the selected slot its own use
site. Array parameter signatures work independently of runtime storage
for a by-value table. [Anonymous procedures](P3GeneralSourceLiteralCases.lean)
provide a body to check at the literal's physical location without
adding a name to the enclosing module. Every active literal admitted
by this rule has a [reviewed body](P3GeneralSourceReview.lean), including
those used only in types. The parser-only wrapper around a comprehension
inherits the enclosing bindings and introduces no procedure. A scalar return conflict points to the
offending operand when the return positions are known. A lexical
dependency on an enclosing local that needs capture analysis stays
open, as do literals needing a separate local static selection.

A [directive in a query](P3GeneralSourceQueryDirectiveCases.lean)
does not turn the enclosing type into a request for a value. Check a
forced operand as a direct call with one output and static inputs.
Retain the selected body for checking. A marker around the entire
argument of the intrinsic cannot stand in for the required call.
The [query laws](P3GeneralSourceQueryReading.lean) preserve both the
selected result list and the list of written host requests.

For multiple results, the type is an anonymous struct. The ordered
labels and types determine its identity. [Record layout](P3GeneralSourceMembers.lean)
uses the same offsets and alignment as a declared record. A brace
literal can obtain this type from its destination. Field initializers
remain in written order. Storage of a pointer-bearing anonymous record
is still open. A callback type can describe all its results without
requiring a slot that can execute such a callback.

[Header formation](P3GeneralSourceFormation.lean) passes a lexical
environment down the type tree. Each group sees the completed groups
to its left. Its own names enter together after its type and default.
Nested procedure types keep outer constants and type witnesses, and
start their own parameter list. An [alias](P3GeneralSourceLocal.lean)
uses the enclosing environment at block entry plus that block's
constants. Its type does not change when a use is moved across an
ordinary variable declaration. [Controls](P3GeneralSourceHeaderCases.lean)
distinguish that rule from inline annotations, where the current
variable bindings are available.

A procedure group holds declaration identities until a call supplies
its arguments. [Selection](P3GeneralSourceProbes.lean) places arguments
by label and width before comparing concrete members. An exact type
match costs zero. Representable scalar literals use squared conversion
distances from Odin `8169255`. Add one per omitted default. For each
value routed into a variadic bundle add its distance plus one. This
can apply to only part of a multiple return. A spread incurs the
surcharge once. A slice passed by label has no surcharge. An empty
rest costs 602. Require a unique minimum. See the
[variadic examples](P3GeneralSourceVariadicGroupCases.lean).

[Scalar conversions](P3GeneralSourceConstants.lean) use the type
selected by name lookup. A source constant must fit that type.
The [runtime operand](P3GeneralSourceOperands.lean) is evaluated
once and converted at that site. A type query sees the converted
type without executing the operand. The [conversion cases](P3GeneralSourceScalarConversionCases.lean)
distinguish both rules from shadowing a built-in name with a procedure.

A competing declaration can fail at a single port, have a checked
cost or need a conversion that remains open. In the last case a lower
bound on its cost can rule it out only if a checked member costs
strictly less. `Family.dominated` checks this strict inequality for
every pending alternative after selection. It does not prove the
native distances. In particular a change of callback permission need
not change the native type. Do not infer a penalty from that change.
A contextually constructed big number may fit a known parameter
without having a known cost in an overload group.

[Typed group controls](P3GeneralSourceGroupPortCases.lean) exercise
nominal and structural identities, aliases, callbacks, named placement,
multiple supplied results, ambiguity and alternatives with an unknown
cost. The [ordinary compiler](#open-compiler-bug--queries-on-overloaded-calls)
still rejects some queries on calls it can otherwise type and run.

A [group with templates](P3GeneralSourceMixedGroupCases.lean) retains
the defining site of each member. Place its arguments before applying
the [ordered substitution](P3GeneralSourceOrdered.lean). A missing
required argument, a false `where`, an impossible projection or a
proven type conflict rules a member out. A missing derivation leaves
the comparison open. For example, an integer cannot supply a slice
element type. A declaration with a missing layout may still supply
one. [Projection failure](P3GeneralSourceTypePatterns.lean) is proved
independent of layout when this exclusion applies.

For the [supported erased parameters](P3GeneralSourcePatternGroupCases.lean),
form one placement plan for overload comparison and entry. A plain
type argument costs one point. A constant callback needs a matching
provider. Erase each such argument as a whole and renumber later
inputs, including the rest position. Compare the remaining operands
and defaults by the usual rule. An ordinary inferred instance loses
two native points. A generated signature with a constant value input
gains two. `scoreOrder` proves that the nonnegative costs preserve
this comparison. A `where` clause alone does not change the preference.
Retrieve the winner by declaration identity. Only that member supplies
a body obligation, even in a type query.

For [specialized inputs](P3GeneralSourceSpecializedGroupCases.lean),
bind the whole type before its components. In `x:$S/[]$E`, `S` retains
the identity of a distinct slice. Follow its representation to obtain
`E`. An element that is itself distinct keeps its identity. Resolve
the substituted constraint in the defining scope and compare the
entire shape, including fixed lengths. Compare outer base types for
typed arguments and projected components. For an untyped argument
match its default type directly against the written constraint. Thus
`1` can match `$S/int` but fails `$S/Id` when `Id::distinct int`.
`int(1)` matches both. The [constant rules](P3GeneralSourceConstants.lean)
preserve that distinction through named constants and string literals.
Native comparisons and logical negation produce untyped Booleans.
For a runtime predicate retain the original argument and its effects.
Only a folded constant can supply a value. A conversion such as
`bool(i)` is typed, even when implemented as a comparison with zero.

A known mismatch excludes a candidate. An unresolved layout leaves
the comparison open.
`missingUnderSound` allows additional layouts to be supplied later
while preserving the earlier ones. `binderRefused` rules out a scheme
when an input redeclares a binder or a result attempts to introduce a
new type parameter. Only a specialization on a parameter's outer type
changes the inference penalty from two points to one. The shared
parser still needs parenthesized types and explicit `typeid/…` forms.
Target features, mixed groups passed as callbacks and general
conversions remain open.

For [constant value parameters](P3GeneralSourceValueParameterCases.lean),
`$N:int` binds a typed integer and `$N:$T` first infers `T`. Use the
same declaration-site value in dependent array lengths, constraints,
queries and the body. Count its conversion cost in overload selection.
Remove its runtime slot only after placement and keep its typed image
in the [specialization key](P3GeneralSourceSpecialize.lean). The
[round-trip rule](P3GeneralSourceRouting.lean) checks scalar contents
including the exact bytes of strings. A read of a runtime slot cannot
supply this evidence. A call awaiting staging may yet supply it.
`Scheme.unsettled` prevents picking a competing overload from a result
type alone. File constants with completed host work already compose.
The [argument continuation](P3GeneralSourceArgumentStage.lean) resumes
selection with completed scalar operands in written order. It uses the
existing job queue, substitution evidence and checked placement. A
retained runtime operand still needs its slot. A constant keeps its
source references even when placement erases its slot.
[Resuming a pending call](P3GeneralSourceArgumentFocus.lean)
carries prior operand and statement work through the same scheduler.
Keep the lexical bindings and branch guards. Index a decision by caller
specialization and original call site. Reuse the result for that instance
only. The [whole-command cases](P3GeneralSourceArgumentCommandCases.lean)
check both execution order and the value selected at runtime.

A shared generic body can require more decisions than the number of
written calls. [ArgumentDepth.Derives](P3GeneralSourceArgumentDepth.lean)
permits any finite number of extra resumptions through the ordinary
command reader. More rounds preserve every completed answer, even if
a host job fails or diverges. A gap alone supplies no answer. See
[the repeated specialization case](P3GeneralSourceArgumentDepthCases.lean).
Pending selection in file initializers, symbolic lengths in dormant
templates and the remaining constant representations are open.

The [query decision](P3GeneralSourceQueryDecision.lean) consumes the
ordinary call judgment. Invalid syntax, a checked non-application, zero
outputs or duplicate output names fail at the query. An argument error
keeps its original location. Missing call information stays missing.
Success gives exactly the type selected by the parent type fold and keeps
the provider's checking obligations. The operand produces no runtime
effects or host jobs. [Command controls](P3GeneralSourceQueryDecisionCases.lean)
connect the original file to accepted and rejected builds, runs and vet
requests. A finite successful trial suffices to determine the command
answer. Exhausting a trial says nothing about that answer.

A dependent type slot uses the earlier bindings in declaration order.
The shape of the query and its callback parameter are checked even for
an unused template or an explicit type argument. A [symbolic header](P3GeneralSourceInterface.lean)
checks the names in the prefix without choosing outputs for a type
variable. In an instance, omitting the slot reads the query and retains
its checks. Supplying the type checks the result interface and skips
the application inside the default. The chosen type occupies a source
slot and no runtime slot. It is visible to later declarations, including
field selections in the next default. A missing field requires a complete
inventory, including promoted members.

The [dependent default](P3GeneralSourceOrdered.lean) reads the same
call shape, even when an override makes the default unnecessary.
[Ordinary calls](P3GeneralSourceChoose.lean) project the executable
edge from this selection. Type queries use the selected result names,
types and callback interface without creating an executable edge.
[Diagnostics](P3GeneralSourceQueryFaults.lean) retain the argument span
after named placement. A missing derivation alone gives no error.
[Group cases](P3GeneralSourceGroupCases.lean) cover aliases, reordered
declarations, the public interface, defaults, exact and typed numbers,
ties and missing evidence. The `longer` example records a
[compiler disagreement](../../docs/validation/translation-progress.md#source-interpretation-evidence)
when one candidate requires a default and the other does not.

[Generic queries](P3GeneralSourceOrdered.lean) first place arguments using
the [call labels](P3GeneralFoldSyntax.lean). A required `$T:typeid`
keeps its name inside the procedure but must be supplied positionally.
The label of a dependent type default remains available to the caller.
A [type pattern](P3GeneralSourceTypePatterns.lean) projects its
witnesses from the actual types. Read the full field again
under the resulting bindings to check its shape. Only then introduce
its value names. A type parameter consumes a position without creating
a runtime parameter. When a type argument contains a query on a call
with `&x`, the [address rule](P3GeneralSourceTypes.lean) requires the
resolved variable's writable slot and representation. It consumes no
runtime value and cannot change the variable. An omitted type default
queries an earlier callback.
An explicit choice still has to match the callback's result types in
order. It can rename the fields of a multi-result record.
[Record expansion](P3GeneralSourceCompounds.lean) reads fields in their
declaring file. The same bindings feed the result list and constraints.

[Signature checks](P3GeneralSourceDependentCases.lean) include the README
example, aliases, conflicting type witnesses and explicit overrides.
[Request checks](P3GeneralSourceDependentRequestCases.lean) exercise
the same rule with imported aliases, private names, local declarations
and type-only calls. The result type follows from the interface.
Checking the source separately requires each selected body, even in
an alias with no executable user. The [instance controls](P3GeneralSourceQueryInstanceCases.lean)
distinguish these requirements using an ill-typed body and one that
recurses forever. The first cannot pass. The second supplies a result
type without being executed.

An omitted dependent default contributes its selected applications.
An override checks the result interface and contributes the written
type argument's own obligations. Independent declaration checks on
written references and fixed callback conversions apply in either
case. Keep these checks at each use even when the specialized body
is shared.

[Executable calls](P3GeneralSourceSpecialize.lean) reuse that decision,
erase type and constant positions and preserve runtime operand order.
A [known callback](P3GeneralSourceChoose.lean) retains its public parameter
names through forwarding and the identity of the declaration to invoke.
At a callback position, require the unique compatible procedure in a
group after determining the receiving type. Only the outer purity
guarantee can be forgotten. Record a direct provider separately from
the parameter and result names of its current interface. The latter
determine named calls inside the receiver, including type queries.
Even a receiver without type variables can require a distinct checked
body per provider. Its public signature is written once.

A runtime parameter remains indirect when the provider is known.
A [constant callback](P3GeneralSourceOrdered.lean) is a fixed pure
provider whose argument is erased after retaining its read location.
Only the latter can directly satisfy `#run f(41)` inside the receiver.
An enclosing `#run apply(41,inc)` can instead supply a known pure value to
a runtime parameter. [Controls](P3GeneralSourceCallbackCases.lean)
exercise both boundaries.

[Stored callbacks](P3GeneralSourceStoredCases.lean) separate interface
and provider. The former fixes type, labels and defaults. The latter is
a declaration identity or nil in a [local cell](P3GeneralSourceArrayStorage.lean).
Copies transfer this value, never an ordinal in another cell's encoding.
An indirect application reads the target before the arguments. Named
placement follows operand evaluation. Only a checked caller requires the
nil trap. A result query consumes no target read. The same rules apply
after a return, a conditional choice or a reassignment.

The current cell representation covers ordinary Odin-convention arrows
with fixed ports for `int`, `bool`, `string` and `[]int` and at
most one such result. A returned callback can be invoked directly.

[Provider flow](P3GeneralSourceProviders.lean) tracks the declaration
identity reaching a use. It reads all right-hand sides before a parallel
store. Only paths that agree supply a known value. A return leaves the
continuation but participates in deferred calls at block exit. A callback
written in a loop does not keep its initial identity at the loop header.
An unknown target leaves the allocation check open. An unrelated
procedure with the same type cannot witness an allocation.

The [permission check](P3GeneralSourceViewAccess.lean) keeps mutable
callback interfaces distinct from the provider used for allocation.
An unqualified mutable callback cannot inherit a read-only guarantee
from a local reader. An immutable binding to that reader can use its
body. [Controls](P3GeneralSourceProviderCases.lean) distinguish these
cases, including a writer with the same signature.

For stored callbacks with `#ro` and `#mut` slice parameters, the
[representation check](P3GeneralSourcePorts.lean) compares all
but immediate parameter permissions. Variable copies must satisfy
`ParameterUse.Forwards`. A fixed reader may establish `#ro` by its body
when assigned to the slot. Check the chosen argument's write and release
requirements even when the slot is never called. A result derived from
a `#ro` argument keeps its restriction. [Controls](P3GeneralSourcePortCases.lean)
exercise copies, aliases, argument reordering and queries.

The [same port rule](P3GeneralSourcePorts.lean) applies to an ordinary
receiver or a concrete instance of a generic procedure. Match the
callable representation and select a unique compatible declaration
before checking its body. Only immediate argument permissions can
require a separate check. The type of a callback parameter remains
its written or inferred interface, even when specialization determines
the exact target of an executed call. A runtime slot is read on every
call. Its current contents are never part of a specialization key.
[Controls](P3GeneralSourcePortInstanceCases.lean) distinguish passing
a value, consulting its type, forwarding a parameter and selecting a
procedure group. A closed port can require a check in a dormant
template even when some other argument remains abstract.

[Value conversions](P3GeneralSourcePorts.lean) compare a producer's
original type pack with the receiving positions. An incompatible
shape stays open. Missing read-only guarantees are separate obligations
carried by the [layout](P3GeneralSourceLayout.lean). [Local bindings](P3GeneralSourceBindings.lean)
resolve chains of immutable aliases by identity, preserving the use
location. A mutable slot or an unqualified returned value cannot
acquire the guarantee from its current contents. The body check either
discharges the obligation for a fixed provider or locates the failed
transfer. The same rule covers actuals, assignments and returns, even
when only one result in a pack is a callback. The local annotation
reader can check a callback passed inside an unevaluated type query.
Ordinary aliases and signatures carry the same obligation into
[declaration review](P3GeneralSourceReview.lean), including when
unused. A query on a computed callback uses its result interface.
General generic signatures, higher-order storage, loop-carried values,
runtime receivers and captures remain open.

[Graph construction](P3GeneralSourceInstances.lean) requests a body for each distinct
choice required by a declaration or body. That includes type-only
requests in signatures, aliases and erased arguments. The body rule
applies again to their calls. Only executable edges contribute actual
calls. An existing recursive edge needs no new body.
All successful finite expansions agree, and every requested instance
must have the chosen bindings and signature. The command reader uses
a finite expansion and leaves exhaustion unresolved. If an instance
fails, replay the failed frontier with the same specialization. Only
a body error on a requested edge explains the failure. Lean proves
that no number of additional steps can then complete the sweep. The
[symbolic interface](P3GeneralSourceInterface.lean) of a checked public
template preserves the original name, the joined signature tokens and
the trailing constraints, independently of instance order. These occupy
the two lists of a `template` entry in the public description. Comments
and the executable body do not belong there. Name binding and the
definition of each instance still come from the defining scope.

A plain procedure template can remain unused even with inferred
type binders, required type inputs or constant pure callbacks. Its
[symbolic signature](P3GeneralSourceInterface.lean)
uses an abstract type at each binder, shared with the [layout
check](P3GeneralSourceObligations.lean). Its result types and parameter
names must still resolve. Its body and constraints are checked when
requested. A symbolic header cannot substitute for a required instance,
even when the only use is in a query. This rule excludes pure function
templates, defaults on erased inputs and additional effect or
ownership promises.

[Dispatch](P3GeneralSourceDispatch.lean) relates the ordinary member
table to a completed graph of any finite depth. Every such graph is
unique. The selected body for each call in a prepared table comes from
an ordinary declaration or a checked specialization. Attaching the
receipts of host work preserves the head and form. A call to an
instance with the selected arity enters a defined local equation.
These claims require the indicated source derivations. They do not
establish that every program has such a derivation.

[Variadic signatures](P3GeneralSourceFields.lean) retain the distinction
between a parameter declared `..T` and one declared `[]T`. Both provide
a slice inside the procedure. [Argument placement](P3GeneralSourceRest.lean)
uses the same signature and operand widths for ordinary calls, generic
instances and type queries. A single operand can fill both a fixed slot
and the beginning of the variadic sequence. Named options following it
retain their own slots. [Delivery](P3GeneralSourceArguments.lean) evaluates
in written order, then reorders once. An empty rest gets nil. A spread
or a named slice supplies the original view. Separate inline elements
get new storage for the duration of the call, through its deferred work.
The [controls](P3GeneralSourceRestCases.lean) include aliasing, calls
through callbacks and staged execution. The runtime packing rule covers
inline scalar and fixed-array elements. Richer layouts remain open.

[Service controls](P3GeneralSourceServiceCases.lean) use small source
packages for reductions, mapping, selection and ordering. Vary the
provider, callback and underlying slice, keeping the ordinary call rule.
No result or effect is assigned to a library procedure by its spelling.
Whole runtime packages, some unused templates and overloads, computed targets
and captures remain open.
See the [graph checks](P3GeneralSourceInstanceCases.lean) and
[command checks](P3GeneralSourceInstanceRunCases.lean).

[Interpolation](P3GeneralSourceInterpolation.lean) matches the field
and dynamic-width sites of the format token to the expression children
in order. Each field reads its value before its width and finishes
rendering before the next field runs. A nonempty result owns its UTF-8 bytes.
An empty result gets the [empty string header](P3GeneralRendered.lean)
after field evaluation. It has no allocation to leak or free.
A named result follows normal storage and explicit or scoped deletion.
An anonymous argument records its header only if evaluated. Its
[enclosing expression](P3GeneralSourceOperands.lean) holds the cleanup
until even the outermost consumer finishes. This works across nested
calls and conditional arms without treating a string-returning procedure
as a temporary. The manual `f!` form leaves cleanup with the program.
[Controls](P3GeneralSourceInterpolationCases.lean) inspect bytes, release
order, stale reads, unselected branches and job results. Full type
coverage, user formatters, nonambient allocator delivery and general
checked-function ownership remain open.

[Native formatting calls](P3GeneralSourceFormats.lean) use the resolved
declaration. A retained procedure uses its source body, including in a
collection override. The [helper binder](P3GeneralFormatCalls.lean)
matches labels and positions before removing constant options. In the
ambient case, only a selector on the implicit context counts as reading
the current allocator. This keeps later positional arguments in their
own slots. No local with a field called `allocator` establishes that fact.

The [call rule](P3GeneralSourcePrinting.lean) evaluates each actual once,
in written order. For `print`, `println`, `eprint` and `eprintln`, keep the
int, bool and string packs together until evaluation finishes. Read the
separator at each gap. With complete underlying writes, the SDK's
1024-byte local writer can accept bytes that never reach the stream.
For example, `fmt.println(42, flush=false)` returns 3 and emits nothing.
A buffer overflow can still cause output. The newline is a separate
write. [Controls](P3GeneralSourceFormatCases.lean) check named options,
multiple results, operand effects, ownership, both streams and byte counts.

The command rule still requires the standard SDK semantics and complete
underlying writes. A successful output trace gives no authority to waive
a no-allocation check. The SDK revision, standard file callbacks and
formatter registry must be checked independently. The `thor:format`
helper controls exercise the caller under the installed interface, with
the canonical directory checked separately. Ordinary discovery still
requires the actual package. A missing body does not license substitution.
Nonambient allocators, caller buffers, user providers, native short writes
and stream failures remain open at this boundary.

[Record members](P3GeneralSourceMembers.lean) retain the original field
sites. Construction, unpacking and public layouts use direct declaration
order. The [lexical rule](P3GeneralSourcePromotion.lean) opens all names
of a receiver together. Each name denotes a path from a particular
binding. Replacing the receiver therefore changes later reads. Field
selection expands that path into ordinary operand nodes, so assignment,
immutable bindings, calls and defer use their existing rules. Lean checks
that [this expansion](P3GeneralSourceArraySurface.lean) preserves the
original binding and agrees with the type query for any successful path.
[Source controls](P3GeneralSourceMemberCases.lean) include mixed direct
and promoted writes, shadowing, nested layout, specialization and host
inputs. [File controls](P3GeneralSourceFeatures.lean) interpret a
negative mention on its own feature line before combining the lines.
Only Thor supplies a missing permission for a statement or a procedure
parameter. Embedded fields and declaration modifiers are independent
of it. [Controls](P3GeneralSourceFeatureCases.lean)
include unused callback types and different permissions in adjacent files.

The [declaration reader](P3FrontendDeclarations.lean) keeps all
previously successful parses. A modifier belongs to the first binder
of one field or declaration. The [body](P3GeneralSourceBodies.lean)
checks the initializer before introducing its fields. A standalone
opening processes operands in order. A package contributes original
public declarations from its complete catalog. A promoted variable
keeps its path from the current receiver. Both participate in the same
whole-frame collision test. A known error survives alternative readings
and reaches [review](P3GeneralSourceReview.lean) with its original span.
An unsupported reading supplies no error.

[Declaration controls](P3GeneralSourceUsingCases.lean) exercise
inferred groups, typed declarations, feature controls, generics, nested
errors and exact locations. [Package controls](P3GeneralSourceOpeningCases.lean)
check private entries, aliases, repeated openings and shadowing.
[Coordinate controls](P3GeneralSourceCoordCases.lean) distinguish
an array element's ordinal from its two spellings. A blank field
retains storage without introducing a name. Taking a view of an
embedded fixed array borrows its containing slot. Copying that array
into a plain record copies its elements.

[Addresses](P3GeneralSourceAddress.lean) of writable slots retain the
object, generation and interior offset. They confer no right to release
the storage. A pointer field has one relocation even when it points back
to the same nominal type. An implicit pointer step uses the explicit
dereference operation. [Checks](P3GeneralSourceAddressCases.lean)
distinguish replacing the pointer from mutating its target, reading a
scalar from borrowing its slot, and returning a caller's borrow from
returning the address of local storage. The source rules cover ordinary
pointers and records containing them alongside int and bool fields.
Other layouts, nil dereference behavior and replacing pointer-bearing
contents through another pointer still require interpretation.

[Layout](P3GeneralSourceLayout.lean) derives occurrence positions and
forms from the typed children. Each activation uses its own environment
with the same form. [Statements](P3GeneralSourceStatements.lean) and
[bodies](P3GeneralSourceBodies.lean) assign these forms to direct calls,
positional returns, static selection, blocks, runtime branches and
deferred calls. [Scalar operands](P3GeneralSourceOperators.lean) use
the existing primitive and control rules. [Link the selected bodies](P3GeneralSourceGraph.lean)
only if every retained direct call has one source definition, including
calls from a runtime arm or deferred expression. Recursion requires no
depth limit. The [execution controls](P3GeneralSourceExecutionCases.lean)
use the ordinary model machine with a test observation at the return.

[Exact arithmetic](P3GeneralSourceConstants.lean) keeps the ordinary
and rational meanings of an untyped quotient distinct until a destination
or a constant declaration fixes the context. A constructor binds by scope.
Its [operand rule](P3GeneralSourceOperators.lean) evaluates in written
order before placing a named numerator and denominator. Direct numeric
bindings use a [private header](P3GeneralSourceArrayStorage.lean).
Reading that header produces a number, so parallel writes and return
values use the saved contents. A scoped binding destroys its backing
before retiring its slot. An ordinary local needs its own cleanup.
The [source controls](P3GeneralSourceExactCases.lean) distinguish those
outcomes by observing the live store and the release order. Host calls
transport canonical numbers and never transport the caller's header.
This rule covers direct numbers. A shallow copy of an aggregate that
contains a number still needs the aggregate storage rules.

[Lexical bindings](P3GeneralSourceBindings.lean) hold the remaining block
as a checked continuation. Reopen it after the entire group is bound.
Apply the same rule to the initializer of an `if` or `for` once, outside
the test and any loop back edge.
Resolve references using declaration and specialization identity. Mutable
scalar locals use explicit cells. [Assignments](P3GeneralSourceAssignment.lean)
capture destinations before evaluating and distributing results.
When resolving a write, follow the destination through inline fields,
fixed indices and slice views back to the original slot. An explicitly
immutable slot supplies both the diagnostic and its related location.
The index expression has no bearing on the slot's identity. A pointer
target or dynamic backing has its own permission rule. [Source controls](P3GeneralSourceWriteCases.lean)
distinguish shadowing, separate aliases and generic instantiations.
[Named scalar results](P3GeneralSourceResults.lean) save their values
before unwind. The [storage controls](P3GeneralSourceStorageCases.lean)
exercise nested scopes, loops, reversed defer order and captured values.

The [request protocol](P3GeneralSourceProtocol.lean) obtains the graph
and queries the bindings selected from imports. Resolution agrees with
the direct body calculation for every continuation, including when
elaboration is incomplete. [Package ordering](P3GeneralSourceGraph.lean)
uses active imports by resolved identity.

[Ordinary SDK packages](P3GeneralSourceSDK.lean) use the same rule as
other retained procedures. For a concrete snapshot, start from the
effective Odin installation and the selected project's imports. Read
only reached packages in the snapshot. Explicit collection overrides
retain their ordinary physical bindings. Within the represented tree,
an SDK file has a unique canonical key, its original bytes and the
ordinary target and build-tag selection. [Origin](P3GeneralSourceSDKOrigin.lean)
ties every page to a project reply or to that snapshot. Append the
selected pages before name resolution, startup, ownership checks,
staging and evaluation. This binds the behavior to the selected body
even if its name also occurs in the projected library interface.

An empty snapshot keeps the earlier conditional reading under the
specified library services. It cannot establish facts about an actual
SDK revision. With concrete material, a missing package, conflicting
origin, ambiguous alias or unsupported body leaves work open. [Raw
command controls](P3GeneralSourceSDKCases.lean) vary the body under an
unchanged qualified name and follow transitive imports and effects.
Full SDK syntax, native primitives and the correspondence of actual
installations to the assumed interfaces remain open.

A [conditional import](P3GeneralSourcePlacementCases.lean) is a source
error even in a discarded arm. Check the original alias or quoted path
on each parsed page before solving guards. Only a whole-file exclusion
can keep a page out of this rule. Parsing, discovery or a missing provider
can still leave the diagnostic open.

[Check all active declarations](P3GeneralSourceChecks.lean) before
using the entry graph. The [direct-call checks](P3GeneralSourceObligations.lean)
retain the selected name in a qualified use, the source signature, and
the original binder. Apply the mandatory unused rule even in an uncalled
procedure. [Agreement](P3GeneralSourceReview.lean) covers every linked
body and the physical queries consumed by the pass. Call closure locates
the checked function's helpers. Each helper still owes its own safety
and effect checks.

[Allocation policy](P3GeneralSourceObligations.lean) starts at procedure
attributes and at the actual `#+vet no_alloc` token of the defining
Thor file. A file policy reaches imported code only through calls.
For each selected instance, retain runtime effects from the typed
operands. Check both runtime arms. A forced host job delivering a scalar
leaves only a scalar at runtime. Its implementation still has its own
declaration obligations. The same procedure called elsewhere at runtime
contributes its ordinary effects.

A [concrete refusal](P3GeneralSourceEffectCases.lean) starts with a
known allocation or an operation the policy treats as potentially
allocating, including release through an allocator. A call extends that
evidence by one edge. Keep the first path found for each key, so an
unrelated declaration cannot extend a path through recursion. The cause
identifies the operation, the declaration or file policy, then the
intervening calls in order. An unresolved effect can prevent admission
without identifying such an operation.

Use the same layout walk for parameters, results and value storage.
Follow inline fields for logical numbers. Stop at a pointer. Ordinary
copies of view and string headers incur no allocation charge. A pure
return or runtime reconstruction of owned data includes its backing
storage. Check every position of the result, including discards.
For a promised generic declaration, re-read its ports with abstract
types keyed by binder site. A runtime value of an unconstrained type
can contain owned numbers. Its current scalar instantiation cannot
settle the declaration. Preserve local type annotations in the original
lexical frames to distinguish a shadowing definition from a parameter.
The same origin rules follow slice aliases for element reads. Unannotated
helpers still use the selected instance. Ownership in effectful global
initializers, general inferred template operations, unseen generic bodies, indirect
dispatch and the full library policy remain open.

[Written ownership clauses](P3GeneralSourceWritten.lean) come from the
active member's attached attribute group. Generic instances share the
original clause locations. Each instance uses its own parameter and
result types to form the interface, including any named boolean guard.
[Controls](P3GeneralSourceWrittenCases.lean) distinguish missing,
malformed and repeated contracts from clauses that refer to the wrong
binder. [Port agreement](P3GeneralSourceContractPorts.lean) connects
the clause names and declared types to the signature of each instance.

[Body actions](P3GeneralSourceActions.lean) retain the typed operands,
call targets, storage slots and scopes used to construct each routine.
Their ownership interpretation accounts for argument order, aliases,
moves, branches, stable loops and deferred releases. For a program with
explicit clauses, [review](P3GeneralSourceContracts.lean) checks the
definitions and their callers together. A protected parameter narrows
a write borrow to a read. It cannot authorize consumption. [Agreement
with the checked table](P3GeneralSourceContractReview.lean) covers
uncalled helpers too. Inferring a forwarding summary preserves the code
and any explicit contract.

[Contract scope](P3GeneralSourceContractScope.lean) starts with each
annotated instance. Check its callers and follow their callers while
storage crosses the intervening signature. Check every helper required
by those bodies. Even a scalar helper in this set needs ownership
evidence. An ordinary Odin body can determine a runtime value while
leaving that separate premise open. Unrelated calls above a wrapper
with a plain interface do not on their own extend the obligation.

For an unannotated Thor leaf with flat inputs and no storage result,
derive a candidate for each input using the existing read, write and
consume rules. Require a complete joint interface and recheck the
unchanged body without assuming a callee summary. The resulting
environment still goes through whole-table review. A failed candidate
proves no violation. Assigning every result to a blank uses the same
discard rule as an expression statement, including all operand effects.

The flat projection handles ordinary procedures on integers, booleans
and integer slices with at most one result. [Effect cases](P3GeneralSourceContractCases.lean)
distinguish violations from incomplete checks. [Command cases](P3GeneralSourceContractRunCases.lean)
check the recursive suffix example and errors at their original sites.

[Installed service calls](P3GeneralSourceServices.lean) require the
selected native interface and the actual package binding. Under that
premise, [shared operations](P3GeneralSourceShareTypes.lean) use the
payload type and retained child depth to select a pool. The [source
reader](P3GeneralSourceShareRead.lean) orders argument evaluation by
occurrence, including named calls. The [store](P3GeneralSourceShareState.lean)
copies a ticket on assignment. Only a successful acquisition issues a
new one. [Invocation](P3GeneralSourceShareInvoke.lean) keeps live guards
usable after the last strong release. A weak ticket can still validate
but can no longer upgrade. The [history results](P3GeneralSourceShareReview.lean)
apply at the selected pool, including when allocation would fail.

[Block composition](P3GeneralSourceShareScope.lean) delays the entire
deferred call until scope exit. [Source controls](P3GeneralSourceShareCases.lean)
exercise local bindings, reassignment, nested calls, branches, return
and cleanup. They use literal operands and a separate scalar pointee
case. Native package discovery, capacities and cross-procedure handle
transport remain open.

[Graph requests](P3GeneralSourceObjectRead.lean) use the pointer after
ordinary argument evaluation. Nil succeeds before schema traversal.
[Type reachability](P3GeneralSourceObjects.lean) includes indirect fields
even when the corresponding pointer is nil. [Data reachability](P3GeneralSourceObjectScan.lean)
distinguishes two types at the same address. [Group translation](P3GeneralSourceObjectRegions.lean)
keeps relative offsets and rejects ambiguous empty boundaries.
[Copying](P3GeneralSourceObjectCopy.lean) starts from blank destinations,
copies initialized bytes and relocates only live links. Release discovers
current contents before consuming any owner. [Calls and snapshots](P3GeneralSourceObjectCases.lean)
and [view controls](P3GeneralSourceObjectViewCases.lean) use the default
allocator and ordinary aligned storage. Other allocator identities, map
cells, variants, special layouts and general operation delivery remain open.

[Scoped arenas](P3GeneralSourceArenaRead.lean) use the installed factory
binding and distinguish a saved allocator from the ambient one. The
[lexical scope](P3GeneralSourceArenaScope.lean) determines when the
deferred destructor runs. [Storage](P3GeneralSourceArenaState.lean)
records the paying allocator, so resetting a sibling leaves unrelated
allocations alone. [Controls](P3GeneralSourceArenaCases.lean) use integer
slices with constant sizes. Further work includes other allocations,
cross-procedure propagation and checks on escaping storage.

[Parallel map](P3GeneralSourcePMapRead.lean) selects a callback body
at its written occurrence. [Row shapes](P3GeneralSourcePMapShape.lean)
use the result query and verify explicit replacements by position.
[Team execution](P3GeneralSourcePMapTeam.lean) reuses the existing
allocation and worker policy and ordinary callback control. A write
goes to the original job index even when a later chunk finishes first.
[Checks](P3GeneralSourcePMapCases.lean) use direct fixed-arity procedures
on scalar and nonempty record jobs, with explicit environment replies.
Further work includes indirect and specialized calls, nested execution,
the enclosing continuation, other layouts and allocator contexts.

[Hash calls](P3GeneralSourceHashRead.lean) use the resolved library,
algorithm, seed and original operand. [Schema validation](P3GeneralSourceHashLayout.lean)
distinguishes an address from a reference to inspect. [Logical content](P3GeneralSourceHashContent.lean)
uses the active typed path, element lengths and field offsets.
[Controls](P3GeneralSourceHashCases.lean) separate cycles from repeated
children, and padding and capacity from live values. Explicit FNV64a
returns a digest. Both XXH backends still require their native result.
The model currently selects enum constants, ordinary layouts and the
error class. Exact error paths and general caller delivery remain open.

[Worker requests](P3GeneralSourceWorkRead.lean) bind the procedure at the
actual argument and check its transitive read, write and release requirements.
[Splits and partitions](P3GeneralSourceWorkSchedule.lean) project the
original allocation, including the caller's share. [Loans](P3GeneralSourceWorkLoans.lean)
give each job one completion identity across all its fields. The [scheduler](P3GeneralSourceWorkLanes.lean)
runs ordinary callback bodies on the shared heap. A failed thread start
runs inline and retains the same wait or join obligation. [Scopes](P3GeneralSourceWorkScope.lean)
preserve that identity across aliases and deferred waits.

[Admission](P3GeneralSourceWorkReview.lean) uses the delivered argument and
the resulting heap. For one admitted slice with matching ticket evidence,
the scheduler reserves the same loan. A successful schedule alone cannot
supply the physical and lexical premises. [Controls](P3GeneralSourceWorkCases.lean)
cover integer slices under an installed interface. General job storage,
aggregate scheduling, channels and ordinary command integration remain open.

[Comprehensions](P3GeneralSourceGather.lean) recover the original clauses
from the parser's synthetic procedure. The [domain](P3GeneralSourceGatherScope.lean)
uses the outer scope. Only the guard and the key and value expressions
see the iteration bindings. [Visits](P3GeneralSourceGatherRun.lean) save
both bounds once, so even a constant empty interval makes zero visits.
An ordinary loop retains its separate static range check. Array loads
distinguish a live place from a value snapshot. A spread removes one
layer. A [fixed annotation](P3GeneralSourceGatherEntries.lean) constrains
the number of emitted elements after filtering and flattening. It does
not establish that compile-time evaluation is permitted.

For a set or map, a native reader must supply the actual entries in
the source heap. The [entry rule](P3GeneralSourceGatherEntries.lean)
requires a permutation of whole rows before discarding any unused
columns. [Set operations](P3GeneralSourceSets.lean) evaluate the original
operands in order and distinguish a writable destination from a new
table. An insertion copies the header and keeps the original storage
generation. Equal keys can refer to different strings. The native key
comparison and the allocation, update and release of the table remain
separate obligations.

The [command path](P3GeneralSourceGatherSequence.lean) covers local
integer slice and dynamic-array results under successful allocation.
It reuses ordinary growth, spread and cleanup. A slice gets exact-length
storage and releases the builder. A dynamic result keeps the builder.
[Shape](P3GeneralSourceGatherCases.lean), [command](P3GeneralSourceGatherCommandCases.lean)
and [set](P3GeneralSourceSetCases.lean) controls distinguish these paths.
General native layouts, reference-bearing storage, key admissibility,
indirect updates, constant eligibility and failing allocations still
require integration at the source boundary.

[Container obligations](P3GeneralSourceContainer.lean) read the selected
signature, clauses and body separately. A pointer to an empty slot, a
pointer to a list and a table of rows have different obligations. The
source and destination of a transfer must agree on the payload type.
A fixed-capacity list keeps its capacity in the type, including through
inference. A [caller](P3GeneralSourceContainerCalls.lean) can move a
whole owner into an empty slot or append it. A full inline list retains
the caller's owner. A spare slot accepts it. A dynamic list that needs
growth also has a failure path. Draining a table retires the rows and
preserves the outer owner. A later release of the table cannot make a
row alias current again.

[Agreement](P3GeneralSourceContainerReview.lean) links the obligations
of each projected helper to the existing row transfer and drain rules.
[Body cases](P3GeneralSourceContainerCases.lean) vary the guard, payload
and cleanup order. [Caller cases](P3GeneralSourceContainerCallCases.lean)
check visibility, deferred releases, capacity and error sites. Projection
covers direct calls with integer rows, single Boolean or void results
and the supported statement grammar. A definite violation can explain
an otherwise unresolved command. A clean projection alone establishes
no execution result. General callbacks, aggregate paths, unsupported
actions and missing specializations still need rules.

[Compile-time assertions](P3GeneralSourceStatic.lean) use the lexical
environment of the directive. Retain both runtime arms and include only
the active arm of a static condition. Runtime assertion settings have no
effect here. A known false constant fails at the directive. The current
rule handles scalar conditions and an optional literal message. Unknown
constant evaluation keeps the check open.

[Executable startup](P3GeneralSourceLifecycle.lean) checks the complete
registration list before selecting the first call. [Package order](P3GeneralSourceOrder.lean)
chooses the least eligible project directory after each dependency is
satisfied, then file and declaration order. Reverse the finalizer list
for normal shutdown. Calling main from inside a procedure does not start
the process again. See Odin 8169255, `import_graph_node_cmp`,
`entity_source_order_cmp` and `check_sort_init_and_fini_procedures`.

[Package data](P3GeneralSourceData.lean) allocates one slot per
selected variable. Only closed initial bits may be installed before
the first effect. A copy from a variable observes its current value.
Use the ordinary operand rules for types, resolved names and places.
Chase procedure references transitively to the next variable. At each
step choose the first ready site in package, file and source order.
A helper can observe the zero-initialized slot of its own caller.
Check every expression, but run only the dependency closure of init,
main and fini. A blank or unreachable name does not keep a call alive.
The writable initialization destination stays separate from the
protected view of an immutable array. All calls and hooks use the
same cells, which survive through finalization. A pure function
receives no package bindings.

The [direct controls](P3GeneralSourceDataCases.lean) check storage
independently. The [command controls](P3GeneralSourceStartupCases.lean)
also exercise build, run and vet through the shared interpretation.
For file variables, apply optional staging unless the source demands
a result, and retain runtime dependencies on other slots. Attach
receipts for routine calls to their original owners. Jobs that need
live package storage cannot evaluate against a fresh environment.
An explicit unresolved demand stays open. The rule covers separately
initialized scalars, strings and inline arrays with direct callees.
[Cycle and rejection controls](P3GeneralSourceInitializationCases.lean)
distinguish declaration cycles from reads through called procedures.
In a cycle through procedure bodies, minimize pending dependencies and
then apply the normal source priority. A later slot is already allocated
at zero. A direct copy cycle reports the participants in source order.
[Diagnostics](P3GeneralSourceStartupFaults.lean) also check retained
calling context, unsupported return counts and disjoint scalar types.

The [grouped controls](P3GeneralSourceResultGroups.lean) exercise the
same initialization rule with multiple results. A runtime switch is
one producer with a dependency from each result slot. At equal numbers
of outstanding dependencies, its computation follows ordinary sites
in the same file. A statically selected list splits at the declaration
instead. Each position is checked before liveness. The producer theorem
gives distinct scheduled identities and exact membership in terms of
the unfiltered dependency graph. Static strings keep their byte images
below the running stack through finalization. String comparisons read
those bytes via the common operation rules. General representations,
other multi-value forms and complete diagnostic selection remain open.

The first [command interpretation](P3GeneralSourceResponse.lean) uses
the [scalar interface](P3GeneralSourceInterface.lean) for closed, ordinary
64-bit executables with direct calls and no host jobs. It derives the
public signatures and scalar aliases, keeps private names internal, and
uses one machine for observations and vet. The extended command path
adds package storage and host jobs. Unsupported SDK operations and
ownership effects outside the current projection still need rules. The [observation theorem](P3GeneralSourceObservation.lean)
turns a successful finite witness into a required and permitted outcome
of the unbounded definition for any continuation. [Controls](P3GeneralSourceResponseCases.lean)
start at file replies and command arguments. Discovery and execution
bounds belong only to the witness. A missing witness cannot justify a
rejection, a verdict, or a claim of divergence.

The [staged interpretation](P3GeneralSourceCompiled.lean) extends this
path for native, untimed scalar calls in procedure bodies.
[Demand](P3GeneralSourceDemand.lean) comes from the actual parser marker,
selected target, transitive barriers and command options. Keep a call
site distinct from its enclosing directive. [Readiness](P3GeneralSourceReadiness.lean)
keeps the polarity of enclosing tests and lazy operands. It can use
earlier results to choose the next arm without probing an unselected call.

For console calls, [purity checking](P3GeneralSourceReview.lean) and host
eligibility inspect the same resolved operations. A direct output entry
has a site and a guard, without a synthetic procedure. For a normal
application, include the argument operations and the procedures reached
from the selected specializations. A dead request is skipped. Once
demanded, the selected body's I/O matters even when a particular run
would send no bytes. The `noHostIO` theorem establishes that recorded
I/O excludes execution in every mode. A required `#run` is refused and
an optional call stays at runtime. The [controls](P3GeneralSourceFormatCases.lean)
check the cause span, file constants, aliases, transitive calls and
runtime effects. Other sources of effects still need their own rules.

[Host evaluation](P3GeneralSourceDelivery.lean) uses the same procedure
table as runtime with the same completed applications. Only a canonical,
reference-free result from a restored host store is substituted.
[Jobs](P3GeneralSourceJobs.lean) consume written requests, including those
in called bodies, independently of recursion at execution time.
[Finite witnesses](P3GeneralSourceSample.lean) imply a result under the
ordinary unbounded command semantics. See the [controls](P3GeneralSourceJobCases.lean).
An unsettled dependency cycle and a missing rule still leave a gap.

[Constant positions](P3GeneralSourceInitializers.lean) in files, signatures
and type expressions reuse this machinery before the final set of
declarations is known. [Prerequisites](P3GeneralSourcePrerequisites.lean)
check the helper graph independently of main. A successful application
preserves its declared type. [Refinement](P3GeneralSourceRefinement.lean)
substitutes each result at its source position, repeats static selection
and [rechecks earlier bindings](P3GeneralSourceRebinding.lean) against
the resulting scope. Late shadowing of a predeclared name through a
helper invalidates the provisional result. Inner requests completed in a
helper are shared by later uses and runtime only for the same enclosing
instance and call site. Keep the helper's checked identities with its
result when a private template has no runtime use. [Tests](P3GeneralSourceInitialCases.lean)
also cover short-circuiting, inactive initializers and imported helpers.
This part only covers direct, closed scalar demands. An observed array
dimension checks structural typing before the executable interface.

[Scalar labels](P3GeneralSourcePatterns.lean) resolve against the type
of one selector. [Statement switches](P3GeneralSourceSwitch.lean) use
the same ordered search, default fallback and fallthrough as the
[resolved choice rules](P3GeneralChoice.lean). The guard of a staged
request uses the written predicates without adding another runtime
read. A default can occur before the label that rules it out.
[Controls](P3GeneralSourceSwitchCases.lean) cover that ordering and
distinguish the switch's break target from a loop's continue target.

[Switch expressions](P3GeneralSourceSwitchSource.lean) use the same
labels. Each result arm consumes the full context, split by the width of
each written operand. A skipped write still evaluates the destinations.
The [arm reader](P3GeneralSourceArms.lean) also serves `#switch`.
Static selection keeps a chosen constant untyped where possible. The
first matching case cuts off later tests even within one case list.
An unknown earlier test blocks selection. See the [runtime](P3GeneralSourceSwitchValueCases.lean)
and [static](P3GeneralSourceStaticValueCases.lean) controls. A nested
semicolon in a control header can still confuse the reviewed parser.

[Local static statements](P3GeneralSourceStaticStatementCases.lean)
share the two passes for `when`. The [declaration list](P3GeneralSourceDeclarations.lean)
gives each case a guard. The [local decision](P3GeneralSourceLocal.lean)
selects all these guards in one frame, so nested choices can see the
selected names and a `break` still targets the enclosing runtime construct.
In file constants, the [next required input](P3GeneralSourceInitializers.lean)
can be a selector, a case test or a range endpoint. A receipt for the
input never supplies the value of the switch itself.

[Optional results](P3GeneralSourceUnwrap.lean) read the producer's entire
type list. In the direct scalar path its final type must be Boolean.
The [result plan](P3GeneralSourceOptional.lean) consumes that status once.
Only failure evaluates the retained fallback operands, in order. A
declaration or assignment distributes its discard mask by result width
through value switches. Each argument and return starts with no holes.
The [controls](P3GeneralSourceOptionalCases.lean) distinguish omitted slots
from evaluated values that happen to be discarded.

The [exit controls](P3GeneralSourceExitCases.lean) exercise named and
unnamed returns, status visibility during cleanup, lexical jump targets,
the original expression and byte span for a panic, and staged callers.
Standalone suffixed statements remain a syntax gap in the reviewed
reader. Nilable status, owned payloads, lookups, type assertions and
general rejection diagnostics remain open in this path.

[Interval loops](P3GeneralSourceIntervals.lean) reuse endpoint operands,
the original loop target and lexical exit handling. The private cursor
starts at the lower bound. Each visit checks the current upper bound
and gives the body a fresh read-only binding. An inclusive final visit
uses the saved upper bound when deciding whether to advance, even on
`continue`. Two constant endpoints must describe a nonempty interval.
An interval with a runtime endpoint may be empty. The [controls](P3GeneralSourceIntervalCases.lean)
also exercise fixed-width scalar inputs, assignments, arithmetic and
staged calls. Machine `int` uses the existing 64-bit model. Fixed-width
integers retain their own signedness and width through 128 bits.
Distinct types still need general source rules.

[Fixed arrays](P3GeneralSourceArraySurface.lean) take the element type
from the enclosing slot or use the first element's default. Only a
native empty brace initializer can zero-fill a nonempty array.
[Storage](P3GeneralSourceArrayStorage.lean) gives a nested element a
subrange of its parent. Copying the array reads its value. Assigning a
whole array replaces its bytes in place. The [operations](P3GeneralSourceArrayOperations.lean)
evaluate every literal element before membership search. A fixed-array
length uses only the checked type. A user procedure called `len` still
receives its arguments. [Examples](P3GeneralSourceArrayCases.lean) check
these distinctions.

[Bounds](P3GeneralSourceArrayBoundsCases.lean) follow the access site,
including across package calls. [Iteration](P3GeneralSourceArrayIteration.lean)
captures the source once and fetches each element at the start of its
visit. A reference needs a writable root. A typed index has to represent
the last index whenever the array is nonempty.
[Loop checks](P3GeneralSourceCollectionCases.lean) exercise writes,
shadowing, deferred exits and nested rows. [Staged arrays](P3GeneralSourceArrayJobCases.lean)
require a reference-free result with the selected dimensions and scalar
types. The same checks cover an empty result.

[Slice views](P3GeneralSourceViews.lean) use the same projection and
file policy as array indexing. Evaluate the base, low and high operands
once in that order. Borrow the corresponding part of the backing
array. [Header assignment](P3GeneralSourceViewCases.lean) changes
which region one name sees. A write to an element is visible through
all aliases of that region. A slice length evaluates its operand.
[Iteration](P3GeneralSourceViewIterationCases.lean) saves the original
header, fetches each row at its visit and checks a typed index before
entering that visit. An early exit can skip an unrepresentable index.

[View permissions](P3GeneralSourceViewAccess.lean) follow the existing
body uses, including the sinks for multiple results, defaults and
returned aliases. Each formal can require write access. Each output
has a set of possible origins. Substitute actuals only at the caller.
This allows the same reader to receive writable and protected slices.
A fresh inline copy has separate storage. A copied view keeps all
restrictions. The closure lemma requires every consequence of the
final facts to be present before accepting the graph.

For a refusal, replay the closed facts at the operation requesting write
access. The operand and the original restriction supply separate spans.
Argument placement pairs each formal with its written operand, even
when labels reorder them or one expression supplies several values.
A copied record has its own inline slots. Borrowing an inline array
through an immutable record still carries that record's restriction.
[Address checks](P3GeneralSourceBodies.lean) use the selected lexical
binding and selected static arm. A failed analysis, unsupported
owner or unrelated escape alone cannot produce an access diagnostic.

[Parameter modes](P3GeneralSourceFields.lean) apply to individual names
after resolving the field type. A concrete mismatch identifies the
parameter and the written type or default. At a call, `#mut` requires a
writable actual even when the body only reads it. Inside a `fn`, that
same input remains protected. [Worker callbacks](P3GeneralSourceWorkRead.lean)
consult the same caller requirement. The [location checks](P3GeneralSourceWriteCases.lean)
exercise both sites under ordinary build, run and vet.

[Permission examples](P3GeneralSourceViewAccessCases.lean) cover grouped
directives, recursion, named arguments, indirect writes and results.
[Bounds examples](P3GeneralSourceViewBoundsCases.lean) check source
locations, effects and mixed file policies. This fragment admits borrowed
slices of positive-width inline rows. References inside elements,
distinct array types, general owned results and complete diagnostic
selection remain open.

[Owned slices](P3GeneralSourceBuffers.lean) use the ordinary successful
allocator. A type argument to `make` selects the element layout. Capture
the length once. A nonempty allocation carries a release ticket, and
a subrange carries none. Element write permission is independent of that
ticket. [Copy and deletion](P3GeneralSourceBufferCases.lean) read the
current header. Copy snapshots the common extent before writing.

[Scoped declarations](P3GeneralSourceBindings.lean) attach the tilde
to the preceding name, then match marked positions to the same result
partition as the declaration. On scope exit, read each marked slot in
reverse order before retiring the local cells. [Examples](P3GeneralSourceScopeCases.lean)
combine declarations with multiple results, ordinary defers, loops
and early exits. [Trace checks](P3GeneralSourceBufferTraceCases.lean)
inspect the release order, final allocations and first invalid action.

[Effects](P3GeneralSourceBufferPolicyCases.lean) include explicit heap
requests in the allocation graph. A directly scoped allocation can
supply a checked function's local scratch space. General explicit
cleanup and return transfers in checked functions still need their
path obligations. Custom allocators, failure result packs, literal
backing and arbitrary factory contracts remain open.

[Dynamic integer arrays](P3GeneralSourceArraySurface.lean) pass the
location of a writable header to mutating operations. The receiver
location is fixed before the other operands run. The [growth rules](P3GeneralGrow.lean)
read the current header when applying the operation. Indexing, slicing,
membership and iteration use the same visible region as a slice.
Header immutability alone permits element writes. Turning the result
into an immutable slice separately protects the elements.

[Growth controls](P3GeneralSourceGrowthCases.lean) distinguish copying
a header from borrowing its visible prefix. [Event checks](P3GeneralSourceGrowthTraceCases.lean)
observe alias access after capacity reuse or relocation. They also
distinguish capturing an element value before append from spreading
a view that becomes stale during append. [Permission controls](P3GeneralSourceGrowthPolicyCases.lean)
exercise shadowing, argument modes, element writes, allocation
obligations and scoped escapes. Wider dynamic layouts, general header
places, user allocators and checked function transfers remain open.

These results are partial. Constructing the typed body and its local
equations for arbitrary input, checking all mandatory obligations and
assembling the entire request remain open. A missing definition conveys
no source decision. See the [checkpoint](../../docs/validation/translation-progress.md#current-checkpoint).

### Definitions-first extensions

Read each [normative rule](../../docs/semantics.json) together with its
[feature reference](../../docs/language-spec.md#feature-references). The
rules below specify how to interpret a **resolved** occurrence. The
chosen declaration, instantiation, actual operand types, source site and
file policy are inputs. A rule has to work for every admissible choice
of those inputs. A compiler's successful exit supplies none of them.

* For an admitted read-only executable build, run or vet, use the
  [same source request](P3GeneralRequestKey.lean) on the same platform.
  Preserve the directory, stdin, overlays, original files, entry,
  ordered native flags and all source options. Project away presentation,
  vet report escalation and launch arguments only for choosing the
  program. Apply these to the original command and its runtime context.
  Compare actual file replies when evaluating a plan. Different native
  flags can require different plans even with identical source bytes.
  Editing, test entry points and explicit build modes keep their own rules.
* [Select files](P3GeneralOrigin.lean) for the exact request. Discard
  inactive declarations before computing exports. [Imports](P3GeneralNames.lean)
  introduce file-local references to original declarations, including
  globals and whole overload groups. Search lexical bindings by identity
  and reject ambiguity at the best applicable rank. Preserve resolution
  and reflected names under [migration](P3GeneralMigration.lean).
  [File scope](P3GeneralCatalog.lean) contains that file's declarations
  and imports before package-visible declarations. A wildcard reserves
  each public spelling even in an inactive arm. Lookup exposes only
  the active member. Named selections can denote live variables under
  the [current import rule](../../docs/language-rules.md#names-import).
  Both the unqualified name and the qualified name designate one slot.
  The older restriction in the guide and README conflicts with this rule
  and [the current native tests](../../tests/test_translation_projects.py).
* [Local visibility](P3GeneralNameRules.lean) uses the enclosing active
  blocks from innermost out. Split each block immediately before the
  enclosing declaration group or statement. Include the block's constants
  throughout and the ordered variables only from earlier groups. Put the
  binders of the construct that opens the scope in its initial frame.
  Check all active names in a frame for duplicates, ignoring blanks.
  Preserve Odin's separate block boundaries and capture restrictions.
  Resolve every operand of a parallel initializer before introducing any
  name in its group. Keep the cursor at a defer's declaration even though
  its body can read later values. Resolve a constant alias in its defining
  file at its own cursor. A nearer local hides a namespace. A selector on
  that local must use member lookup. A bare name missing from all frames
  can only succeed through the native builtin table.
* [Constant prerequisites](P3GeneralPrerequisites.lean) use one key per
  original occurrence and static substitution. Compute a label only
  after all earlier labels in its arm miss. Skip all suffixes of an
  inactive path. Each reached operand must resolve at the time it is
  read to the same declaration as in the final file scope. A constant
  value must already be available. A call requires the active procedure
  declaration and may recurse. A guard cannot authorize the declaration
  it needs to compute its own value.
  [A valid order](P3GeneralAgenda.lean) covers exactly the reached
  tasks and connects their original typed expressions to the command
  continuation with their effects in order. A failed candidate order
  alone does not prove a source error. Forming the tasks, paths and
  conversions from all source syntax remains a separate obligation.
* At a native occurrence inherit Odin's lexical, scope, type, conversion,
  layout, operand, control, lifetime, call, diagnostic and library rules
  at that occurrence, under the effective configuration. Keep **all**
  native order constraints and alternatives. A Thor child still applies
  its own rule. `.odin` cannot select an extension. A migrated file uses
  its own [bounds policy](P3GeneralDialect.lean), including in helpers.
  [Restrict](P3GeneralFileRules.lean) both local rule tables to the
  files selected from the request. For each source occurrence require
  one active path, a valid byte range and the dialect computed at the
  original package identifier. Use that origin also for implicit
  operations. Instantiation and call-site metadata never change it.
  Pointer, enumerated-array and map lookup do not acquire relative indexing.
  A missing extension rule leaves the derivation open.
  [Dispatch](P3GeneralMixedRule.lean) on the resolved constructor, before
  checking whether an interpretation is available. A retained Odin
  operation uses its inherited aspect. Use the bounds constructor for
  every index or view, including implicit ones. Classify its receiver
  after native implicit dereference and nominal resolution, preserving
  the original index type. A fixed extent alone cannot distinguish an
  enumerated array. Use the original dialect and the project's
  `--odin-compatible` setting. A generic extension tag cannot override
  the resulting policy. Command and implementation IDs cannot label
  source operations.
* For a promoted field use the [selection path](P3GeneralUsing.lean)
  of the receiver's concrete type. Take direct members and recurse only
  into embedded `using` fields, including implicit pointer indirection.
  Use Odin's `populate_using_entity_scope` in `src/check_type.cpp`
  for the member set, including bit fields and the small-array aliases.
  Check conflicts before use. A `using` statement must be enabled in
  its file and introduces bindings in the current frame. A nearer
  declaration can shadow one. Preserve the original receiver binding.
  Follow each direct selector from the current receiver on every use,
  as in `lb_get_using_variable` in `src/llvm_backend_expr.cpp`. Taking
  an address retains that particular result across later changes.
  Native visibility and addressability still apply.
* [Formation](P3GeneralJudgment.lean) retains each child's result pack.
  At the boundary between two rules use [the resolved source tree](P3GeneralWiring.lean).
  Form its operands in written order after static selection. Compute
  each demand from the enclosing operator and the selected signature.
  Number children from zero within each resolved entry or body. The
  root has position `[]`. Prepend the child index to the parent's
  position, including for implicit operations and untaken arms. For
  example, the two implicit projections of a pair can share every byte
  of source location and have the same type and substitution. Their
  positions distinguish the two fields. [Following the indices back
  from the root](P3GeneralMixedRule.lean) must recover that occurrence.
  Positions identify operations in a fixed tree. Source spans still
  determine diagnostics and lexical scope, and runtime visits use the
  same position on each iteration.
  Record the child's actual type and its role after any conversion
  required there. A load, conversion, splice or discard needs its own
  rule. An assignable map entry need not be addressable. A readable
  address need not be writable. Check the roles and the packs even on
  untaken runtime paths. Match the original occurrences and child
  positions recursively. Use [CheckedForm](P3GeneralNameRules.lean)
  with the source clause of each constructor. The [local rule](P3GeneralMixedRule.lean)
  fixes the input packs, output pack, signature and operation together.
  Each comes from the rule at the original occurrence and specialization.
  Fix the [source equation](P3GeneralSourceEquations.lean) independently
  using those inputs. For each retained occurrence, pass it one child
  term per operand pack, in source order. It must give the prescribed
  operation on those terms, including its timing of effects. Constructing
  a term does not run it. A conditional therefore requires both arm
  equations while executing only the selected arm. The same rule applies
  at an entry and at every matched call. The general substitution result
  still needs a specified equation for each constructor.
  Choosing an operation cannot change a place's permissions. For an ordinary stored name
  use `stored` with the declaration's specialized key, type and permissions
  and the current activation's environment. The resulting location still
  needs a load to yield the stored value. Checking just the erased types
  would allow a read-only place to become writable.
  For a [stored inline place](P3GeneralPlaceUse.lean), use `binding`.
  Find the first slot for the specialized key. Require the captured
  location to have that exact home, declared type and write permission.
  A mismatched slot leaves the equation open. Looking farther out could
  select a different activation. Pass a projection's actual resulting
  location and pack to its consumer. A load reads that location.
  A store also requires write permission, and a mutable address requires
  both permission and addressability. Map entries keep their keyed
  operations. Judge each access on the heap reached at that action,
  preserving the location's original generation through intervening
  calls and right-hand sides. The physical transfer uses the declared
  representation. Apply the [reference metadata rules](P3GeneralInlineBacking.lean)
  when copying a value containing references.
  Only the parent operation decides when to
  evaluate a child. Reuse one resolved form per specialized declaration
  across all activations. Its return boundary delivers the header's
  ordered results as values. These may themselves contain references.
  [Contexts](P3GeneralContexts.lean) distinguish a splice from two
  syntactic arguments and lift the rule to every admitted invocation.
  [Calls](P3GeneralApplication.lean) evaluate supplied expressions in
  written order before distributing the values. Separate omitted
  arguments, type queries and capture of original call-site metadata.
* [Choice](P3GeneralChoice.lean) and [optional status](P3GeneralOption.lean)
  determine which runtime terms run. A value switch cannot fall through.
  Type all retained arms. Do not type inactive compile-time branches.
  An omitted write still participates in result arity. Use
  [place evaluation](P3GeneralPlaces.lean) for destinations and the
  [permission path](P3GeneralPermissions.lean) for writes through aliases.
* Apply [array context and membership](P3GeneralCollection.lean) and
  [arithmetic](P3GeneralArithmetic.lean) after selecting native operations.
  In [comprehensions](P3GeneralIteration.lean) run the filter per visit,
  then each kept key before its value. Copy shallowly. [Table algebra](P3GeneralTable.lean)
  is valid for stable equivalence classes. Otherwise use the [native
  key test](P3GeneralKeyOps.lean) at each operation, even for a key
  compared with itself. Choose a legal order of occurrences, never a
  sorted set of representatives.
* [Checked functions](P3GeneralFunctions.lean) require each reachable
  instance, including all indirect targets at their actual slots.
  A borrow can outlive neither its allocation nor its [ticket](P3GeneralLifetime.lean).
  Follow [each attempted access](P3GeneralHistory.lean), including prefixes
  ending in traps or divergence. On a normal exit settle [named owners](P3GeneralPure.lean)
  after defers and account for [each delivered occurrence](P3GeneralSafety.lean).
  Start at the actual result pack after any required reload. Follow
  `Safety.At` through its reference positions, including repeated
  occurrences of the same allocation. Match those paths in both
  directions with the delivered pack under `Safety.Inventory`. Preserve
  bytes, field offsets and types. Each published occurrence needs its
  own whole owner. It can reuse a whole allocation from this activation.
  At the return boundary of a checked `fn` use [`ReturnFrame`](P3GeneralFunctions.lean)
  before the caller resumes. Preserve existing objects and ownership
  rights, restore loans, pins, callback registrations and external state.
  The new live object keys and new owner keys must each be exactly the
  published allocation roots, counting multiplicity. The generation
  counter may advance for temporaries that no longer exist.
  [Controls](P3GeneralReturnFrameCases.lean) distinguish a legitimate
  temporary from an unrelated allocation still present at return.
  Only checked header-only uses can omit a backing requirement.
  [Contracts](P3GeneralAgreement.lean) apply to every eligible activation
  and the caller continuation. Use the [worker](P3WorkerLoans.lean)
  and [shared-ticket](P3TicketPool.lean) rules for concurrent lifetimes.
  For whole-record loans, [project each backing](P3GeneralWorkerFields.lean)
  from the converted operand with its original authority. Distinguish
  allocation generations and ignore interior offsets when checking
  aliasing. Two read-only fields may borrow the same root. Writes and
  moves require distinct roots. A move also requires authority to end
  each ownership ticket. Check every existing loan before installing
  the group. Reserve one fresh completion token per successful launch,
  even with no backing or when running inline. Finish it only at the
  matching wait or join. Apply the ordinary transfer rule to the returned
  owners. Closing a loan cannot revive a moved alias. Explicit partition
  loans use the original half-open ranges.
* Decide [staging](P3GeneralStage.lean) from the resolved call, reachable
  effects, mode and demand. An invalid required evaluation is an error.
  An unsuccessful host execution cannot be replaced by a runtime call.
  [Bind arguments](P3GeneralFoldSyntax.lean) against the declared interface
  before erasing compile-time inputs. A named argument reflects at its
  original formal index. A positional argument reflects at its written
  ordinal, even if one expression supplies several values. Preserve the
  canonical spelling of the entire invocation. Evaluate each operand once
  in written order, then [place its values](P3GeneralFoldRoute.lean).
  [Place the corresponding type packs](P3GeneralFoldTypes.lean) using
  the same groups. Resolve omitted type arguments against the preceding
  bindings in declaration order. A supplied type bypasses its default.
  A [result query](P3GeneralApplication.lean) checks the converted,
  expanded argument types against the same interface that supplies its
  field names. The resulting type must agree with the lexical binding
  and the specialization key. Type tokens preserve and reflect identity.
  For a computed callback use its declared interface, even if the value
  is unknown. Reject an empty result list. Keep a single result's type.
  For several results use `Application.fields` in order, checking the
  resulting record for legal and distinct names. Unnamed result number
  `i` gets `v` followed by the zero-based decimal index. A blank cannot
  serve as an explicit result binder. This operation needs no callback
  value, argument evaluation or activation.
  [Implicit type arguments](P3GeneralFoldInference.lean) come from the
  formal slot that binds the variable. Follow its type path in the
  original operand before conversion. An alias denotes its target.
  A distinct type keeps its identity unless the pattern projects its
  representation. Repeated positions inside a single callback type
  must agree before conversion. Later arguments may convert to the bound
  type. Check every occurrence in the specialized signature, including
  results. A contextual operand cannot stand in for a missing default.
  At a [named call](P3GeneralNameRules.lean), look up the callee at
  the call's cursor, following aliases at their defining cursors.
  Use [every member](P3GeneralCandidates.lean) of that declaration's
  resolved overload group. A single generic declaration admits its own
  specializations. A directly resolved literal has its one exact key.
  A stored callback uses the declared interface and the captured value.
  Each candidate sees the same written operands. At its [variadic
  slot](P3GeneralVariadic.lean) split the delivered values, even if a
  single expression also supplied a fixed parameter. Use the first
  rest operand for element inference and Odin's ordinary variadic
  packing on the converted elements. Keep a spread or named slice
  intact. An omitted rest takes its declared nil default. The original
  spelling still supplies caller metadata. Use that same projection
  for inference, ranking and entry to the selected body. Charge each
  positional rest operand once, including a single spread. Charge
  a named slice as a regular argument. [Cases](P3GeneralVariadicCases.lean)
  also distinguish a missing value from a missing argument.
  An omitted ordinary argument needs a default on that exact parameter
  before scoring. A supplied expression whose value is only known at
  runtime still fills its slot. Caller metadata has its own source.
  [Overload ranks](P3GeneralFoldRanks.lean) reverse the ordering of
  applicable scores, including ties. Score each actual once. Discount
  synthesized defaults, account for variadic positions and use the
  specialization and target-feature adjustments of the selected Odin.
  An unresolved condition leaves the selection open. A tied best score
  between distinct candidates is ambiguous. Apply the [same eligibility
  requirements](P3GeneralFoldCall.lean) before reporting ambiguity and
  before choosing a procedure. Determine the signature before looking
  for a body. For an [installed operation](P3GeneralServiceCall.lean),
  use the same declaration and specialization. If this instance has a
  retained body, invoke it even if the catalogue also lists a primitive.
  Otherwise only the primitive for this exact instance can apply.
  Route the winning instance's defaults, metadata and captures into
  the call.
  A callback uses defaults from its declared type. Ordinary defaults may
  change under conversion. Locked `:>` positions and targets must agree.
  A [read-only callback](P3GeneralParameterUse.lean) accepts a matching
  declaration or a fixed target whose corresponding parameter is a
  verified reader. Follow writes through aliases and callees. An unknown
  use or an explicit `#mut` requirement rules out that inference. A
  reassignable callback must carry the guarantee in its own signature.
  This conversion leaves nested signatures and all other types intact.
  A read of a non-nil callback supplies its implementation key. Use that
  key for the enclosing constants, other specialization arguments and
  body lookup. In particular, copying a callback before reassignment
  preserves its old target. The declared interface continues to supply
  caller information for both values. [Several assignments](P3GeneralFoldCall.lean)
  compose with the same argument and entry rules via `afterWrites`.
  The same formal slots receive the same values in a normal call and
  a staged call on known operands. Only omitted slots receive defaults.
  Classify each [public input and result](P3GeneralFoldLayout.lean)
  recursively in the direction in which it crosses the host boundary.
  Native fixed scalars include explicit-endian integer and float types,
  complex numbers and quaternions. A named enum or bit set keeps its
  identity for overloads and uses its underlying integer layout here.
  Starting at depth zero, count one edge per field, variant or element
  type. Neither resolving a name nor visiting a sibling adds depth.
  A path of 25 edges exceeds the [public limit](../../docs/purity-diagnostics.md#limits-of-the-contract)
  even through a recursive slice with no current elements. Missing
  layout evidence alone cannot establish such a path. [Examples](P3GeneralFoldLayoutCases.lean)
  cover both sides of the limit. A fixed-capacity array result stores
  its length and elements inline. Only live elements contribute values.
  Its element type determines any need for separate backing.
  A known pure callback can enter even inside a record. It cannot be
  serialized as a result. A dynamic array may leave as owned backing
  but cannot enter as a public argument. The rule concerns the outer
  host call. It does not prohibit local storage or internal helper calls.
  At a checked indirect call, include every target dispatched from an
  admitted entry, using the full key saved before evaluating actuals.
  [Track the active declaration](P3GeneralFoldActive.lean) on the
  ordinary execution prefix. Entering a body pushes its complete key.
  Leaving its caller frame pops that key. Running a defer leaves it
  in place. Keep the actual storage and continuation even in recursion.
  A nil trap reaches no callee. An unresolved unchecked call still
  blocks staging.
  Derive the [position of a request](P3GeneralPlacement.lean) from the
  surrounding resolved expression. Read the path from outside in. Strict
  subterms inherit the current position. A query of an operand's type
  disables execution throughout that operand. For a lazy right operand,
  a branch body or a loop body and post, enter only on the appropriate
  truth of the guard. Test each later switch label after all prior
  labels miss. Static selection happens first for `when` and `#switch`.
  An unknown runtime guard keeps ordinary optional calls at runtime.
  A required computation still runs in every possible arm. The guard
  retains its own effects. The command contributes the evaluation mode
  and the target from the installed Odin target table. For
  [target selection](P3GeneralPlacement.lean), take the native flags
  of the parsed command, excluding program arguments and tool operands.
  As in Odin's `src/main.cpp`, accept one or two dashes and either
  `:` or `=` before the value. Compare the value against `named_targets`
  in `src/build_settings.cpp` ignoring ASCII case. An absent target
  selects the host. Reject an unknown, empty or repeated target.
  Use the chosen entry's OS and architecture for the host comparison.
  Keep the entire target entry and other native options for layout,
  ABI, feature selection and cache identity.
  For [compile-time choices](P3GeneralGuards.lean), use the same
  required calls to compute the selector once and each reached label
  once. Feed the result and its reachable storage to the next operand.
  A match skips later labels, including those sharing its body. A
  nonconstant guard or failed required call ends selection at that
  occurrence. A successful explicit call under `#runtime` can supply
  the surrounding guard only in override mode. Continue with the
  selected declarations or expression under the original scope.
  Inherit both native [local `when` scopes](P3GeneralLocalWhen.lean).
  In Odin's `check_collect_entities` install the list's unconditional
  declarations first, then visit conditional declarations in source
  order, descending into the selected arm before the next sibling.
  Use the constants installed so far for each collecting guard.
  In `check_when_stmt` use the complete local constant scope and
  the variables introduced before the statement. Use this second
  condition to select statements. The two scopes can give different
  answers. With outer `x :: 1`, a local `when x == 1 { x :: 7 }`
  introduces the constant 7, so the statement check sees `x == 7`.
  Both lookups use [the ordinary cursor](P3GeneralCatalog.lean).
  Keep the two native judgments separate from execution of a required
  host call. They do not authorize a second execution of that call.
  For a [resolved request](P3GeneralFoldCall.lean), follow the argument
  and capture references through the static store. Check the declared
  effect summary against [the resolved body](P3GeneralFoldFootprint.lean)
  and [attempts reachable from entry](P3GeneralFoldEffects.lean). Collect
  dependencies from every retained child before following call edges.
  A runtime test retains both arms. A compile-time choice retains just
  its selected arm. A known callback contributes a call only where invoked.
  An unknown runtime target cannot justify staging. Local slot creation
  is distinct from allocator traffic. Ordinary automatic evaluation requires
  a proof of no allocator traffic. Only override can ignore a barrier.
  Use every entry allowed by the prepared source interface and every
  standalone invocation allowed by the specialization. The former uses
  the same linked declarations as the terminal build, run and vet
  rules. For the latter, hold the substitutions and captures fixed.
  Range over all actuals of the converted formal types in declaration
  order, with the caller's permissions and lifetime obligations. Include
  legal aliases, nil where permitted and every compatible callback
  target. Do not restrict this range to actuals seen at runtime.
  The proposed host invocation must itself occur in the entry domain.
  The [effect relation](P3GeneralFoldFootprint.lean) takes public starts
  from the prepared interface. Its standalone entries must equal the
  [input domain](P3GeneralEntry.lean) on the same linked machine.
  At each active procedure declaration take every `contract` member
  of its attached attributes in lexical order, independently of other
  members and groups. Retain the original span of each clause and
  bind names as identifiers, including names shadowing built-ins.
  Check the original member ranges against the file and binder and
  the clause ranges against their member. An unknown or malformed
  group cannot be discarded. Zero groups
  means no explicit contract. Require exactly one nonempty group
  otherwise. [Use this one list](P3GeneralFoldFootprint.lean) for all
  substitutions and all calls through aliases, even when checking an
  unused procedure. The example reader's limited `Node.id` predicate
  does not determine the set of legal names.
  Derive the [contract interface](P3GeneralContractPorts.lean) from
  the specialized parameters and results using the same nominal layouts
  as inference. Omit scalar fields and visit slice fields in declaration
  order. Qualify each relative field path with the parameter name for
  clause lookup. Use the relative path and shape to recover the actual
  storage within the operand. Equally shaped siblings can have
  independent owners. A single direct slice result is implicit. Qualify
  a result field or tuple component with its result name. A transfer
  guard must name the sole Boolean result. [Controls](P3GeneralContractPortCases.lean)
  distinguish missing fields, incorrect guards, argument aliases and
  result paths.
  Resolve written ownership clauses and rule out writes through `#ro`
  before ranging over inputs. A conditional transfer requires an owner
  on entry regardless of its eventual result. Only the input obligations
  constrain entry. Check the promised results and cleanup on execution.

  Interpret [each converted operand](P3GeneralAdmission.lean) at its
  instantiated type in the same caller heap. The inherited layout fixes
  the native representation, active fields, routes to slice backings,
  nested procedure values, and contract projections for that type.
  [Typed projection](P3GeneralAdmission.lean) starts from the converted
  operand. Follow a nominal type's definition at the same route, select
  a record field by its original identity and a union field only when
  selected. Use each fixed array index and only the initialized prefix
  of a fixed-capacity value. Through a live slice or dynamic header
  visit the backing and each initialized item. A nil or unavailable
  backing contributes no items. A header still has a permission route.
  The native image supplies one immediate typed storage edge for
  indirection and opaque containers. Take finite paths through all such
  edges, including shared and cyclic storage. For a composite operand
  require exactly the resulting slice routes and callback values with
  their signatures. A direct procedure operand uses the same callback
  check at its root. The [controls](P3GeneralEntryCases.lean) include
  a named callback in the second slot of an array, nested slices,
  empty arrays and unions with no active field.
  Project the original windows, rows and stored owners with their
  current permissions and original tickets. For a projection at path
  `p`, the argument's permission at relative route `r` comes from the
  caller at `p ++ r`. A shallow copy may renew authority over its own
  header. It cannot renew authority through a backing edge. Retain the
  original access path for lifetime checks. For example, passing
  `record.items` to a slice parameter checks element permission at
  `[backing]` in the argument, even when the origin includes an extra
  field. Do not renew a ticket on entry. Literal payloads and caller locations carry their own lengths.
  A checked header-only use can accept stale backing only if no prefix
  attempts to access it, even via another argument. The same callback
  encoding must select the same target at dispatch, including nil.
  Faithful native layouts and the resolved body-use graph remain
  premises at this boundary.
  Combine the storage requirements of the [result fields](P3GeneralFoldLayout.lean).
  The general job machine transports the helper's final state. At a
  Thor expression boundary use [the source continuation](P3GeneralContinuation.lean).
  Pass only the answer and the current cells reachable from its roots.
  This preserves every reference path without passing ownership tickets,
  unrelated scratch storage or other helper state to the parent.
  A statement passes no roots. Apply `#runtime` when deciding whether
  the parent can use the answer during compilation.
  [Resolve library operations](P3GeneralFoldOrigin.lean) at the defining
  occurrence, including through aliases. The effect graph and ordinary
  evaluation must agree on the same primitive and specialization.
  An argument consumed within a required computation may have backing.
  For example, `n :: #run head(#run row())` can produce an integer from
  a slice even though `xs :: #run row()` cannot publish that slice as a
  constant. No runtime buffer is created for the intermediate argument.
  [Delivery](P3GeneralFoldResult.lean) gives a runtime use fresh owned
  backing even when the same reply is reused. Interpret
  [exact numbers](P3GeneralExact.lean) before formatting. A [format field](P3GeneralFormat.lean)
  has ordered evaluation, rendering and cleanup. Native conversions use
  the selected formatter at that field, including its side effects.
* For [formatting destinations](P3GeneralFormatDelivery.lean), evaluate
  arguments in written order. Use the explicit allocator when provided,
  otherwise the current allocator. Pass it through rendering, the final
  copy and scratch disposal. Use the ordinary allocator call including
  its effects, errors and release policy. A scratch view that aliases a
  growing destination must be saved before growth. Allocating success
  requires an exact-sized fresh owner still live after cleanup, or empty
  text for an empty result. A failed allocation in interpolation traps.
  `try_string` instead returns empty text and its allocator error.
  Keep the caller's original registry. At native dispatch use
  `fmt_arg` or `fmt_value` from the pinned `core/fmt/fmt.odin` with the
  actual type ID, verb, writer and current flags. A registered callback
  returning false continues with `fmt_bad_verb` in the resulting state.
  For a writer use its actual accepted prefix in bytes, including on
  error. Writes use the caller's live access path and byte range. Pass
  a short count to the API's error handling. Any returned view stays
  borrowed. A helper requiring complete output cannot report a short
  count as success.
* Resolve [basic services](P3GeneralServiceCall.lean) by declaration and
  specialization, including through aliases. Take the original library
  sources from the selected input, before translation. A retained body
  uses the ordinary call rule even if a primitive with the same identity
  is registered. Use a native primitive only for a known native operation.
  A missing source rule cannot justify such a choice. The [value
  properties](P3GeneralService.lean) are insufficient for effectful calls.
  * For `fmap` and `filter` take the slice descriptor once. Load each
    element by value immediately before its callback. Keep that shallow
    value on a true predicate. Read later elements from the then-current
    backing. Apply allocation, append, shrink, fallback and release in
    [the source body's order](../../runtime/basic/basic.thor).
  * `sorted` copies before calling `core:slice.sort_by` on the copy.
    Follow the pinned `core/slice/sort.odin` algorithm. Compare the two
    copied operands in reverse only after a false first comparison.
    Preserve both calls' effects, including writes via unrelated aliases.
    `orderedCopy` describes a result for a fixed ordering. It cannot
    supply a comparator's effects or determine the order of ties.
  * For [zip](P3GeneralZip.lean) apply the pinned `soa_zip` checker in
    `src/check_builtin.cpp` to resolve the row and element types.
    Evaluate the arguments in written order. Bind the resulting
    descriptors by direct field name or entirely by position. Without a
    selected row, positional fields are `_0`, `_1`, and so on. Capture the
    shortest extent and a borrow of each original column. Replacing the
    caller's slice header cannot retarget this borrow. Follow the same
    access path, epoch and permission on every use. See the
    [reordered-column discrepancy](#reordered-columns).
  * For `pmap`, select the callback and the job expansion before dispatch.
    Use the [worker rules](../../runtime/parallel/README.md) and
    [native scheduling operations](../../runtime/parallel/native/workers.odin).
    Preserve each worker's context, nested serial execution, serial
    fallback on scheduling allocation failure, caller execution of
    unlaunched chunks, and joins before return. Schedule freedom does
    not change the result index of any job. Output allocation failure
    cannot become a successful serial fallback.
  * Scoped arenas capture the parent allocator at creation. Use ordinary
    deferred cleanup on scope exit. Apply the [graph rules](P3GraphTopology.lean)
    and [native API](../../runtime/graph/api.odin) to deep copies and
    frees. A discovery error frees no targets. Release errors can leave
    partial cleanup. For hashes use the [logical value rule](P3ValueHash.lean)
    with the [selected native operations](../../runtime/hash/api.odin).
    Keep native traversal, temporary storage and errors observable.
* Compose [source checks](P3GeneralChecking.lean) in pass order. Omit
  inactive compile-time branches, retain both runtime arms for checking,
  and collect independent causes in traversal order within a pass.
  A failed prerequisite blocks its dependants. The first invalid
  declaration or forbidden use stops the attribute pass. All commands
  use these causes or those from required execution. Remap the primary
  range and each note through its own files. A missing derivation
  supplies neither a successful check nor a rejection.
  [Policy](P3GeneralPolicy.lean)
  separates optional notices from errors, follows source locations and
  checks edit eligibility across configurations. The ordinary commands
  use the same source transition system. Compare [observations](P3GeneralObservations.lean)
  under the same inputs, including on [cache reuse](P3GeneralReuse.lean).

For the inherited call operations use Odin revision
`8169255b97b85d6a08691d99764f51fb01f92b5a`. Form the candidate set
from the visible declarations before scoring. For each member, the
precondition check takes the original call site, written operands and
spread flag. Only a definite native mismatch discards a member.
Missing evidence leaves the call open. A successful match still has
to satisfy the declaration's `where` clause.

Use [the ordered clause rule](P3GeneralWhere.lean) for
`evaluate_where_clauses` in `src/check_expr.cpp`. Take the comma list
from the original declaration. Enter its lexical scope with the candidate's
substituted signature, type identities and constant bindings. For each
reached clause use `check_expr` on that whole expression, composing
embedded Thor operations at their own occurrences. For example, type
membership compares exact identities, and a constant interval uses the
original endpoint comparisons. Preserve grouping, including native
Boolean operators inside a single clause. Advance only on a constant
Boolean true. A definite failure stops this candidate. Keep the native
diagnostic policy of the enclosing call or type instantiation. An empty
list succeeds. An unknown list or missing evidence for a reached operand
leaves the selection open. No runtime argument is evaluated. Feed the
derived result to the proposal for this exact header before ranking.

For each declaration
use `check_unpack_arguments` on the original expressions and resolve
contextual operands against that declaration. Use
`determine_type_from_polymorphic` in `src/check_type.cpp` on the declared
pattern, actual operand and preceding bindings. Use
`check_call_arguments_internal` and `eval_param_and_score` in
`src/check_expr.cpp` with the resulting signature, operand mode, type,
constant value, parameter flags and target. Retain only successful
conversions. Use `matched_target_features` for that target and the
procedure's declared features. The [ranking rule](P3GeneralFoldRanks.lean)
takes the type evidence, distance, original operand and resulting value
together from each of these native checks. Match the original value at
every distance, even when the conversion changes its representation.
Two operands with the same cost cannot exchange replies just because
both are known. Keep unknown inputs unknown. These conditions check
the use of a native reply. The native rule supplies the conversion
itself. Give a positional rest element its element
type and a named or spread rest its slice type. Convert the value pack
of each original expression under that candidate before packing.
Keep the source text and value availability fixed. An exact match
preserves the original value. Candidate comparison never reruns an
operand. Only the winning view supplies activation values.

For inherited storage layout, use the same target settings and Odin's
`type_size_of`, `type_align_of`, `type_set_offsets` and `type_offset_of`
in `src/types.cpp`. Follow the specialized type through named types,
keeping its identity for overloads. Use the tag and variant layout for
a tagged union. Padding and inactive variants supply no typed fields.
Take the fields, elements and represented references of the actual value
at those offsets. Preserve each reference occurrence, including repeated
references to the same allocation. Traverse initialized contents using
the logical header and its current backing. Do not load storage just
to identify a header. For callbacks use the declared signature and the
actual procedure value, including nil. These are constraints on the
operand facts. The callee's desired outcome cannot supply them.

For native expression contexts, use the same revision of
`src/check_expr.cpp`. Enter with `check_expr_with_type_hint` on the
resolved occurrence and enclosing expected type. Use `check_assignment`
and `convert_to_typed` for untyped operands, `check_cast` for an explicit
cast and `check_is_assignable_to_with_score` for ordinary assignability.
Retain constant representability, operand mode, target widths, nominal
identity, broadcast permission and union choice. A failed conversion
eliminates that candidate. Only failure of the enclosing selection
rejects the call. Independent reconstruction of the native checker
from raw syntax is outside this relation.

For caller text use the original syntax tree and Odin's
`ParameterValue_Expression` rule in `src/llvm_backend_proc.cpp`.
Apply `expr_to_string` to the whole invocation or the selected
unexpanded operand. A named argument contributes its value expression
alone when selected by name. Generated helper calls never supply
caller text. A Thor extension keeps its source operator and operands
when printing the corresponding expression.

The [package proof](P3GeneralPackage.lean) constructs both call tables.
A selected body must supply its header's result pack, under every
matching activation. This includes callable bodies never reached by a
test. The [request proof](P3GeneralReference.lean) follows input queries,
discovery and host jobs to such a program. On a valid outcome, the
memory model used by vet is the one induced by the selected commands.
[Wiring.prepared and Wiring.covered](P3GeneralWiring.lean) supply the
entry and body premises of `Package.commands` from these same forms.
The input forms must come from source resolution. Consistency between
two invented forms would give no evidence about the source.
[Request plans](P3GeneralRequestPlan.lean) use the same formation rule
for every admitted entry and the same declarations for every activation.
Check prerequisites before scheduling. Use the compile-time mode and
debug setting of the projected request for the entire job sequence.
Install the selected package at the reached terminal, retaining the host
effects. Vet observes the resulting machine over the full entry domain,
including paths absent from a particular launch.
[Tests](P3GeneralReferenceCases.lean) exercise a cross-declaration call
and distinguish different replies to the same request.

These are general definitions with premises. The Lean interfaces for
native operations, layout, callback targets, effect summaries, typed
source fragments and all relevant entries still need independent
instantiation. In particular, supplying an arbitrary fragment dictionary
can describe an entirely different language. The composition theorem
cannot establish the dictionary's correctness. A negative test that
changes a dictionary or delivery checks the stated distinction, never
completeness. [Coverage](P3GeneralOutcomes.lean) for raw input still
requires independence of any fallback source interpretation.

#### Target spelling disagreement

With a four-byte `int` assertion, Odin and Thor check accepted all five
spellings in `test_native_target_spellings`. On this Mac the canonical
`-target:linux_i386` also produced a Linux i386 vet report. With
`--target:linux_i386`, `-target=linux_i386` or `--target=linux_i386`,
vet reported the Mac host. Mixed case in the value survived in the vet
label. The comparison establishes a reporting discrepancy. It leaves
the effect on analysis and code generation open. Use the one selected
target for the whole request. Revisit the production flag handling at
correspondence time.

#### Reordered columns

The following comparison checks the name rule independently of the
compiler. In `test_zip_context_and_captured_headers`, change only
`basic.zip(x=col, y=b[:])` to `basic.zip(y=b[:], x=col)`. The expected
row type is `#soa[]Row` with `x, y: int`. The assignments must keep
targeting the same backings. Both calls should print `2 15 15 15 8`.
Direct Odin with `soa_zip` and Thor with `basic.zip` both printed
`2 18 5 5 8` in the second case under all three profiles.
The pinned Odin checker matches the contextual fields by name.
`lb_soa_zip` in `src/llvm_backend_utility.cpp` stores pointers by
argument position. This is an open discrepancy. [The model
control](P3GeneralZipCases.lean) rejects the swap independently of
both executables. The ordinary command test uses declaration order.

### From input to the ordinary command obligations

[Surface](P3GeneralSurface.lean) uses source bytes and the ordinary
platform profile. It uses original spans, expression grouping and
precedence. [Headers](P3GeneralHeaders.lean) form one typed table before
checking any body. The reader maps recognized declarations
to [fixed typed trees](P3GeneralTyped.lean). The case for an ordinary
main supports direct calls across files, recursion, local initialization and assignment, integer and boolean expressions, selected conditional forms,
returns, defers and printing a single value. [Floating](P3GeneralBinary.lean)
includes nearest-even conversion and default decimal display. Its
stability proof checks rational round-trip of the selected candidate.
[Untyped arithmetic](P3GeneralUntyped.lean) uses mathematical constants
through unary signs, sums, differences, products and comparisons.
Locals, arguments and results share the same type vocabulary.
An explicit type can convert a constant after combining its operands.
It never converts a mismatched typed term. The fixed interpretation
covers finite binary16, binary32 and binary64 constants, including
forwarding through direct calls.
Arbitrary typed floating arithmetic remains open.
A failed match, missing type rule or exhausted evaluator supplies no
verdict. The selecting reader never uses the test execution budget.

[Surface.duties](P3GeneralSurface.lean) lifts a successful deterministic
execution to an allowed finite observation and vet safety over all
initial inputs. [Cases](P3GeneralSurfaceCases.lean) exercise actual
build, run and vet requests from the [two-file program](fixtures/linked-recursion).
This is a statement about source requirements. The concrete
interpretation fixes its operations, while API, required observations
and the validity of the restricted elaboration still need review.
The general domain also admits operations from supplied dictionaries.
A proof for that domain cannot substitute for a fixed interpretation.

Use `python3 -m verification.phase3.definition_audit --json` for
[the coverage review](definition-review.md), including unresolved
obligations, exact restriction categories and case-to-rule links.
A missing binding for a legal program keeps the coverage goal open.
Single decimal literals and constant sums work in the fixed reader.
The [typed-signatures](fixtures/typed-signatures) case checks direct
calls and results for int, bool and f64. [Native widths](fixtures/native-widths)
includes f16 and f32.

[Fixed arrays](P3GeneralValues.lean) distinguish materializing a copy,
access through a borrowed window and overwriting storage in place.
[Operands](P3GeneralOperands.lean) apply the element type at each level.
For the default 64-bit Odin convention, a fixed array passed by value
captures its contents when its argument is evaluated. This applies on
both sides of the 16-byte ABI boundary. A separate mutable slice argument
can change the original array while the captured value stays unchanged.
The rule concerns ordinary
addressable locals on the modeled targets. It does not cover packed
fields, alternate conventions or a forced by-value flag.
[Examples and proofs](P3GeneralFixedCases.lean) distinguish computed
values from forwarded storage, evaluate a changing index before loading
the selected item and preserve an earlier view after a whole-array write.

[Plain records](P3GeneralRecords.lean) reuse the native offset and
alignment rules for a single package of integer, boolean and nested
record fields. Resolution iterates over the remaining type declarations
only while they shrink. Field evaluation follows the source order,
placement and display follow the declared layout. Reads, nested writes
and copies share the ordinary memory model. [Tests](P3GeneralRecordCases.lean)
include a later alias, a second file and an access through an array.
Pointer cycles, foreign layouts, user formatters and general imports
remain outside this reader.

[String fields](P3GeneralTextHeader.lean) store a two-word header,
including when the literal itself is exactly sixteen bytes. Inline bytes
use a read-only backing keyed by the initializer site and contents. A
runtime header keeps its original allocation. [The codec](P3GeneralTextHeaderProofs.lean)
checks the whole header. A projection preserves offset, generation and
length without creating a second owner. [Writing then projecting](P3GeneralWriteProofs.lean)
recovers a complete value for any fitting offset and any positive
pointer width when the written references are intact. Length uses only
the header. Display and comparison require the backing to remain live.

[Examples](P3GeneralTextHeaderCases.lean) combine aliases, keyed fields,
swaps, deferred arguments, arrays, integer views and formatted strings.
[Negative cases](P3GeneralTextHeaderLimits.lean) check the failing access
after cleanup, independent of the command's reported diagnostic. The
[original return case](fixtures/caption-return/main.thor) now uses
[delivery of a single pure record result](P3GeneralAggregateDelivery.lean).
A field containing a string or an integer slice can take ownership from
a fresh expression, a local binder or a checked call. The rule checks
both sides of a branch. [Promotion](P3GeneralPromotion.lean) gives
repeated occurrences their own backing when the result reaches the
caller. Local copies and procedure returns still share their backing.
Only lexical retirement is allowed on the pure return path. Multiple
managed results, arbitrary result-changing defers, mixed exact numeric
and managed fields, and fixed arrays of owners remain open.
[Proofs](P3GeneralAggregateDeliveryProofs.lean) connect fresh copies to
independent lifetimes and check both branches of a pure body.
[Source cases](P3GeneralAggregateDeliveryCases.lean) compare pure returns
and procedure returns after a write. [Controls](P3GeneralAggregateDeliveryLimits.lean)
require failures to occur at the affected reads, writes or releases.

[Text rules](P3GeneralTextCases.lean) apply byte-level repetition to
compile-time values only. A `::` binding preserves the constant
through subsequent operations. A `:>` variable is still a runtime
value. Direct output preserves the original bytes, while strings in
arrays are quoted. Quoting uses the December SDK's printable Unicode
categories for strings, record fields and formatted output. The
[generator](unicode_print.py) reads Unicode data from the SDK. The
[pilot](test_pilot.py) checks every change in membership against the
native classifier, including the supplementary planes. The checks include
zero repetitions, invalid counts,
the 16 MiB bound, byte and Unicode escapes and a string argument.

[Result packs](P3GeneralPackCases.lean) use a single producer for a
forwarded call. The caller binds all returned values before creating
the new locals. Named outputs have initialized slots in the callee.
The slot values are saved for the caller before unwinding. Native
source checks disallow direct assignment to a named result in a defer.
A compound update can affect what a later defer sees. A read in a
deferred call is legal. `fromFiles` connects every tested
pack case to the ordinary commands with the same access judgment.

[Iteration](P3GeneralCycle.lean) fixes the collection once and reads
its elements in order. It distinguishes a changing upper bound from
a captured initial index. The [tests](P3GeneralCycleCases.lean) cover
break, continue, deferred work, a return through a loop, integer
endpoints, and a compound update through an index with effects.

[Switches](P3GeneralDecisions.lean) keep tests in textual order,
including a default in the middle, and preserve a statement's
fallthrough across that default. Value arms accept a result pack
or a single call supplying that pack. Only an ordinary assignment
can skip all stores after address capture. The [tests](P3GeneralBranchCases.lean)
include effectful endpoints, loop transfers and a rejected fallback.
Odin's non-enum duplicate check registers the lower endpoint of an
integer range and its upper endpoint only for inclusive ranges. The
older `Choice.ranges` lemma describes a stricter subset. Applying
disjointness to every ordinary range would exclude legal programs.

[Argument placement](P3GeneralRoutes.lean) fixes the arity and lookup at
every position of a successful call. [Source cases](P3GeneralActualCases.lean)
cover typed and inferred constant defaults, name order, ordinary and
locked expression metadata, and the difference between an omitted
argument and its effective value. The capture printer supports the
scalar syntax of `Calls.Capture.render`. Other syntax, full locations,
varargs, nonconstant generic defaults and indirect calls require separate rules.
[The outstanding control](P3GeneralPending.lean) is checked in both
reader orders independently of these positive examples.

[Formatted strings](P3GeneralDisplay.lean) evaluate field expressions
at their source positions before joining the rendered pieces. The
[resulting text](P3GeneralRendered.lean) carries storage identity through
copies. Access to the payload checks that identity. Reading its length
uses only the header. [Examples](P3GeneralDisplayCases.lean) exercise
default calls, lazy branches and scoped, explicit and temporary release.

[Returned text](P3GeneralDisplay.lean) retains the selected result across
ordinary and implicit returns. A pure function can produce text with
interpolation, `strings.clone`, the empty string, or another checked
function. The [delivery judgment](P3GeneralDelivery.lean) inspects the
retained alternatives, including those skipped at runtime. A named
allocation must be transferred through the same header or paid for by
explicit or scoped cleanup. A direct alias shares that duty. Reading
the header length does not copy its payload. Formatting a field and
cloning text instead read the source bytes before creating a new
result. Temporary formatted inputs to checked calls remain live through
the call and are released during unwind.

[Host evaluation](P3GeneralHostScalar.lean) reads the result and releases
the live host window before publishing the bytes. [Proofs](P3GeneralLabelProofs.lean)
cover that transition, invalid reads, selection, aliases and cleanup.
[Command examples](P3GeneralLabelCases.lean) include `switch_comparisons`
and [controls](P3GeneralLabelLimits.lean) change which owner survives,
whether a branch borrows or releases storage, and the expected output.
This sufficient check leaves arbitrary alias joins, reassigned headers,
multi-result text owners, general temporary escape and allocator failures
open. The wider formatting and ownership rules remain incomplete.

[Boolean optional results](P3GeneralFallback.lean) bind every component
under its own temporary and branch on the final value once. Discards
select which values enter the assignment and match positions in the
default list. Failure evaluates the retained defaults, propagates the
flag before caller cleanup or traps at the original source site.
[Tests](P3GeneralFallbackCases.lean) include an all-discarded assignment,
a named prefix seen by defers and the exact expression in the panic.
Other status types and cleanup of owned payloads require further rules.

A literal zero-length string has no release action. An allocated
window remains subject to ownership checks even when its byte count
is zero. [Agreement tests](P3GeneralLabelLimits.lean) use the same input
in both readers and distinguish an ordinary borrowed literal.

[Integer slice sorting and parsing](P3GeneralSequence.lean) use the
selected SDK identities in each source file. The default signed sort
makes a fresh copy, observes the live input, preserves duplicates, and
leaves all aliases of the input unchanged. An empty range needs no
read. The argument may be a protected view. Custom comparators and
allocator arguments have different effects and remain outside this rule.

For `basic._int`, base zero selects decimal or a lowercase radix prefix
after an optional sign. Explicit bases 1–16 use no prefix. Underscores
are skipped and at least one digit is required. An invalid digit or
overflow returns the previous signed accumulator and false. A single
value binding keeps that prefix. Destructuring and `or_else` retain
the status. Named operands run once in written order before placement.
[Proofs](P3GeneralSortProofs.lean) establish the signed permutation,
the stored word representation and the range of partial values.
[Command cases](P3GeneralSortCases.lean) exercise two file-local import
environments in `imports`. [Controls](P3GeneralSortLimits.lean) cover
unauthorized names in a sibling file, wrong argument placement, result
arity and deliberately corrupted observations.

[Ordered reductions](P3GeneralExtrema.lean) preserve the element type
across scalar seeds, nonempty fixed expansions and a final slice spread.
Only that last form can supply a status. When a single producer must fill
two slots or feed an optional operator, its status is retained. With
several expressions, each can independently discard the status. A call
with no candidates yields the element zero and false. A seed counts even
when its value is zero. String comparisons read current bytes and return
the selected header. Non-addressable literal spans hold the captured
elements, including text headers. The integer window path continues
to check the actual backing at the read.

[Proofs](P3GeneralExtremaProofs.lean) cover order, arity, signed zero and
the extremal bound for arbitrary nonempty signed platform integer inputs.
[Command cases](P3GeneralExtremaCases.lean) include mandatory initializers,
typed limits, forwarding, discarded results and effectful expressions
under an unevaluated type query. The [controls](P3GeneralExtremaLimits.lean)
keep mismatched types, invalid shapes and deliberately changed outcomes
out of the accepted cases. Enum and distinct types, aliases of builtins,
general writable slices of other element types and nonfinite values need
further rules.

[Sequence membership](P3GeneralSearch.lean) accepts fixed arrays with
integer, Boolean or string elements and integer slices. All elements
of a literal have been evaluated when the search begins. A captured
slice supplies each comparison from its current backing, in order.
String comparisons inspect live bytes. [Interval and power tests](P3GeneralSearchCases.lean)
exercise endpoint effects, maximum inclusive bounds and the precedence
of integer power over prefix signs. Dynamic containers, custom key
semantics and floating powers are outside this particular reader.
The [numeric rule](../../docs/language-rules.md#expr-power)
for a floating power uses the pinned `core:math.pow` operation at the
common operand width. Evaluate base then exponent once, irrespective
of the sign of the exponent. Convert the result back to the common
operand type, including a distinct type. Integer exponent checks apply
only when the common type is integral.

The [number rules](P3GeneralNumeric.lean) separate exact values from
their mutable local owner slots. A zero has no backing. A nonzero
slot owns a logical digit buffer. Replacing it retains a new value
before releasing the old one. A pointer operation requires a writable
local slot. A by-value parameter supplies only a mathematical value.
[Checks](P3GeneralBigProofs.lean) exercise the size codec, zero, failure
atomicity and storage order. These rules abstract over limb layout and
native scratch allocation. They do not predict the physical number
of allocations or prove the allocator succeeds.

[Numeric expressions](P3GeneralOperands.lean) distinguish fixed native
widths, platform integers and untyped literals. A typed native operand
requires explicit conversion. Signed division truncates toward zero
and `%%` follows the divisor. `Rational` can supply an exact context for
the whole expression. [Command examples](P3GeneralBigCases.lean) cover
both widths and signs, materialized generic results, named argument
order, status results, properties and cleanup. [Negative controls](P3GeneralBigLimits.lean)
include mixed domains and writes through read-only properties. The
[installed-package list](P3PackageSyntax.lean) identifies package
directories. The `thor:big` projection is deliberately partial and
does not grant wildcard access. A path rebound in the project resolves
against its own collection. [Record initialization](P3GeneralEmbeddedProofs.lean) retains numeric
members independently and whole-record copies share the original
generation. Local record names keep the original declaration site.
[Source checks](P3GeneralEmbeddedCases.lean) cover field routing,
returns, views, read-only projections and swapping two fields.
[Controls](P3GeneralEmbeddedLimits.lean) require a reachable failed
access for each stale read or second cleanup. The exact number uses
one logical ticket within its full 64-bit ABI footprint. Support for
arrays of owners, arbitrary aggregate types and general source
rejection remains open.

[Exact number fields](P3GeneralDecimal.lean) share the decimal scale,
ties-to-even, grouping and padding rules with the other definitions.
[Field evaluation](P3GeneralNumericText.lean) uses the number captured
before its width operand. An out-of-range width is a trap at that
operand. Static validity and [mathematical conversion](P3GeneralNumericFields.lean)
agree for exact numbers, before resource limits. See the
[programs](P3GeneralNumberCases.lean) and [controls](P3GeneralNumberLimits.lean).
Float fields, character verbs and registered aggregate formatters
still need independent connections to the source reader.

[Local host requests](P3GeneralLocalHost.lean) reuse the package
initializer's interpreter. The call graph includes every retained
branch. Type formation starts with no caller storage. Constant values
and compile-time bindings can enter through their literal expression
trees. Nested requests use the same rules. A cycle or an exhausted
search produces no result. Successful execution requires an empty
output trace, unchanged shared state and a single reference-free
result. An exact result must re-encode to the same type and bytes.
The target reconstructs a fresh owner when it binds that value.
[Source cases](P3GeneralLocalCases.lean) include ignored loop positions
and a pure callback. [Controls](P3GeneralLocalLimits.lean) record a
checker disagreement on repeated integer conversion. This reader
covers direct requests with scalar and exact results. General effects,
aggregate results and rejection diagnostics remain separate work.

The [control tests](P3GeneralFlowCases.lean) combine these rules. A
three-clause loop scopes the initial binding through its post action.
A continue runs the post after cleanup. A break or return bypasses it.
Multiple printed arguments run before rendering begins. A switch can
skip the store or supply a partial discard mask to an optional call.

[Integer slice cases](P3GeneralLiteralCases.lean) use the original
initializer. Runtime inputs and writable literals get new backing in
the active scope. For a nonempty immutable literal of proven integers,
[image frames](P3GeneralStaticBacking.lean) attach read-only bytes to
the declaration site and specialization below all ordinary callers.
The first read materializes the image, repeated reads reuse it and
normal program exit retires its private ticket. Only the protected view
can be passed on. The model can observe contents and access attempts,
not a physical load address or the time a native linker places bytes.
An empty literal needs no backing. A result permission candidate is
still checked against the whole body. Its type alone cannot show that
the underlying storage survives. [The negative cases](P3GeneralLiteralLimits.lean)
separate rejected edits from actual attempts to read or release expired
or borrowed storage. Grouped declarations, other slice element types,
and more involved constant expressions remain outside this rule.

The [source comparison](surface_audit.py) runs in the Phase 3 check.
With the compiled modules on LEAN_PATH, run
`python3 -m verification.phase3.surface_audit` to see each package.
The `prior_only` section records where the general reader stops
even when a specialized reader already gives an answer. This keeps
first missing rules, counts and declaration hints separate from
uncovered programs. For both groups, the `source_hints` field gives
original UTF-8 ranges. An `after-prefix`
hint locates the statement following the longest readable top-level
procedure prefix. It can indicate a missing interaction with an earlier
statement. Prefixes are diagnostic only and never earn coverage.
The model host and file world come from Packages.Replay. It tests
loading for build, run and vet, then uses their canonical build input.
A prior selection can include a rejection. Surface is a separate
reader and never changes priority here. Agreement requires two finite
answers with equal effect lists, termination and shared state. The
[overlap tests](P3GeneralIntersections.lean) include checks that two
absent answers or a single changed event do not count. An exhausted
probe, a package with no interpretation and an overlap that cannot
be compared have different statuses. The audit reports individual
files and nested projects separately because their test worlds differ.
These statuses confer no production or universal coverage credit.

[Value specialization](P3GeneralSpecialization.lean) derives a declaration
from its own staged bindings. A recursive work list retains both sides
of runtime conditionals, selects the active side of static `when` and
deduplicates by declaration site and typed values. Its stability theorem
applies once discovery finishes. A derivation that runs out of steps
makes no claim. [Tests](P3GeneralSpecializationCases.lean) use Boolean
and signed integer parameters and include a deliberately ill-typed arm.
[Explicit type arguments](P3GeneralTypeCases.lean) are associated
before runtime arguments are reordered. `$T: typeid` requires the caller
to supply the type positionally. `x: $T` infers a type from a value.
`$N: int` instead requires a constant integer. The type and value
arguments can be interleaved. After specialization, omitted typed
constants and named arguments use ordinary value routing. The
[proofs](P3GeneralTypeProofs.lean) establish agreement of all declared
types and static values for equal keys, and preservation of the
source order and identity of remaining operands. [Controls](P3GeneralTypeLimits.lean)
challenge the declaration site, witness representations, supply of
constants, callback types and selected branches.

[Local procedures](P3GeneralEnclosure.lean) introduce a lexical group
at the top of a procedure body. Its members may call each other in
either declaration order and nest more groups. Each member sees the
same file imports, visible declarations, enclosing types and constants.
A runtime value in the parent is unavailable, including an immutable
one. The child's own parameters take precedence over the inherited
constants. Each level tags the enclosing specialization separately
from the child's own type, value and slice-permission parameters.
Direct calls, callback values, host evaluation and graph discovery
must agree on the whole key. A local procedure with the same name as
a package procedure has a distinct source site.

[Proofs](P3GeneralLexicalProofs.lean) establish that the local and
enclosing parameters can be recovered separately, selection cannot
cross distinct enclosing arguments, and every captured operand is
static. The structural proof excludes variable reads, calls and
stores at every depth of the captured tree. A procedure literal
can still name a callback. The signed integer conversion uses the exact binary value,
truncating toward zero before checking the 64-bit range. Out-of-range
and nonfinite values remain open. Explicit Boolean and integer
conversions apply to a single operand. Implicit parameter conversion
still uses the ordinary formation rules.

[Command cases](P3GeneralLexicalCases.lean) and
[controls](P3GeneralLexicalLimits.lean) exercise the same bodies with
different callers, reordered declarations, nested generics and named
returns. Nested procedures use the same platform-dependent array
transport as package procedures. Signature selection and record delivery
both use the enclosing key, even when a source site is shared by
instances with different field types. The model does not yet handle
arbitrary declarations inside control-flow blocks, all local type and
import shadowing, general constraints or dependent comparator defaults.

**Open comparison with the checked compiler.** With an enclosing
`$N:int`, a nested `add :: fn(x:int) -> int {return x+N}` has scalar
inputs and a scalar result. For both an ordinary call and `#run` the
model gives 5 and 8 from two instances. The tested compiler cannot
establish the ownership state of `N` and the result. The local
`test_captured_integer_comparison` checks these locations in build,
run and vet and checks the result on acceptance. The same expression
with a local integer constant, explicit integer parameter or nested
`proc` already works. Keep this difference open for compiler review.

[Nominal scalars](P3GeneralScalars.lean) keep identity in the type,
independently of the stored bits. An alias resolves to its target.
A package `distinct` declaration has a new identity even if its layout
matches another declaration. A qualified or selected import of
`core:time.Duration` resolves to the same SDK identity across files.
The specialization key includes this distinction. Only an explicit
conversion can change the identity of a typed operand with a matching
representation. A typed constant that exceeds its integer range fails
formation. The same addition to a stored value wraps at its width.

[Scalar proofs](P3GeneralNominalProofs.lean) characterize successful
decoding of a scalar slot, exclude references and show the quotient
and remainder used by `time.duration_seconds` reconstruct the signed
input. These results do not assert that every encoding decodes or
that arbitrary imported types are supported. The [native comparisons](P3GeneralNominalCases.lean)
and [boundary cases](P3GeneralNominalLimits.lean) include the SDK's
separate rounding of seconds and remaining nanoseconds, extreme
durations, named and staged results, late reads in compound updates,
two-file imports and changes to accepted output.

[Enum layout](P3GeneralEnumLayout.lean) starts with integer initializers
after constant evaluation. Each implicit member succeeds the preceding
value, starting at zero. Repeated names fail and repeated values are
allowed. Search in declaration order determines which name prints.
An unlisted code can reach formatting through an integer conversion
or zero initialization. Preserve it for the SDK diagnostic.
[Source cases](P3GeneralEnumCases.lean) use the declaration context,
a known operand type or a typed formal to resolve selectors. Each
declared code must be covered in an exhaustive switch. A default
handles other codes. [The proof](P3GeneralEnumProofs.lean) uses the
set of codes, so alias order can affect output without changing coverage.

For the general rule, distinguish the [exact enum code from its
stored representation](P3GeneralEnumCode.lean). Apply Odin's
`check_enum_type` in `src/check_type.cpp` at the pinned revision.
The base defaults to the target `int`. A specified base must be an
admitted integer type, excluding enums and 128-bit integers. Check
an explicit initializer by constant assignment. Start the counter at
zero and advance from each exact code. Only an implicit member with
an explicit base gets the additional magnitude bit-count check. Thus
the member following `32767` in an `i16` enum has constant code
`32768`. Converting that constant directly to a wider integer keeps
the code. Storing it uses the low 16 bits and reading that signed value
gives `-32768`. The next implicit code is still `32769`. The narrower
[executable reader](P3GeneralEnumLimits.lean) requires every code to fit
directly and declines this case. It cannot justify rejecting the program.

[Mixed fields](P3GeneralMixedFields.lean) keep a scalar's representation
and semantic identity separate. [Addressable fields](P3GeneralUsingCases.lean)
in plain records use the same projection with an explicit pointer,
an implicit dereference or a promoted parameter. Each promoted place
borrows the parent's lifetime. A promoted value parameter gives only
read access. Statements, parameters and local declarations share
the same receiver rule. General pointer lifetimes and records containing
managed references remain open.

[Grouped declarations](P3GeneralConstantGroups.lean) choose the
compile-time arm before distributing its results. Inactive arms have to
parse but need not contribute the selected number or types of results.
Each selected initializer keeps its binding site. A blank initializer
must still be checked. The original scope is visible only through the
ordinary rules for that frame. In particular a local group can shadow
a package declaration. A pending selector cannot read its own results.

[Proofs](P3GeneralGroupProofs.lean) recover the original names and
expressions from every successful distribution. They also establish
a structural budget for local resolution. [Cases](P3GeneralGroupCases.lean)
check source order across selection, evaluation and store. For a
three-file package, all six directory listings must load the same
sorted sources. The resolver is also tested directly on all six input
orders, independently of how ordinary loading sorts files. On a selected
assignment break the saved places are evaluated once with no store.
[Controls](P3GeneralGroupLimits.lean) distinguish unresolved dependencies
from ordinary fallback. Local type alias groups, direct configuration
selectors and disposal of arbitrary anonymous owners are still open.

[Nonreturning arms](P3GeneralDecisions.lean) can contribute a stop
instead of a result list or an assignment. The current rule recognizes
unshadowed `unreachable()` and the literal-message forms of `panic` and
`panic_contextless`. It checks call syntax and preserves the call site.
The stop bypasses pending deferred work. A switch without an expected
result still needs a value-producing arm. General `-> !` signatures,
indirect targets and computed messages need additional rules.

[Comprehensions](P3GeneralComprehend.lean) capture an array, slice or
integer interval once before binding the value and optional index. Only
an accepted visit evaluates its output. The [row theorem](P3GeneralRows.lean)
reconciles the implementation's reversed accumulator with a specification
in source order. [Source tests](P3GeneralComprehendCases.lean) cover
an empty interval, duplicate binders, effects during visits, cleanup
and the signed upper endpoint. The result path models successful storage
for an integer slice. Other allocators remain separate obligations.

[Integer tables](P3GeneralKeyCases.lean) share the visit order with
slice comprehensions. Repeated keys evaluate every pair in source order,
and the final value wins. The proofs reuse the existing logical table
rules before serialization. Map reads use the original storage identity.
A dynamic sequence supplies a read-only view for iteration. These tests
do not cover resizing, map iteration order or general key types.

Run `python3 -m verification.phase3.surface_audit` with the checked
modules on `LEAN_PATH`. The `bundled` field uses the examples' original
file names and bytes. It records the first missing judgment for each
uncovered package. It separates nested packages and project-specific
configuration. Matching a reader alone supplies neither proof of the
production compiler nor a guarantee of equivalent behavior on other
inputs.

[Package constants](P3GeneralGlobals.lean) share a work list with type
declarations. The reader accepts integer, Boolean and string constants
from the existing constant evaluator. It uses `#config` defaults only
in the plain command domain, where there is no override. [Checks](P3GeneralGlobalCases.lean)
include cycles, duplicate names, a compact repetition witness
and a negative control for non-default flags. The bare assert rule here
requires the ordinary checked command. Elided conditions require the
separate build-policy rule. The executable scan also checks the full
string-repetition example against the expected output and final state.
That check does not add a separate kernel theorem for its source bytes.

[File scopes](P3GeneralImportScope.lean) preserve the distinction between
an imported namespace and a selected declaration. The ordinary reader
projects explicit names from `core:fmt` and `core:strings`. An incomplete
export list cannot settle wildcard imports. [Source checks](P3GeneralImportCases.lean)
cover shadowing, order of cleanup, aliases in sibling files and Unicode
prefix and suffix comparisons. The scan distinguishes unresolved imports
from file syntax and later package declarations.

[Compile-time calls](P3GeneralHostScalar.lean) use typed direct calls,
normal mode, a closed set of operations and a single scalar result.
[Tests](P3GeneralInitializerCases.lean) include separate declaration and
execution bounds, automatic pure calls, explicit `#run`, recursion,
named and default arguments, file order, observable effects on an
untaken path and result ownership. The partial source reader defers
pure string results pending ownership analysis. A successful evaluation
witness does not establish full compile-time policy correspondence.

[Typed local declarations](P3GeneralDimensionCases.lean) use independent
storage and constant extents. [Runtime retention](P3GeneralRetention.lean)
keeps an expression out of optional host evaluation and preserves its
runtime values, exits and effects. The host evaluator covers a subset of
compile-time forms. Its refusal alone cannot justify source rejection.

[Generic signatures](P3GeneralGeneric.lean) place type bindings in
declaration order, independent of the written order of named arguments.
The expected signature can specialize a generic function used as a value.
The model checks purity and result type before dispatch. A mutable
[callback cell](P3GeneralTargets.lean) stores a private, reversible index.
Snapshots and late reads of a slot can differ. [Call controls](P3GeneralIndirectCases.lean)
and [assignment controls](P3GeneralSlotCases.lean) test both behaviors.
[Source witnesses](P3GeneralBundledCases.lean) read the original examples.
They cover plain type arguments and exact callback signatures in the
closed model. External targets, implicit purity erasure and arbitrary
generic constraints remain separate questions. [An open example](P3GeneralPending.lean)
checks that missing rules remain visible in either reader order.

[Import scope](P3GeneralImportScope.lean) filters modules by their
actual collection roots. Only the reviewed public surface of
`thor:basic` supports wildcard import in this reader. Projected modules
can bind selected names without implying that every operation has a
rule. [Service examples](P3GeneralSDKCases.lean) cover default positional
printing, integer slice summation and in-place reversal. The [access
rules](P3GeneralSequence.lean) preserve offsets, word wrap, aliases and
access order. [Controls](P3GeneralSDKLimits.lean) withhold a witness for
wrong collection roots, incomplete wildcards or incompatible operands.

[Package initializers](P3GeneralConstExprCases.lean) can depend on
later declarations through expressions or calls. Mandatory assertions
need a true Boolean. A bare constant comprehension uses the integer
visit rule and [delivers the filtered array](P3GeneralMaterialized.lean)
without a runtime allocation. This covers integer arrays and scalar
outputs in the closed fragment. Unsupported or circular declarations
remain pending. See the [negative tests](P3GeneralConstExprLimits.lean).

[Directory selection](P3GeneralSourceFiles.lean) filters target suffixes
before reading the header and excludes inactive bodies before reading
declarations. Tag masking keeps the original byte offsets. Active
feature, privacy or vet policies need separate rules. See the
[agreement theorem](P3GeneralFileAgreement.lean) and [target changes](P3GeneralFileCases.lean).

[Records with integer slices](P3GeneralRecords.lean) use native offsets
for the header and carry the backing reference separately from its bytes.
Copying the record copies that reference with its current generation. It
neither copies the target elements nor acquires a release ticket. Projection
checks the complete pointer fits. Formatting reads the elements when
the display executes. For an omitted header it prints `[]` without a
memory read. A [replacement](P3GeneralFieldProofs.lean) of a protected
slice field is a typed write to that slot. The rest of the block can
use its new permission. The previously bound copy, sibling fields and
writable aliases of the old backing do not change permission. The static
refinement currently handles single inline paths and the checked command
[examples](P3GeneralFieldCases.lean). Merging changed permissions from
branches, projected dynamic aggregates and pure ownership of reference
fields still needs a wider source rule.

[Access-qualified calls](P3GeneralViewProofs.lean) check the familiar
integer slice parameters of direct procedures. A group may have one
qualifier per name. A `#ro` argument is protected on entry, while a
`#mut` argument always needs writable storage. For inferred parameters
the checker builds a body instance for the subset of protected inputs
at the call. Keys follow formal order even for named arguments, use
the original declaration site and carry no runtime data. This avoids
enumerating every permission subset ahead of time. A failed discovery
or an unsupported instance leaves the reading open.

[Result selection](P3GeneralViewCases.lean) checks each proposed return
permission against the body. Direct views of different input parameters
can have different permissions. Keeping only the writable result does
not require writable access to the other. Ordinary discard and optional
status unwrapping use the same projection after capturing the producer
once. This leaves general mixed-permission control flow and higher-order
access open.

### Returned slices and scope exit

[Delivery](P3GeneralDelivery.lean) distinguishes an independent result
from a writable view. For a single integer slice it follows fresh
construction, cloning and direct forwarding through the finite graph of
resolved procedure instances. Each round removes candidates with an
unaccounted return. [The closure proof](P3GeneralDeliveryProofs.lean)
shows that the input list length plus one rounds suffice to reach a
closed subset. A recursive edge can remain only with all retained exits
accounted for. This makes no claim that the call terminates.

For a named transfer the same binding has to arrive at each return.
Settling that allocation leaves any other outstanding obligation in
place. A scoped binding instead schedules cleanup. An alias of that
binding carries the lexical restriction through a projection or branch.
A clone has its own backing. A slice can be writable without a release
ticket. The scope marker preserves the actual header unchanged, so a
borrow or stale handle cannot gain release authority by declaration.

[Command examples](P3GeneralDeliveryCases.lean) cover protected inputs,
implicit and explicit returns, named arguments, recursive forwarding,
mixed and discarded result positions, loop exits and deferred writes.
All right-hand operands run before any new name becomes available. In
a mixed result list each marked position saves its own cleanup operand.
Printing several views uses their current backing after argument
evaluation. [Negative cases](P3GeneralDeliveryLimits.lean) distinguish
failure to form an executable tree from a reachable invalid access.

This is a sufficient check for the supported single-slice transfers.
A procedure returning a borrow can still have a well-typed call. The
storage semantics decides whether the caller's eventual cleanup is
valid. Independent transfer of each result of a pure multi-result
function, reassignable headers, general alias and cleanup graphs, and
allocator failure remain open.

[Finite binary arithmetic](P3GeneralFloatOps.lean) works from the
signed dyadic value of each typed operand. A literal adapts to the
other operand's width. Two untyped operands keep the mathematical
result, with integral division truncating toward zero. Addition,
subtraction, multiplication and division round once per typed operation.
On exact zero the signs follow the operation. Ordered comparison treats
both zeros as equal. A conversion can change width. Implicit mixing of
two different typed widths never uses that conversion.

Resolve `sqrt` by the declaration exported from the installed
`core:math`, following file-local package and member imports. The
inherited operation for these native binary formats rounds the exact
square root to nearest, ties to even. [The proof](P3GeneralFloatProofs.lean)
establishes uniqueness of the scaled nearest integer and correctness of
the midpoint decision. Squaring the midpoint avoids approximation.
The exponent calculation and format selection have boundary tests.
Full correspondence to the native floating-point implementation,
contraction, exceptional values and different rounding modes remain
open. An operation producing a nonfinite result yields an unsupported
step. This prevents a finite observation or a memory verdict from
being inferred through that step.

[Host evaluation](P3GeneralHostScalar.lean) admits library operations
inside a checked function body or an explicit request. Merely resolving
a pure SDK procedure cannot make a bare call a package constant.
Restoration checks width, canonical spelling, sign of zero and absence
of references. [Controls](P3GeneralFloatLimits.lean) include a second
call outside the scope of a `#run`, invalid comparisons, exceptional
values on reached and skipped paths, and altered outputs.

[Fixed-array equality](P3GeneralSearch.lean) evaluates its operands
once in written order, then compares corresponding elements. Evaluating
the left operand captures its contents. A call on the right can change
the original storage without changing that value. Reversing the operands
can therefore change the result. The [source tests](P3GeneralFloatCases.lean)
distinguish these outcomes at runtime and during host evaluation,
including an element read that must keep the earlier scalar value.

[Typed scalar addresses](P3GeneralHelperProofs.lean) preserve the
allocation generation, offset and width of a place. Taking an address
requires write permission and strips release authority. Dereferencing
produces a place. A compound update captures its target and right
operand before loading the target, as in the
[arithmetic rule](P3GeneralArithmetic.lean). Reference iteration binds an
element place on each visit. An optional index variable gets a value.

[Ordinary helpers](P3GeneralHelpers.lean) called by pure functions must
belong to a closed set of checked bodies. A round removes declarations
whose operations or interfaces fall outside this fragment, together
with callers of absent targets. This permits recursive cycles. Both
branches, arguments and deferred actions remain in the check. The proof
starts with a successful source reading and reaches the local effect
predicate for each ordinary helper at any finite depth. Access checks,
result provenance and storage lifetimes remain separate obligations.

[Examples](P3GeneralHelperCases.lean) cover protected inputs,
temporary slice arguments, mutable copies, local pointers in host calls
and delayed writes through aliases. [Controls](P3GeneralHelperLimits.lean)
separate failure to form an executable tree from invalid accesses and
checked traps. The source reader covers non-null integer and Boolean
addresses and direct ordinary helpers with supported scalar results.
Pointer returns, reassignable pointer slots, general retention, indirect
effects and wider pointee layouts remain open.

[Dynamic integer arrays](P3GeneralGrow.lean) use a variable for the
header and a separate allocation for the elements. Each copy has its
own length. Copies and slices can share the same backing generation.
A write within capacity can change what aliases observe. Growth past
capacity replaces the allocation and retires that generation. A scoped
owner releases the current backing on exit, including after several
moves. Header immutability prevents resizing through the binding.
It still permits ordinary element writes. The [proofs](P3GeneralGrowProofs.lean)
cover header round trips, sufficient capacity, retention, shrinking and
revocation of views after replacement. Single and variadic appends
use different growth rules, even for a spread of one element.

[Argument cases](P3GeneralGrowCases.lean) distinguish typed values from
locations retained by Odin's calling convention. A typed dynamic array
parameter captures its header in written order, including for named
arguments. Element storage stays shared. A dynamic header passed as
`any` can show the new length
after a later argument appends. A previously evaluated slice retains
its own length. Indices that require normalization at runtime are
evaluated once. [Controls](P3GeneralGrowLimits.lean) distinguish an
unsupported call, a checked trap, a reachable invalid access and
incorrect expected output. This profile covers checked operations on
64-bit integers with successful default allocation. Preserve the open
cases for general element layouts, other calling conventions, allocation
errors and header assignment through references.

[Slice copies](P3GeneralCopyProofs.lean) count complete elements up to the
shorter extent. The source bytes are captured after the argument expressions
finish and before any write. This preserves overlapping reads in either
direction. An empty copy skips memory access. [Integer slice examples](P3GeneralCopyCases.lean)
exercise named argument order, deferred calls, aliasing and clone independence.
A procedure named `copy` keeps its ordinary calling convention. A `fn` can
use a protected argument as a source, including when its caller must supply
a writable slice. Writes still need an independent writable destination.
[Slice allocation](P3GeneralSequence.lean) takes one evaluated signed
`int` length. A negative length traps at the checked call. Zero produces a
nil header without an allocation or release ticket, including an empty
clone. A nonempty default allocation returns zero-filled storage. The
[extent proofs](P3GeneralCopyProofs.lean) check these choices independently
of the length expression. An unrepresentable byte count takes an opaque
step. The [command cases](P3GeneralLiteralCases.lean) compose calls, views,
selection, iteration and cleanup. This profile assumes a successful
default allocator and a single result. Other integer widths, allocator
statuses, reference-bearing elements and owned slice returns from pure
functions still need independent source interpretation.

Run `python3 -m verification.phase3.surface_audit` with the checked modules
on `LEAN_PATH`. The report distinguishes reader selection from replay.
`observations` records a finite result from one reader or equality of
both results under the existing allowances. `no-adapter` means that the
earlier rule lacks an execution comparison here. `no-result` means that
the available replay yielded no observation. `open` includes incomplete
comparisons. None of these establish a rejection or a production claim.
Only `compared_output` lists samples checked against expected output by
this scan. Separate command proofs and tests supply additional evidence.

[Replay checks](P3GeneralReplayChecks.lean) use every feasible script in
the row-contract model. For big numbers a choice-zero replay witnesses
one possible path with successful allocation. A missing dependency in
the one-directory world produces an open execution, even when a previous
reader selected a definite rejection. That world does not supply the
installed `thor:big` package needed by four of the bundled programs.

### Allocation policies on retained source

[File selection](P3GeneralSourceFiles.lean) retains the location of an
active `#+vet no_alloc` directive. [Headers](P3GeneralHeaders.lean)
associate that file policy or an explicit `@(no_alloc)` with the procedure's
original site. A marked caller can charge a procedure declared in any
other file of the package. An unrelated procedure in a different file
can allocate. A marked procedure needs a check even if never invoked.

[Extraction](P3GeneralAllocation.lean) follows the retained runtime tree.
A compile-time selection contributes only its chosen arm. Both arms of a
runtime choice, every operand and each deferred action contribute effects.
Call edges use full specialization keys. A callback stored in a local is
tracked while the assignment determining its value is known. A later
unconditional assignment can establish a new target. A conflicting
write or unknown callee leaves the obligation unresolved. The internal
`retire` step ends frame storage. The separate `release` step invokes
allocator-facing cleanup and cannot justify an allocation-free body.
The modeled print adapters accept the installed standard output target
and still charge evaluation of their arguments.

[The graph proof](P3GeneralAllocationProofs.lean) establishes both directions
for any finite graph. Each changing pass removes at least one vertex.
No safe vertex can be removed. Exactly the vertices with no path to an
allocation or unresolved operation survive, including recursive groups.
Missing bodies count as unresolved. Every retained instance of a marked
header has that property when the source reader succeeds. An unresolved
edge gives no evidence of an actual allocation at runtime.

[Command proofs](P3GeneralAllocationCases.lean) and
[negative controls](P3GeneralAllocationLimits.lean) include calls through
aliases, recursion, sibling files, generic and compile-time arguments,
statement order and implicit cleanup. A string published to a static
constant has literal storage. A runtime binding materializes its own
copy even when its initializer was evaluated on the host. The ordinary
command tests check the primary spans separately. The reader still
leaves a failed check open. It does not yet derive the whole compiler
diagnostic, all generic policy roots, arbitrary callback joins or
user-defined I/O dispatch.

### String slots and discarded results

A local string variable has a header slot separate from its backing.
[Copying the header](P3GeneralHeaderProofs.lean) preserves the exact
allocation and may forward its existing ticket through an owned slot.
A borrowed field read has no right to release. Assigning a new header
leaves any previous alias pointing to its original backing. Retiring the
slot at scope exit is separate from deleting the current payload.
A deferred delete evaluates the binding when the defer runs.

[Result projection](P3GeneralSurface.lean) checks the complete type list
before removing blanks. A single pack producer runs once. For a row of
separate expressions, first capture the values and temporary flags in
order, then release discarded anonymous f-strings and set literals,
then use the retained positions. A flag travels with the chosen value
through conditions. Borrowed names, manual `f!` strings and ordinary
comprehensions receive no implicit release from the blank. The comparisons
check storage as well as output. The earlier calls reader had lost the
cleanup when emitting a single discard. [Controls](P3GeneralHeaderLimits.lean)
distinguish this from a manual result that is still allocated. This
covers represented string headers, integer sets and selected combinations
of result types. A caller discarding an owned procedure result needs its
own transfer rule.

### Result queries and generic membership constraints

[Query resolution](P3GeneralQueries.lean) uses the declaration imported
from `thor:intrinsics`. Resolve a real call with the existing operand
reader. Inspect the selected instance through any argument-routing
temporaries. A nested call in an argument cannot supply the outer
result type. An empty output list cannot be used as a type. A single
output keeps its type without granting the permissions of an actual
return. For multiple results, construct a record in declaration order
using each binder or its positional name. Reject duplicate names in
the layout. No work in the query runs on the host or at runtime.

Resolve ordinary declarations and queries in rounds. Only a strict
decrease in pending source work permits another round. Recheck result
types, names, sites and callees with all headers available. Use the
same body checker on the resulting instance keys as for runtime calls.
An invocation used only in a type query must still have a valid body.
A `::` query sees formal bindings, while a type annotation on a variable
can also use earlier locals. Do the static check on the resolved tree
so removal of a local cannot silently select another procedure.

[Specialization](P3GeneralGeneric.lean) checks membership constraints
against the decoded substitution for that body. Lists compare type
identities or constant values. Intervals compare integer endpoints.
Commas and top-level conjunctions require every clause. Missing
bindings or domain entries cannot be used as evidence of absence.
The [proofs](P3GeneralQueryProofs.lean) and [command cases](P3GeneralQueryCases.lean)
cover ordinary and computed calls, cross-file resolution, named
arguments, aliases and distinct types. [Controls](P3GeneralQueryLimits.lean)
alter types, names, callback arity, operand order, dependencies and
scope. [Joint cases](P3GeneralQueryComposition.lean) include selected
generic callbacks, returned owners and interval membership during set
construction. These are partial positive readings. An unanswered input
does not prove the compiler must reject it.

### Owning formatting calls

[Selection](P3GeneralFormatCalls.lean) follows the imported member of
`thor:format` after shadowing. It handles the plain and grouped overloads,
`group_integer` and static `format_spec` options with the default allocator.
The order of names in the signature determines where the results go.
The order in the file determines when the arguments run.
[Proofs](P3GeneralFormatProofs.lean) join the two executions with
rendering, allocation and temporary cleanup. The allocating result
can survive release of the input. A read through a previously released
alias still requires access to the original bytes.

[Examples](P3GeneralFormatCases.lean) exercise callback-free side effects,
selected imports, a reduction, early exits, Unicode fills, precision and
explicit integer widths. [Controls](P3GeneralFormatLimits.lean) distinguish
mistyped options, altered traces, negative width and the missing rule for
a supplied allocator. They do not cover arbitrary rendering extensions,
buffer-writing helpers or all scalar types.

### Procedure contracts on the resolved tree

[Header construction](P3GeneralHeaders.lean) keeps a procedure's
contract attached to its declaration. [Projection](P3GeneralContractProjection.lean)
reads the runtime tree, preserving operand order, call identities,
captured arguments, stores and cleanup. [Linking](P3GeneralContractProgram.lean)
uses full instance keys and resolves promises against each actual
signature. Inferred summaries can fill missing contracts. A failed
or incomplete judgment stops the positive reader. [Admission](P3GeneralContractProofs.lean)
requires every projected body to pass, even if uncalled.
[Instance agreement](P3GeneralContractAgreement.lean) ties the verified
summary to the selected source promise and its projected body.

The connected subset uses ordinary procedures over integers, booleans
and flat integer slices, with at most one result. The guard can use a
named boolean result. Generated bindings use separate slots. A projected
name can inherit its parent expression's location, so exact diagnostic
selection remains separate. Generic templates, pure functions in an
annotated package, compile-time evaluation, nontrivial package constants,
nested rows, arbitrary loops and shared or worker contracts are outside
this projection. The compile-time filter distinguishes an adjacent `#run` directive
inside any group from an ordinary identifier spelled `run`.
The [earlier examples](P3GeneralContractEarlier.lean)
keep all annotations and agree on the final observation. The
[adverse cases](P3GeneralContractLimits.lean) also record a disagreement
on an owned allocation with a parameter for its length.

### Nested integer slices

[Each rank](P3GeneralNested.lean) has separate storage. The outer
allocation holds headers. Copying a header copies its reference and
generation. It creates no new cleanup authority. Indexing from either
end or cutting a range works from the current view's offset. Replacing a
slot leaves saved aliases pointing to the original row. Freeing the outer
slice alone leaves those rows alive. [The header proof](P3GeneralNestedProofs.lean)
covers all ranks in the default allocator layout, including empty cuts,
whole-extent borrows and read-only loads.

[Source construction](P3GeneralNestedSurface.lean) saves each initializer
in order. Literal backings stay alive through the declaration's defers.
An existing slice expression keeps its own lifetime. [Command cases](P3GeneralNestedCases.lean)
include iteration by value and reference, rank three, changes to later
slots and explicit cleanup. [Negative cases](P3GeneralNestedLimits.lean)
separate failed formation from reached lifetime violations. This rule
covers ordinary integer slices. Dynamic containers of owned rows,
contracts for higher-rank rows and non-integer elements need
separate rules.

### Owned rows and cleanup

[Extracting an owned table](P3GeneralRowOwners.lean) reads the actual
`[][]int` slice headers in slot order. The `ownersIff` theorem requires
the outer storage and each row to have full release authority and distinct
allocation identities. Given a procedure exit that satisfies `.drain`,
`drainAliases` proves that the release plan visits precisely those rows.
An alias at any offset stays live exactly when it was live beforehand
and points outside the drained allocations. The outer storage remains
releasable.

[The source test](P3GeneralRowOwnerCases.lean) obtains the cleanup site
and parameter from `clear_rows` in [row_contracts](fixtures/row_contracts/main.thor).
It checks the body and specializes the result to every fully owned table
that the extraction accepts. The 21 storage checks cover empty tables,
order, duplicate and borrowed rows, replaced slots, a damaged header,
release and reuse. Failure to establish full ownership here leaves a
case open. It does not by itself imply a source error. The earlier reader
supplies that particular declaration.

[General source projection](P3GeneralRowProgram.lean) now uses actual
header and formal identities across files. A package with explicit
contracts and a row parameter selects the row rules before validation.
The flat rules remain responsible for flat contracts. Neither can
rescue a failure in the other. The [caller check](P3GeneralRowCaller.lean)
binds actual arguments, tracks initialized tables and aliases and unwinds
each arm's deferred operations. The ordinary tree still evaluates every
statement. The [boundary proof](P3GeneralRowBoundary.lean) obtains
nonempty caller paths and independent helper exits. For each demand
and each fully owned table it identifies exactly which allocations
remain live under the action semantics. An active `.consume` releases
the outer storage last. An inactive one leaves it intact. A `.drain`
always keeps it. These are per-input effects, with a precondition on
entry storage. A general proof relating every actual caller state and
every step of the loop to those effects remains open.

[Command witnesses](P3GeneralRowCallerCases.lean) cover declarations
and calls across files, two different tables in one call,
mixed effects, both branch arms and deferred releases. [Negative
controls](P3GeneralRowCallerLimits.lean) distinguish a checked mismatch
from an unresolved operation. A caller in a `proc` may leave the outer
slice live without violating the helper's contract. The cleanup report
and the observed heap expose that allocation separately.

**Compiler limits.** The model accepts a live row alias before draining
and rules out using that alias afterward. The compiler currently stops at
the alias binding even when unused. Conditional consumption of the rows
and their container also reaches an incomplete compiler check, with or
without a deferred release. Keep those cases separate from successful
native comparisons. The current projection requires a closed group of
row procedures with ordinary boolean inputs or a named boolean result
where appropriate. It leaves mixed flat and row helpers, repeated aliases
of one argument, arbitrary initialization and dynamic-table transfers
open.

### Ownership of a stored row

[A destination receipt](P3GeneralRowTransfer.lean) pairs the position
and generation of an installed header with the allocation it refers to,
its extent and the new release ticket. The receipt belongs to the formal
state. The program stores only the ordinary two-word header. Reissuing
the ticket invalidates old access paths even when the bytes stay put.
Reading the header alone yields a borrow. A zero-length allocation retains
its reference, while a nil header has none.

[The slot rule](P3GeneralRowPlace.lean) checks the whole destination
range, including any reference partly overlapping it. A checked
`.take` with `.owns` and a true guard transfers to the designated
destination. A false guard preserves the original owner.
[Controls](P3GeneralRowTransferCases.lean) exercise both outcomes of
a store and append, zero-length owners, stale copies, changed headers
and occupied or truncated slots. [Delivery](P3GeneralRowDelivery.lean)
resolves a binding to a captured slot and writes the header through
the same heap operation as an ordinary store. It checks the slot's
generation, ownership epoch, extent, permission and separation from
the payload. A failed insertion never writes to the target. [Tests](P3GeneralRowDeliveryCases.lean)
replay both exits of the source helpers and exercise wrong destinations,
retired slots, a second transfer and append retries. The helper rule
requires a binding to a live place on delivery. Computing that binding
from arbitrary source callers and tracking subsequent changes to the set
of owning slots remain open. The growing list uses the rule below.

[Call binding](P3GeneralRowBinding.lean) derives a borrowed `^[]int`
destination from a typed place and freezes its owner epoch when the
address is taken. [Placement](P3GeneralRowBindingCall.lean) uses
the written argument order, checks the callee's parameter identities
and requires an empty, live, writable slot at entry. Reordering values
cannot refresh an address that a later argument invalidated.

For one prepared pair and a checked exit, [the transfer proof](P3GeneralRowBindingCommit.lean)
exhibits the final heap. An inactive guard leaves it unchanged. An
active guard updates the designated header, preserves the payload bytes,
makes the former owner's ticket unusable and recovers the new owner from
the stored header and its receipt. [Storage lemmas](P3GeneralRowBindingStore.lean)
cover slots inside larger allocations. [Tests](P3GeneralRowBindingCases.lean)
include reordered and grouped results, duplicate bindings, a protected
destination and changes to each epoch. This is a projection for one
pair on the model's 64-bit integer layout. Reaching a particular exit,
effects of other demands and arbitrary surrounding calls still need
independent justification.

### Transferring a row into a growing list

For a writable dynamic list of integer slices, [the state](P3GeneralRowCapacity.lean)
relates the descriptor to the live prefix of its backing allocation.
Each of the first `len` headers encodes the corresponding distinct owner.
The tail may contain stale bytes. The old row removed by a pop can
still have a live owner elsewhere. Ticket information belongs to the
logical state, never to the raw header.

[Reserve](P3GeneralReserve.lean) either reuses capacity, refuses the
allocation or moves the block. A moved block has a fresh generation,
including when an address is reused. The [prefix proof](P3GeneralPreservedBytes.lean)
preserves all complete pointers seen through any earlier subview.
The [frame proof](P3GeneralReserveFrame.lean) preserves unrelated owners.
The default allocator's success or refusal is an input. Its internal
bookkeeping is outside this ownership projection.

[Append](P3GeneralRowAttempt.lean) uses the single-element growth policy
and the 64-bit target layout. A successful [store](P3GeneralRowStore.lean)
reissues exactly the incoming row's ticket. The [insertion proof](P3GeneralRowAppend.lean)
checks the packed headers after the write. A refused allocation retains
the original owner and list. [Path composition](P3GeneralRowRetry.lean)
connects these operations to the checked helper's actions for one input.
A failed attempt with space left cannot supply such a path. [Examples](P3GeneralRowListCases.lean)
include an arbitrary number of refusals followed by a successful store,
recovery and a table ready for cleanup. This does not assume every path
enumerated by the checker is reachable for a given caller. The [descriptor rule](P3GeneralListDescriptor.lean) identifies a typed
inline cell by declaration, specialization, activation and field or item
path. A pointer keeps that identity through forwarding. At call entry
the rule reads the current logical row owners and fetches backing bytes
from the heap. A copied old header can stop referring to live storage
even when the allocator reuses the same numeric slot.

[Argument selection](P3GeneralListBinding.lean) binds one incoming owner
and one writable list through the procedure's parameter declarations.
On the selected path, success updates that cell and transfers the ticket.
Refusal preserves the heap, descriptor store and original release right.
Other descriptor entries stay unchanged. This last fact concerns the
entries themselves. Views through them can become stale on growth.
[Place controls](P3GeneralListBindingCases.lean) include stale views,
address reuse, reordered operands, distinct activations and read-only
arguments. [Both exits of the source fixture](P3GeneralListExitCases.lean)
satisfy the rule with admitted allocator responses.

[General contract projection](P3GeneralListPaths.lean) uses the original
access paths, result label and observed transfer to derive the `.take`
requirement for the two arguments. The updated list determines the final
owner inventory. Success invalidates the original payload's authority,
even when its bytes stay in place. [Exit controls](P3GeneralListPathCases.lean)
check both outcomes and rule out mismatched flags and transfer events.
The projection takes the physical region and its event history as inputs.

[Source ownership histories](P3GeneralRowReplay.lean) use the existing
closed row caller reader. Every command path starts in the original
machine. Each step carries its heap on both sides and a location derived
from the executing cursor. A local is identified by its declaration site.
This is valid in this caller fragment because a declaration is reached
at most once. A borrowed row records its parent, index and original
ticket. Reloading a pointer cannot renew a stale ticket.
[The ledger](P3GeneralRowCoverage.lean) derives names from allocations
and transfers. Ordinary entry completion requires no outstanding named
obligations, even on a refused append. Relocation carries the old debts.

[The destination proof](P3GeneralRowAtTransfer.lean) splits the same
history at any transfer. For an append the next step must store the
successor at the next slot of this particular receiver. The proof
reconstructs the earlier rows for that declaration from earlier successful
transfers. It checks [each physical header](P3GeneralRowImages.lean),
including the reference, and the exact pre- and post-heap against the
list operation **after reservation**. The transfer history remains
available after cleanup and does not imply the list is still live.
[Controls](P3GeneralRowStoreCases.lean) include equal-sized allocations,
reordered rows, wrong sites and paths, expired tickets and missing stores.
This profile covers append-only lists up to terminal cleanup.

[Source-selected argument binding](P3GeneralRowDelivered.lean) relates
the visit immediately preceding the append to the unique call in the
chosen file. Each formal selects its own actual by declaration. This
covers successful indexed deliveries through the two-argument helper
with one conditional demand. The entry variable stores the descriptor
inline. Its place is the caller slot and an empty projection, distinct
from the backing allocation. No extra address is supplied for the local.

[Reservation](P3GeneralRowAllocated.lean) checks allocation and resize
events in that same run. The first grant creates a zero-filled table
with its concrete type. On subsequent growth the old block must be
full and the replacement must equal the expected heap, including the
new generation. The earlier rows retain their references and tickets.
The old storage ceases to be live even if the address is reused.
[The example with nine insertions](P3GeneralRowGrowthCases.lean) covers
initial refusal, capacity reuse, refusal at capacity and successful
growth. [Controls](P3GeneralRowResizeControls.lean) change one condition
at a time, including order, storage generation and extent.

[The combined statement](P3GeneralRowEndToEnd.lean) starts from a
successful source replay. It ties command selection and vet safety to
all the caller's plans. For each selected plan it derives the exact
sequence of sites and names in the safety model and checks permission
even at intermediate steps. The [general settlement proof](P3GeneralOwnerSettlement.lean)
follows a single obligation through a tracked trace. A different
generation at the same address cannot pay it. A transfer alone cannot
pay it either. Only release or a surviving result of that generation
can. In this profile the entry returns no owners. The broader pure
function statement assumes the existing return and publication rules.

For the separate general call rule, the caller still supplies canonical
typed locations, live permissions,
the unique owner ledger and the allocator response. Paths through another
backing allocation need its generation and are outside this inline rule.
Custom allocators, arbitrary overlapping writes, combined storage changes
for multiple demands and the full source-to-frame connection remain open.

### Typed locations before memory operations

[Bound places](P3GeneralBoundPlace.lean) record the lexical slot, typed
region, original ticket and alias chain. Lookup selects the nearest name
first. An unavailable slot in that scope cannot expose an outer variable.
[Local slice headers](P3GeneralLocalHeader.lean) use the site selected by
the existing declaration rule, the specialization and the dynamic entry.
Header immutability and backing permissions are separate. A projection
through inline storage keeps the old ticket and cannot gain authority.
A backing edge requires its own allocation rule.

[Record fields and fixed arrays](P3GeneralInlineStorage.lean) use declaration
identity and target layout. [Selection](P3GeneralInlinePath.lean) fixes the root
before evaluating any subscript. For any depth of inline selection,
`permitsAddress` requires a writable root and preserves its lifetime without
granting the right to free it. The [regression](P3GeneralInlinePathCases.lean)
runs the source fixture and four variations with Lean's `#guard`. The kernel
checks layout width from the file and checks reads, writes, and invalid
selections separately from resolved inputs. The use of a fixture adapter
leaves general source resolution open.

[Crossing into referenced storage](P3GeneralInlineBacking.lean) starts
with a typed pointer, slice or dynamic-array header on the 64-bit
profile. Each stored pointer word carries its saved ticket and the
restrictions on writes through it. These are logical facts attached to
the value. A shallow copy keeps them. Reading through a different alias
can add restrictions. Loading the header alone does not read its
elements. On dereference the usual access rules check the saved target
against the heap at that use.

On successful growth, `grew` retires views into the old block while
preserving every complete reference in the copied prefix. A reference
to a separate allocation still points there. A reference back into
the old block stays stale. The [checks](P3GeneralInlineBackingCases.lean)
cover both writable and read-only paths, nested copies, spare capacity,
nil, an empty subview and overwriting part of a reference. This rule
describes ordinary typed storage. Custom layouts require their own word
positions. Release rights are still governed by the owner rules.

[The instruction comparison](P3GeneralPlaceTraffic.lean) proves that a
read alone cannot identify which alias was used. The same region and
continuation give the same instruction for two distinct local slots.
Carrying the selected route next to the instruction lets the model check
its original ticket against the heap at the actual read or write. The
[controls](P3GeneralSourcePlaceCases.lean) distinguish a stale but readable
view from retired storage. They cover shadowing, separate activations,
generic instances, field permissions and nested aliases.

### Source paths across procedure calls

The [source entry](P3GeneralTraceFiles.lean) starts with the same
prepared files as the language reader. It elaborates declarations,
resolves the contracts in that environment and checks every linked body.
[Tree construction](P3GeneralTraceTree.lean) keeps each declaration key,
adds a silent registration just inside a successful local binding and
uses the existing evaluator for operand order, control flow and cleanup.
No caller supplies a list of expected accesses.

A [held operand](P3GeneralBindOrigin.lean) keeps the original ticket and
the path to its referent. Rebinding to a formal changes its local slot
and records the preceding slot. Each [memory instruction](P3GeneralOriginActions.lean)
carries that information through the control stack. Erasing it preserves
the [next transition](P3GeneralTraceOrigin.lean). Crossing a stored
[header](P3GeneralCrossBacking.lean) requires the matching header location,
contents and live receipt. This separate rule uses the ticket for the
target storage. A header's own ticket cannot renew a borrow.

The [history](P3GeneralTraceDebts.lean) records all accesses and charges
each writable whole-owner binding, including aliases and intermediate
bindings introduced by elaboration. A release discharges all charges for
that allocation. An ownership transfer changes the release ticket and
keeps the underlying storage outstanding. A [view](P3GeneralTraceBorrow.lean)
has no release authority, even when the helper returns its entire input.
The selected formal must occur in its ancestry, have the same ticket
and permit that region. The caller can still own the original storage.

[Review](P3GeneralTraceDuties.lean) requires a deterministic normal run,
current paths, no outstanding named debts, and a complete typed frame
for every call. The [coverage proof](P3GeneralTraceCoverage.lean) locates
each visit by execution position, including repeated and nested calls.
It derives the connected heap history, access conditions and the
activation of each guard. The [source proof](P3GeneralTraceSource.lean)
recovers the matching body and signature in the original elaboration.
The [prefix proof](P3GeneralTracePrefixes.lean) checks every reachable
access for this closed machine. The final result, output and shared
state must agree with the ordinary language observation. With the
ordinary loading premises, [command](P3GeneralTraceRoundTrip.lean)
then applies to build, run and vet.

The concrete path covers direct procedures with integers, booleans,
backed integer slices and the flat contract projection. It requires the
ordinary source reader to succeed. Missing rules and insufficient fuel
give no evidence. The separate header lemma does not yet connect
arbitrary nested containers to this path. The earlier `actualDemand`
lemma requires validation of the callee contracts. [The additional
checks below](#contracts-on-actual-calls) discharge the semantic clauses
for the observed flat calls. Production correspondence remains separate.

[Whole views](P3GeneralTraceWholeCases.lean),
[owners](P3GeneralTraceOwnedCases.lean), [returned aliases](P3GeneralTraceViewCases.lean),
[guards](P3GeneralTraceGuardCases.lean), [changed histories](P3GeneralTraceControlCases.lean)
and [independent storage lifetimes](P3GeneralBackingCases.lean) exercise
these distinctions. A projection with a missing release, incorrect
ticket, missing path or duplicated path cannot supply the same evidence.

For a `#ro` argument, [the ownership projection](P3GeneralTraceQualifier.lean)
takes a view of the operand and records it in a protected temporary.
It immediately reads the view back onto the argument stack. That keeps
the original storage and any existing loan, without giving the callee
the right to write or free it. [Tests](P3GeneralTraceQualifierCases.lean)
check distinct, reversed and repeated operands as well as attempts to
write or release them. A `.write` clause permits writes where the
formal allows them. [Effective permissions](P3GeneralTracePermissions.lean)
restrict that borrow to `.read` on a `#ro` parameter. The original
clause is resolved first. A transfer or an exclusive obligation cannot
be dropped in this way.

The [owning list proof](P3GeneralTraceRowSource.lean) applies the same
header rule to the separate source profile for transfer helpers. It
takes the slot from the actual indexed store and the logical owner from
the transfer. After a [list resize](P3GeneralTraceRelocation.lean), every
live index yields the same row path, address and ownership epoch. The
row itself stays borrowed. The old header location is invalid even with
a different receipt. [Regression cases](P3GeneralTraceGrowthCases.lean)
check two lists, nine insertions and all eight moved headers.

### Contracts on actual calls

A flat source history records a frame for each visit. The [semantic
check](P3GeneralDebtCalls.lean) starts with this same run and derives
`Agreement.Holds` and `Agreement.accounts` for every declared contract
in it. Its hypotheses are an ordinary source reading and successful
checks of the recorded facts. There is no premise that the callees
already obey their promises. This conclusion concerns reachable calls in
that execution. A procedure can still have other inputs and callers.

* [Read and write](P3GeneralLoanInputs.lean) require a live argument
  at entry and exit. A read restricts operations through that formal.
  Another writable argument can refer to the same bytes. An exclusive
  input has no such overlap or prior outstanding loans.
* [Returned views](P3GeneralLoanOutputs.lean) need the right source
  path, epoch and extent. Every possible source must survive until
  the last use. For an exclusive borrow, a later access to the owner
  also ends the permissible interval. The [duration rule](P3GeneralLoanDuration.lean)
  checks for any remaining use after the first conflict, including in
  deferred work. Repeated uses through the view are legal.
* [Conditional cleanup](P3GeneralDebtInputs.lean) uses the named
  Boolean from this activation. An inactive transfer preserves the
  owner. An active consume requires exactly one release. A take without
  a destination can also transfer to an owned result.
* [Owned results](P3GeneralDebtResults.lean) require a fresh allocation
  or a transfer event from an active take. The caller's later events
  must settle each new receipt. A caller can pass an owner onward.
  A relocation without the successor allocation supplies no proof.
  A successful return by itself cannot establish cleanup.

[Borrow cases](P3GeneralLoanCases.lean) and [owner cases](P3GeneralDebtCases.lean)
count the covered dynamic calls. [Changed routes](P3GeneralLoanControls.lean),
[reordered source operations](P3GeneralLoanOrderCases.lean) and
[altered histories](P3GeneralDebtControls.lean) exercise the boundaries.
The finite checks cover flat slices on returning paths. Container
destinations, arbitrary nested values, and all possible executions of
an arbitrary procedure remain separate obligations.

### Mixed ownership in one execution

[Multiple slice results](P3GeneralBundleProgram.lean) bind simultaneously.
Each destination uses the pre-binding caller state. Match the promise
by the declared result, place the returned header by position, then
publish the whole group. Only owners introduce cleanup obligations.
[Tests](P3GeneralBundleCases.lean) cover a borrowed view beside a fresh
owner and both outcomes of a conditional transfer.

[One source file](P3GeneralMixedSelection.lean) determines the row
helpers and the ordinary slice procedures. The two readings must agree
on declaration names and locations. [Plans](P3GeneralMixedPlans.lean)
pair a caller schedule with each call site. [The transition rule](P3GeneralMixedMachine.lean)
suspends the row cursor through an ordinary call and resumes it on
normal return. The heap and activation counter continue across the call.
Loading a row records the child ticket at that instant. [Argument
placement](P3GeneralMixedFacts.lean) preserves it and grants no release
permission. A later header move leaves the row in place. Reissuing the
row ticket invalidates the old borrow.

[Every plan](P3GeneralMixedCoverage.lean) needs its own execution
history. A missing history or exhausted witness budget supplies no
evidence. [Access safety](P3GeneralMixedPrefixes.lean) covers every
prefix. An empty ledger additionally establishes the fate of every
named charge. [Command observations](P3GeneralMixedCommands.lean)
use this partial source rule. [Five source cases](P3GeneralMixedCases.lean)
exercise all nine outcomes. [Controls](P3GeneralMixedControls.lean)
and [event checks](P3GeneralMixedTraffic.lean) distinguish separate
debts from duplicate names, stale accesses and omitted branches.

[Call positions](P3GeneralMixedPositions.lean) index the steps of that
same history. [The split at return](P3GeneralMixedBoundary.lean) uses
the first matching stack depth, including inner calls in the outer
body. It cannot cross an intervening return to row code. [Every entry](P3GeneralMixedJoined.lean)
in a successful collection has a corresponding activation. [The joined
judgment](P3GeneralMixedJoinedSource.lean) recovers the linked contract
and procedure body from that request and derives the contract and caller
accounting alongside the ordinary observation. It requires a successful
collection on every selected plan. A positive access check alone is
insufficient. [Nested calls](P3GeneralMixedJoinedCases.lean) exercise
the depth and serial number separately. [Changed histories](P3GeneralMixedJoinedControls.lean)
test missing or duplicated arguments, stale tickets, changed returns,
duplicate declarations and incomplete growth evidence.

[Argument selection](P3GeneralMixedSourceArguments.lean) pairs actuals
in written order with their formals. It finds each demand by the formal's
binder, even when the clauses appear in another order. Each
`.take` or `.consume` requires a distinct owner. A borrow strips
release authority. [A returned view](P3GeneralMixedAttachments.lean)
names its possible sources through the selected promise. [Publication](P3GeneralMixedPublication.lean)
checks the actual subregion and keeps the path through the caller's
new binding, even for a view of a view. A returned owner retains the
callee's ticket and adds a named charge. [Resuming the caller](P3GeneralMixedResumption.lean)
ties that charge to the actual transition and the eventual fate of
the storage when the ledger is clear.

[Source cases](P3GeneralMixedPublicationCases.lean) cover two subviews,
a fresh allocation forwarded to a list or a consuming helper, and a
row subview across parent growth. [Controls](P3GeneralMixedPublicationControls.lean)
vary source declarations, tickets, binding destinations, result counts
and cleanup. In the refusal case a missing cleanup leaves two names
for one outstanding allocation. The access observation still exists
while the stronger caller accounting check fails.

[Multiple possible sources](P3GeneralMixedParents.lean) impose two
requirements. At return the actual region must come from one listed
input. At a later use every possible parent must still be live, even
through a second projection. Two argument positions can name the same
storage. A consuming argument needs the sole use of its owner among
the inputs, including the parents of other arguments.
[Selection from the source](P3GeneralMixedParentSelection.lean)
relates the actual return to one argument token, its formal and
the selected component in the promise. [Competing transfers](P3GeneralMixedParentCases.lean)
test both parents and an independent third owner at the same call.

[Conditional transfers](P3GeneralMixedGuardBinding.lean) use the
procedure's named Boolean result. [Boolean inputs](P3GeneralMixedGuardArguments.lean)
come from literals or from the environment at the call site. The
caller checks both possible
continuations. [Returning](P3GeneralMixedGuardReturn.lean) selects a
continuation using the actual value, retaining the heap, next call
number and earlier observations. A matching preselected continuation
keeps its later allocator choices. Several plans may therefore have
the same observation. [Source examples](P3GeneralMixedChoiceCases.lean)
include an allocation outcome used as a later argument. [Source
controls](P3GeneralMixedChoiceControls.lean) check both guard polarities
and the lifetime of an unselected input. [History controls](P3GeneralMixedGuardControls.lean)
change the first outcome while keeping the second one correct.

This connection covers ordinary calls on integer slices and Boolean
arguments in a single-file row caller. It handles one result at a time.
Multi-result bindings, nested result paths and arbitrary expression
arguments remain open at this boundary.

The local Thor comparison records a disagreement
on live row borrows after transfer in the list, table, growth and
projected fixtures. A separate Odin comparison checks the values after
dropping the contract and qualifier annotations.

### Named results and inline records

The [product rules](P3GeneralProductLayout.lean) handle integer and Boolean
scalars, integer slice headers and nested records in direct procedure calls.
The contract names each result separately. For example, in the
[two-result procedure](fixtures/contract-product-returns/main.thor),
`.return_view(part, xs)` follows `xs` through a slice, while
`.return_owned(saved)` gives the caller a cleanup obligation. The order
of these clauses has no effect on which result is checked.

1. Read the formal and result binders, types and fields from the same
   source table as the body. Expand each record in declaration order.
   A place retains its root binder, specialization, activation and
   full path. Two `data` fields at different paths have distinct slots.
   Two result binders can both have offset zero. The [position rules](P3GeneralProductPositions.lean)
   relate each selected path to its own header in the value pack.
   [Call boundaries](P3GeneralProductRoutes.lean) connect each argument
   to the header at its original position. Rebinding introduces the
   formal's own slot and preserves the original address, size, epoch
   and chain of earlier bindings.
2. [Evaluate](P3GeneralProductMachine.lean) arguments, return expressions
   and constructor fields once in written order. Only then [lay out
   the values](P3GeneralProductValues.lean). For example, in the
   [reversed constructor](fixtures/contract-product-order/main.thor),
   `second` gets the earlier allocation. A shallow record copy binds
   each copied header to a new local slot while preserving its backing
   storage, ticket and provenance.
3. [Project](P3GeneralProductExchange.lean) borrows from the selected
   input path. A matching shape or byte range alone cannot select a
   parent. Evaluate the return before deferred cleanup and publish on
   normal return. Forwarding an incoming owner needs a transfer and
   a successor ticket. Two owned results require separate origins.
4. [Measure](P3GeneralProductHistory.lean) the actual call at each
   position, through its first matching return at the original stack
   depth. [Recover](P3GeneralProductSource.lean) the selected declaration
   and body, including repeated calls. [Check](P3GeneralProductEvidence.lean)
   each frame against the declared demands and promises. Follow caller
   receipts through the suffix of that same execution. Settlement of
   the local names is a separate requirement.

[Command checks](P3GeneralProductCommandCases.lean) prepare build, run
and vet from the original files. The [execution theorem](P3GeneralProductCommands.lean)
gives a permitted observation and the memory judgment for the model
on successful review. Dispatch as a valid program still requires
admission. A finite observation cannot check all unexecuted branches.
The step count bounds the test only. Failed extraction or exhaustion
makes no language decision.

[Tests](P3GeneralProductCases.lean) and [transfer tests](P3GeneralProductTransfers.lean)
cover seven sources including the [order test](P3GeneralProductOrder.lean).
[Controls](P3GeneralProductControls.lean) distinguish malformed layouts,
unrelated parents, lost ownership, stale aliases and outstanding cleanup.
[Interaction tests](P3GeneralProductInteractions.lean) cover two fields
pointing to the same bytes, deferred cleanup before publication and a
write that violates a read promise despite an empty cleanup ledger.
The [handoff example](fixtures/contract-product-handoff/main.thor) is a
known difference. The model allows the transfer of `data` into one of
two results. Thor currently classifies that parameter as borrowed.
The comparison tests preserve the diagnostic and check an independent
Odin version without the static annotation.

For writable results, the [source declaration](P3GeneralProductProgram.lean)
introduces a result binding distinct from any local shadow. Each call
[opens its own result slots](P3GeneralProductResultPlaces.lean). The
[readback rules](P3GeneralProductReadback.lean) recover the initial
values from those slots and their declared fields. A nil slice is a
present header with no backing. It has length zero. A missing slot is
a different case.

Evaluate each destination, then each right side, then commit in order.
A [write](P3GeneralProductCellLaws.lean) replaces only the addressed
leaves. Reading back retrieves the new values in layout order, and a
disjoint projection reads exactly as before. Replacing an owning header
does not release its backing. For example, after `c := b` the caller
can keep the old allocation through `c.inner.data` and replace
`b.inner.data`. Each allocation still needs separate cleanup.

A bare return selects the original output slots. An explicit return
assigns them before the [deferred actions](P3GeneralProductUnwind.lean).
The selected values stay fixed while those actions read the current
slots in reverse registration order. A saved header still shares its
backing, so cleanup can invalidate a pending return.

Ten additional sources cover [return paths](P3GeneralProductNamedCases.lean),
[shallow copies and swaps](P3GeneralProductNamedCopies.lean) and
[release and reassignment](P3GeneralProductReplaced.lean).
[Negative cases](P3GeneralProductNamedControls.lean) separate five
formation failures, five unpaid owners, three invalid results and two
failed call contracts with no invalid caller access. Six other cases
[identify the exact failing operation](P3GeneralProductNamedBlame.lean)
from the original file and a reachable step of the memory model.
For example, if deferred cleanup released the returned storage, the
later assignment to `s[1]` is the invalid access. Reading only `len(s)`
does not access that storage, but the ownership promise still fails.

The [comparison tests](test_pilot.py) run both languages after removing
only the static annotation, then check the shipped diagnostic separately
on the annotated Thor sources. The checker cannot currently verify
nine procedure bodies and one replacement through a caller's field.
Open reader cases include passing nil slice results across a call,
escaping field addresses, generic specialization, indirect calls and
combination with the row caller.

### Typed collection rules

Use [typed columns](P3GeneralGatherShape.lean) for resolved contributions.
One layout describes an element. Two describe a map key and value with
independent reference offsets. A copied value can overwrite its own inline
fields. It retains permissions and epochs for referenced storage.
[Backing](P3GeneralGatherBacking.lean) reads a spread at the producer's
heap, using the logical extent even at zero stride. An expired nonempty
sequence cannot supply the required reads.

[Content](P3GeneralGatherContent.lean) distinguishes ordered sequences
from keyed results. A repeated equal map key keeps the original key and
replaces the payload. The native comparator is a parameter. Equal logical
strings may point to different storage and a native comparison may fail
to equate a key with itself. [Cases](P3GeneralGatherCases.lean) exercise
these distinctions and invalid spreads.

[Visits](P3GeneralGatherVisits.lean) uses the shared control relation for
the source, fetch, filter, producer and buffer updates. All of their effects
are in order. The operands, comparison and representation of the buffer
must agree at each transition. [Failure](P3GeneralGatherFailure.lean)
handles failed insertion and completion with an explicit inventory of
live construction buffers. A user panic in a key skips its value and
does not imply the allocator failure cleanup ran.

[Captured.construct](P3GeneralGatherCaptured.lean) exhibits successful
runs for arbitrary already captured admissible batches and skipped rows.
The construction uses logical storage. It establishes neither a native
allocation strategy nor the source of the input projections. The extent
of a constant result also leaves its serialization open. The following
executable checks cover narrower element types.

### Spread, local constants and shadowing

[Spread](P3GeneralSpread.lean) takes one snapshot per selected visit,
after the predicate succeeds. Later element writes cannot change an
earlier contribution. Only the current length of a growing array is
read. Concatenation flattens one level, a set keeps distinct keys,
and a map keeps the last value for each key. An entry stays a pair.
[Proofs](P3GeneralSpreadProofs.lean) cover ordered batch composition,
map replacement, accepted source shapes and dynamic extents.
The current element domain is integer values and integer pairs.
Arrays of slice headers can be visited to spread their integer rows.
Spreading the outer array itself into a result of slice headers and
spreading boolean elements still require further rules.

[Compile-time evaluation](P3GeneralLocalHost.lean) starts with an
empty runtime environment and resolves the same reachable declarations
as an ordinary staged call. A bare collection produces a fixed array,
with its length determined by the actual contributions. Other staged
expressions retain the scalar restoration rule. [Lexical blocks](P3GeneralBlockVisibility.lean)
resolve static names throughout the block, including forward references.
Shadowing removes the outer spelling from the child lookup without
discarding earlier values or changing their record layouts.
Nested procedure groups inside control flow still require a graph rule.

**Open compiler disagreement.** In the [indexed control](fixtures/spread-visit-base/main.thor),
replace `..rows[i][-1:] for row,i` by `..row[-1:] for row`. Both forms
select the final integer of each nonempty row. [The reference](P3GeneralSpreadLimits.lean)
yields `[2, 3]`. The local checker rejects the second form when it
slices a constant placeholder. It also rejects `..row[:]` and
`..row[0:1]`. Plain `row[-1]` and `..row` succeed. The controls retain
the valid source meaning independently of this compiler limitation.

### Selection, shadowing and bounds

[Annotations](P3GeneralNotices.lean) retain each target site and
distinguish an advisory suppression from a prohibition on using a name.
[These proofs](P3GeneralNoticeProofs.lean) cover unique sites, mandatory
uses and lexical scope. The positive reading uses a conservative check
for absent uses. An ambiguous use can leave a program pending. The
[range tests](P3GeneralRangeScopes.lean) place the binder inside its
body. The outer binding stays visible in both range endpoints. A bare
membership expression without a loop binder keeps its ordinary meaning.

[Migration](P3GeneralBoundsMode.lean) selects native bounds at the
end of the package name, before losing comments. The per-file mode
follows the defining declaration across calls. [The tests](P3GeneralBoundsCases.lean)
cover active and inactive markers, negative constants and dynamic
access to fixed arrays, views and mutable slices. [Specialization](P3GeneralSpecializedBounds.lean)
keeps a protected input unchanged when substituting another parameter.
Reading through an immutable alias works. The more general distinction
between rebinding a local header and modifying a borrowed element is
still open. The tests preserve an
open comparison for a reversed relative range. The two readers agree
on the trap and its location. Storage at the trap still differs.
Do not infer storage equivalence from output alone.

### Tracing a failed access to the current file

[A source report](P3GeneralTraceLocation.lean) starts at the prepared
request, including editor overlays. It follows a failed memory operation
in the general flow machine. The last site becomes the primary range.
All earlier access sites are kept in order with duplicates. Every range
needs one active file, a nonempty in-bounds byte interval, decodable
endpoints and an excerpt from those bytes. A missing source rule, a
failed range conversion or a replay limit produces no report. Silence
does not establish safety.

[Tests](P3GeneralTraceCases.lean) use an unsaved edit to a helper in
a second file. They compare byte columns with UTF-16 columns and cover
malformed offsets, stale text, repeated sites and multiline spans.
These are original source traces in the model. Matching generated helper
locations, actual compiler diagnostics and debugger or TLS output remain
separate obligations. In particular, in [blank](fixtures/header-blank/main.thor)
or [setkeep](fixtures/header-setkeep/main.thor), replacing the last
formatted string with `false` is rejected but the compiler currently
highlights the first arm. The command tests require the type mismatch
without requiring the incorrect highlight.

<a id="open-diagnostic-disagreement--ignored-result"></a>

### Compiler repair — ignored result

In [writetwo](fixtures/viewcall-writetwo) and [split](fixtures/viewcall-split)
move the discard to the last position. The new first binding would
create a writable alias of a protected result. Reject it on that basis.
The Mac compiler used to add an assignment-count mismatch. The discard now counts toward arity.
The two results occupy two positions, including the discard. The tests
check the actual access diagnostic and its span. Rebinding with `:>`
and updating the original array instead checks the corresponding success.

### B8 repair — unrelated immutable binding

The [source](fixtures/typed-concatenation/main.thor) prints
`[1, 0.25]` followed by `[1, 2, 3]`. The previous compiler used the
whole variadic slice as an inference hint for a positional argument
to `fmt.println` after an immutable binding. The element hint applies
to ordinary variadic arguments. Spread arguments still supply a slice.
`test_typed_concatenation` requires both the mutable and immutable
versions to pass build, run and vet, with identical output.

### Resolved calls and staged results

The following rules are independent of the executable example reader.
They cover connected parts of a resolved program. Each connection still
has a starting point that must be justified when applied to raw source.

| Input | Derived meaning | Checks |
| --- | --- | --- |
| Substituted candidate headers, ordered binders and native ranks | [Constraints](P3GeneralConditions.lean) compare exact type identities and signed 64-bit substitution values. A failed constraint removes a candidate before ranking. Missing evidence stops selection. [Dispatch](P3GeneralDispatch.lean) requires the linked header to agree with the winner, including result labels. | [Membership, conflicting metadata, ties and missing inputs](P3GeneralConditionCases.lean) |
| A typed callback slot and a sequence of assignments | [Callables](P3GeneralCallable.lean) retain the declared signature for type queries, use the current target for a call, and distinguish explicit nil from omission. An omitted default uses the defining site. | [Callbacks and dependent defaults](P3GeneralCallableCases.lean), `test_pilot.Pilot.test_static_callback_results_across_assignment` |
| A reached call in the control machine | [Frame depth](P3GeneralCallDepth.lean) and [call scope](P3GeneralCallScope.lean) identify the activation and its first normal return after defers. [Joint demands](P3GeneralJoint.lean) apply on the same [reached history](P3GeneralActivation.lean). | [Recursion at the same site](P3GeneralCallScopeCases.lean), [connected but unrealizable continuations](P3GeneralActivationCases.lean), [overlapping storage](P3GeneralJointCases.lean) |
| A valid checked single result with a complete owner inventory | [Serialization](P3GeneralSerialize.lean) derives the reachable cells. [Reservation](P3GeneralMaterialize.lean) issues fresh logical identities when allocation succeeds. [Read-back](P3GeneralRestore.lean) preserves earlier storage. [Reconstruction](P3GeneralPublication.lean) preserves paths in both directions. | [Two equal but separately owned payloads](P3GeneralPublicationCases.lean), [repeated use, missing owners, incorrect copies and cycles](P3GeneralSerialCases.lean) |
| A resolved call with a complete graph, target facts and host implementations | [Scheduling](P3GeneralCallPolicy.lean) uses the same specialization for the effect check and the host process. [Command interpretation](P3GeneralCommandLink.lean) threads the chosen profile, host results, state and effects through dependent jobs to one runtime and vet machine. | [Inactive, ineligible and ambiguous calls](P3GeneralCallPolicyCases.lean), [ordered jobs, failure, divergence and verdicts](P3GeneralCommandCases.lean) |

A graph copy preserves sharing. A T22 result that owns its elements
separates repeated owning occurrences **before** serialization. The
theorem `Staging.Publication.Serial.materialize` starts with
`Safety.correct` for a single result and a fresh caller heap. It
constructs logical storage on success. Derive the logical inventory
from the return paths above. Apply [`Deliver`](P3GeneralFoldResult.lean)
to the same invocation and its actual use. Connecting arbitrary Rust
and Odin bodies, allocator refusal and the concrete host encoding to
this relation remains a correspondence obligation.
The rule does not change ordinary shallow assignment
or the borrowing rules for read-only constants.

The control proof derives call boundaries, argument packs, return packs
and the entry set for vet. The `Stack.Data` projection still has to
derive typed field paths and Boolean result bindings. Likewise native
inference, conversion ranks, complete higher-order call graphs and
the generation of every host job remain open. Success at this boundary
does not discharge production correspondence.

### Definitions-first composition

The [resolved tree](P3GeneralTree.lean) describes programs after binding.
Its structural recursion ends at the call site. A recursive call enters
a fresh frame at runtime. [Linking](P3GeneralLink.lean) uses a declaration
and its substitutions, independent of file enumeration. [Closure](P3GeneralClosure.lean)
checks for a unique definition at every retained direct reference, even
inside an uncalled body. It does not reconstruct overload selection,
check arbitrary typing or choose a source diagnostic.

[Control](P3GeneralControl.lean) uses one instruction stream for runtime
and vet. [Operand order](P3GeneralOrder.lean) retains argument groups,
captures assignment places before the right side, and evaluates an
indirect target before the arguments. A [nil call](P3GeneralIndirect.lean)
traps at a checked site. An unguarded nil call is an attempted invalid
access. [Block rules](P3GeneralStatements.lean) register cleanup on the
remaining scope. Native returns capture their values before unwinding.
A later defer can observe a changed result variable without changing
the caller's returned scalar. Shared backing still aliases. A Thor
`fn` that [promotes owned results](P3GeneralPure.lean) evaluates return
operands before cleanup and reloads every result slot after user defers.

The [formation rule](P3GeneralFormation.lean) checks a deferred body
in a fresh jump scope. It disallows both ordinary and named returns
throughout that body, including in nested loops and branches. A call
inside the defer has its own return scope. The cleanup can finish
without a value or terminate in a trap. The [controls](P3GeneralTypedCases.lean)
distinguish those outcomes from an escaping return.

**Open backend discrepancy.** On this Mac, `thor check` on
`main :: proc() { defer { if false { return } } }` under `package main`
reported termination of the Odin backend by a signal. Odin's
`check_return_stmt` specifies a diagnostic for a return in a defer.
The cause of the backend failure is unresolved. The local observations
are in `deferCheck.txt`. A backend failure provides no language verdict.

[Formation](P3GeneralFormation.lean) checks the shapes of retained
subterms, including unselected runtime arms. [The scalar instance](P3GeneralTyped.lean)
has concrete types for its arithmetic, calls, assignments, logical values
and element views. Failure to derive a shape is unresolved. A checked
shape alone makes no ownership, purity or production claim. [Controls](P3GeneralTypedCases.lean)
cover callback arity, mismatched returns and label scope.

[Execution lemmas](P3GeneralExecution.lean) quantify over the enclosing
continuation. [Determinism](P3GeneralDeterminism.lean) permits reusing a
finite successful execution for safety only after accounting for all
initial states and excluding choice at each reached step. [Negative
controls](P3GeneralExitCases.lean) include a normal trace with an invalid
alternative. [Recursive calls](P3GeneralLinkCases.lean) and [exits](P3GeneralControlCases.lean)
check compositions also exercised by the ordinary commands. A manually
resolved tree exercises the semantics from that boundary. It cannot
establish that a parser produces the tree.

### Definitions-first foundations

These are the source rules shared by the older readers and the recursive
interpreter under construction. The [stage criteria](../../docs/validation/translation-phase3.md#reviewed-stages-14-of-the-definitions-first-plan)
govern completion. A conditional result only covers its stated inputs.

| Question | Definition and check |
| --- | --- |
| Which declaration is this? | [Scopes](P3GeneralScopes.lean) distinguish a declaration and its substitutions from each activation of its storage. They also relate lexical extension, nested calls and promoted members to the existing call machine. |
| What is its type? | [Types](P3GeneralTypes.lean) separate declared identity from representation, parameter permissions and metadata from the ABI, and positional results from named slots. Integer conversion checks the mathematical value first. The existing port and constant rules are proved specializations for their domains. |
| What is being indexed? | [Storage](P3GeneralStorage.lean) keeps logical count, physical width and allocation extent separate. Projecting a view preserves generation and permission and gives no ownership. The proof covers signed indices and both file policies on the integer reader. |
| Is this a value or a place? | [Cells](P3GeneralCells.lean) type stored bits separately from an address. Loads and stores pass through the same attempted-access model as vet. [Item places](P3GeneralPlaces.lean) separate evaluation of the address from reading or writing it, including for parallel assignment. |
| What does the operand context require? | [Terms](P3GeneralTerms.lean) distinguish type operands, constants, stored values and locations. A destination requires a writable path. The actual access also requires live storage. Integer literals have to fit the selected target before conversion. |
| Can a copy be modified? | [Authority](P3GeneralPermissions.lean) tracks field, item and backing paths. Inline copies have fresh storage. Nested slice paths retain their permissions. Replacing a field changes only the path for the replacement. |
| What if the model has no rule? | [Outcomes](P3GeneralOutcomes.lean) distinguish a gap from divergent required work and a definite source decision. For the direct interpreter, coverage is equivalent to the resulting book being independent of every possible completion. Runtime failure and divergence remain observations of a valid program. |

[Context checks](P3GeneralTermCases.lean) cover shallow copies and integer
bounds. [Nested scopes](P3GeneralScopeCases.lean) test a local shadowing a
parameter, ordinary and parallel writes, and two diagnostics on the fixed
variant. The initializer and the final return must both read the parameter.

[Controls](P3GeneralControls.lean) distinguish writable paths from protected
ones, logical end from spare capacity, and identical byte representations
from type equality. [Grouped indices](P3GeneralPlaceCases.lean) exercise
the actual grammar, staged evaluation, output, heap and failure site. The
same [fixture](fixtures/grouped-place/main.thor) is used for compiler tests.
These tests include an example where the model proves memory safety and
the installed vet reports uncertainty. A valid proof in Lean need not imply
that today's bounded checker can discover it.

The [expression reader](P3CallExpr.lean) supplies the recursive operation
to one layer of rules. It uses the same child operation for simple and
compound bases. Depth exhaustion still leaves the executable interpretation
incomplete. A type supplied to the storage model must already have been
resolved and laid out. These proofs do not construct the general resolver,
supply every kind of conversion or authorize computing the spec by
calling the compiler.

### Use one interpreter as the source of truth

[General.language](P3GeneralSource.lean) applies one source interpretation
to the canonical project and keeps the actual invocation settings. It
does not consult a compiler result, a feature priority list or an example.
The general rules are still an input. This is the interface for writing
them, not an implementation of the remaining language.

[General.reuse and General.goal](P3GeneralReuse.lean) give the exact
conditions for reusing the six ordinary proof tasks. On every request
already settled, both interpretations must agree on whether a decision
exists, its options, validity and ordered causes. A valid result must
also agree on the ABI, allowed inputs, possible and required observations
and compile-time effects. [Accesses](P3GeneralObservations.lean) compares
the initial-state condition and every reachable attempted operation,
including its heap, location and ordered history. This transfers both a
safety proof and a concrete failure trace without equating internal
state types. The comparison is sufficient and intentionally strict.
An alternative representation that changes heap identities may need a
separate correspondence argument.

The [controls](P3GeneralCases.lean) add an internal clock to any source
machine and transport its command obligations. They reject omitted
operations, moved sites, a dropped decision, a changed host observation
and a change in diagnostic multiplicity. Unsettled inputs require direct
proofs for the general interpreter. Standalone output, source edits and
all other clauses remain in the full goal. No agreement theorem for a
specific full interpreter has been supplied.

[Joint delivery](P3Ordinary.lean) now uses just the three invocation
laws. The [controls](P3PrimaryCases.lean) exercise valid scopes, an
invalid assignment, an expired alias and the open floating-point case.
The kernel dependency check rejects a hidden appeal to the whole theorem,
standalone generation or editing in those controls. These are conditional
proofs. They do not establish any of the six duties for the shipped binary.
Even a complete proof for settled inputs would still require checking
that each source rule expresses the intended language semantics.

<a id="open-compiler-bug--fixed-capacity-result"></a>

## Compiler repair — fixed-capacity result

The [automatic call rules](../../docs/comptime-modes.md) include
fixed-capacity arrays among the self-contained results when their
elements qualify. Compare these two calls under `thor run --comptime=required`.

```thor
package main
import "core:fmt"
create :: proc() -> [dynamic; 4]int { return [dynamic; 4]int{1,2} }
main :: proc() {
    a := create()
    fmt.println(len(a), cap(a), a[0], a[1])
}
```

The ordinary call and `#run create()` both print `2 4 1 2`. The helper writer
previously refused explicit evaluation and aggressive folding. The
[regressions](../../tests/test_query_placement.py) check the logical length,
capacity and live elements, including nested storage.

<a id="open-compiler-bug--selected-alias-hidden-by-a-sibling"></a>

## Compiler repair — selected alias hidden by a sibling

In `main.thor`, a [file-local selection](P3GeneralCatalogCases.lean)
should take priority over a package declaration in `lib.thor`.

```odin
package main
import "core:fmt"
import _ "core:math" / sqrt
main :: proc() { fmt.println(sqrt(f64(9)), read()) }
```

In `lib.thor` the name still denotes the integer.

```odin
package main
sqrt :: 7
read :: proc() -> int { return sqrt }
```

The selected import now wins inside its file and both names give `3 7`.
Build, run and vet previously diagnosed a call of the integer at the first file's
`sqrt`. Replacing the selection with an import of `"core:math"` and
`@(private="file") sqrt :: math.sqrt` passed all three and printed
`3 7` in both Thor and Odin. See the local `scope-checks.log`.

<a id="open-compiler-bug--outer-spread-in-a-type-query"></a>

## Compiler repair — outer spread in a type query

The intrinsic takes a single call expression. A spread can belong
to the arguments of that call. It cannot replace the intrinsic's
own argument with an argument pack.

```odin
package main
import ti "thor:intrinsics"
one :: proc(n: int) -> int { return n }
many :: proc(n: ..int) -> int { return len(n) }
main :: proc() {
    x: ti.result_type_of(..one(1)) = 3
    if x != 3 { panic("type") }
}
```

The original compiler accepted this with `thor check`. The extractor in
[resulttypes.rs](../../rust/src/resulttypes.rs) now checks the separate ellipsis
marker as well as the number of arguments. The source rule
[checks both](P3GeneralSourceProbes.lean). Removing the outer spread
or using `ti.result_type_of(many(..[]int{1}))` is valid. A named
argument to the intrinsic fails in both readings. The original disagreement is recorded for comparison. See `df-query-shapes.log`.

<a id="open-compiler-bug--result-pack-in-a-type-query"></a>

## Compiler repair — result pack in a type query

The actual call and the expression inside the query must select the
same declaration with the same two operands. Only the actual call should
execute. The formal [expansion checks](P3GeneralSourceExpansionQueryCases.lean)
include both forms and a fixed array control.

```odin
package main
import ti "thor:intrinsics"
add :: proc(a, b: int) -> int { return a + b }
zip :: proc(x: int) -> (a: int, b: int) { return x, x }
main :: proc() {
    v: ti.result_type_of(add(zip(1))) = 2
    if v != 2 { panic("sum") }
}
```

In the original comparison the ordinary declaration `v := add(zip(1))`
succeeded in check, build, run and vet. All four rejected the type
query as an unresolved callback signature. They accepted the query
with `add(**[2]int{})`. The calls differ only in how their two
arguments are supplied. The query now accepts the returned pair.
The original local log is `df-query-packs.log`.

<a id="open-compiler-bug--execution-inside-a-type-query"></a>

## Compiler repair — execution inside a type query

The [compile-time rules](../../docs/comptime-modes.md) exclude execution
of a type query's operand. [The formal rule](P3GeneralPlacement.lean)
preserves that exclusion at every depth, including an explicit `#run`.
The operand is now checked without executing the helper.
The following valid source previously failed `thor check --comptime=required`
at the inner call with the helper's panic.

```odin
package main
import "core:fmt"
unselected :: proc(x: int) -> int {
    if x == 0 do panic("unevaluated operand")
    return x
}
main :: proc() { fmt.println(size_of(#run unselected(0))) }
```

The ordinary `size_of(unselected(0))` passed. A direct evaluated
`#run unselected(0)` failed as expected. Type checking the expression
remains necessary even when its evaluation is suppressed.
See [the query control](P3GeneralPlacementCases.lean) and the
local `queryChecks.txt` log.

The Thor intrinsic previously had the same discrepancy. On this Mac
`thor check .` ran the helper and reported `type query executed`.
Replacing `#run halt()` with `halt()` or `#runtime halt()` passed.
The local `df-result-query.log` records all three. This is an observation
about the ordinary compiler. The [source rule](P3GeneralSourceQueryReading.lean)
continues to exclude type-only uses from written host jobs.

```odin
package main
import ti "thor:intrinsics"
foo :: proc(a: int) -> int { return a }
halt :: proc() -> int { panic("type query executed") }
main :: proc() {
    x: ti.result_type_of(foo(#run halt())) = 0
    _ = x
}
```

## Vet edits and observable lines

Run `python3 -m verification.phase3.metadata_edit`. The
[original](fixtures/metadata_edit/before.thor) prints 6 and 7. The first
line comes from a runtime caller location and the second from `#run`.
Before B7, removing the unused import also removed a line break.
The [historical output](fixtures/metadata_edit/after.thor) prints 5
and 6. This negative example stays in the model. The command regression
requires removal of the unused import, preservation of the line break,
unchanged output in all three profiles and a stable second edit.

[MetadataEdit.plausible](P3CaptureEdit.lean) proves that the edit passes
syntactic replay. The package reader treats an unreferenced ordinary
SDK math import as having no observable initialization effect. That
rule is specific to the SDK, excludes aliases and checks for namespace
references. Both original and edited sources run through the same
source semantics. `sameOutput` proves generally that equivalent,
deterministic, successfully terminating programs in this fragment have
identical output. `forbidden` eliminates **every** candidate location
map for the observed file replacement. `excludes` uses the edits field
of `Standard.Correct` to rule out that write on an admitted request.

Keeping the line terminator preserves both values in this example.
That is a control case. A general repair must also consider columns,
metadata in other configurations and changes to captured expressions.

## Standalone Odin and a sole declaration

```odin
package main
main :: proc() { if true { value := 1 } }
```

With ordinary options this is valid Thor. The compiler guide
[specifies a warning](../../docs/compiler-guide.md#compiler-diagnostics).
Odin rejects these original bytes. For standalone output Thor now inserts
a constant discard in the control block, preserving the initializer
and scope. Direct checking succeeds without a backend repair pass.
Ordinary `build`, `run` and `vet` still warn. The strict native warning
policy and explicit unused checks are separate tests.

The direct test uses a fresh temporary cache and runs `thor transpile`
first, then with `--no-cache`, then with the initial arguments again.
It checks the printed file with `odin check <path> -file` or the package
with `odin check <directory>`. It compares file contents before and after
checking. Only then does it run `thor check` in a separate output tree.
Passing a control means Odin accepted those exact files. Native checking
alone does not establish behavior preservation or prove a cache hit.

The pinned local Odin `dev-2026-10:8169255b9` also rejects the original
bytes without Thor involved. Before B7, with caching off, the emitted
file was identical to that input. `Witness.needsChange` proves that a successful
single-file translation cannot just copy bytes rejected by the independent
native reader under those settings. The native rejection in this example
is a test observation. It has not been admitted as a Lean axiom.

### Dependency paths

The command `python3 -m unittest verification.phase3.test_pilot.Pilot.test_unedited_packages_with_collections`
checks six further packages. The original inputs have no user flags.
After generation the test feeds Odin only the three collection paths
from `thor-manifest.json`. They are `__thor_project` at the generated
root and `__thor_runtime` and `thor` at the prepared runtime directory.
The test checks the names, locations and unchanged generated dependency
tree. It refuses extra flags, redirects in the test tree and environment
overrides. This test covers these default invocations only. It does not
validate the complete flag or SDK adaptation machinery.

The [subset probe](dependencies.py) makes eight calls per package,
holding the generated files fixed. The local run found the following
minimal accepted sets. These are observations about this revision.

| Input | Plain Odin check | Smallest successful collection set |
| --- | --- | --- |
| basic, parallel, imports, switch_comparisons | Missing collections | `__thor_project`, `__thor_runtime`, `thor` |
| no_alloc, big_numbers | Missing collections | `__thor_runtime`, `thor` |
| unused_block.thor, tested separately | Accepted | None |

[P3Odin](P3Odin.lean) makes these two readings explicit. The outer
claim fixes `collections`. The bare case is a comparison only.

* `bare` keeps the caller's original flags and supplies no extra mappings.
* `collections` preserves the caller's final bindings and adds the
  prepared runtime and project roots. The nearest enclosing generated
  manifest identifies the output directory. Its contents cannot choose
  any compiler option. The runtime location comes from the platform.
  The projection of this location, SDK mirrors, custom collection
  conflicts and the platform environment still need production review.

In both cases the test of the image uses the original working directory
and selected Odin executable. It cannot launch a different program,
supply new environment overrides, retry translation or modify files.
The reader starts with the exact returned file or full package. A missing
observation cannot serve as a native rejection. The direct Odin engine
is a trusted semantic input. The local tests exercise the convention
above, without establishing its universal correspondence.

### Standalone checked calls into the SDK

In [pure_calls](../../examples/pure_calls/demo.thor), a pure function
calls `math.sqrt`. The old standalone output called a generated member of
a private SDK copy, visible only under a driver-supplied `ODIN_ROOT`.
B7 keeps the public spelling for supported groups of checked contextless
scalar procedures. [The eligibility rules](../../rust/src/sdkmirror.rs)
inspect the actual targets and their bodies. B8 handles mixed calls by
publishing affected Odin packages and their dependent packages under the
project collection. Direct and transitive clients refer to one package
identity. The [mixed-call regressions](test_b8.py) use the original Odin
installation and collection paths alone.

Run `python3 -m verification.phase3.standalone_sdk` from the project root.
It checks the example, six smaller math programs and a
[time conversion](fixtures/nominal-timed/main.thor). Each gets one
transpilation and an independent Odin launch using the original SDK.
The probe checks the output, generated bytes and link text. A missing
member fails the regression. General SDK correspondence remains open.

### Collection directory spelling

The [compiler guide](../../docs/compiler-guide.md#project-inputs-and-output)
permits explicit collection paths. For example, place these files under
the same working directory.

```odin
// last=a/custom/def.odin
package custom
number :: 42
```

```odin
// entry.thor
package main
import "library:custom"
main :: proc() { if custom.number != 42 { panic("wrong collection") } }
```

Odin accepts the identical entry bytes with
`-collection:library=last=a` but forbids an equals sign inside a quoted
import. Thor used to copy that directory spelling into the import.
It now maps affected directory components consistently for emitted
files and their importers. The original paths remain available for
source diagnostics. The test covers explicit and shadowed mappings,
ordinary builds, runs, vet verdicts and direct checking.

[import_paths.py](import_paths.py) runs the original first and then
invokes Odin on the returned bytes before any checked command. It
compares every file in the output tree. A shadowed package returns 43
so choosing the earlier path also fails the control. The probe occupies
both default generated collection names. Its exit status stays nonzero
until every case passes, independently of the classification tests.

[P3Paths](P3Paths.lean) proves that the collection-aware reader uses the
final explicit binding of each name for any list of flags. `origin`
accounts for the two fresh roots, the built-in runtime and every other
mapping. `sourceAndTarget` proves the source and target lookups agree
and the list contains no duplicate keys. `Standard.withCollections`
carries that result to the request, receipt and independent Odin
judgment, conditional on the full obligations. `flagRoundTrip` proves
the original collection flag grammar retains arbitrary path text, including
additional equals signs, as long as the key has none. In particular a proof of correct path lookup cannot certify
an invalid rewritten import. The generated manifest can itself map
`thor` to the support runtime after calls to user packages are rewritten
to the generated project. Equivalence of those rewrites with the
original user choices remains an obligation.

<a id="open-compiler-bug--recursive-value-layout"></a>

### Compiler repair — recursive value layout

In a disposable copy of [specialize](fixtures/specialize), change
`amount: Amount` to `amount: Reading` in `models/data.thor`.
This would put a complete `Reading` inside itself, with no intervening
pointer. There is no finite layout. The Mac worktree `thor build`
terminated with a stack overflow (subprocess status −6) instead of a
diagnostic for the recursive type. The [boundary tests](../../tests/test_core_boundaries.py)
now require build and vet to point at the recursive type use in the imported file.

The [type cases](P3TypeCases.lean) require that the restricted package
reader cannot assign this record a layout. The remaining source rules
still owe the rejection and source location. No routine test needs to
abort the pinned compiler.

### B8 repair — runtime slice argument

Use [this project](fixtures/permissions/main.thor) with the last call
changed from `proxy(a, b)` to `proxy(b, a)`. The second parameter of
`proxy` passes the slice to a writer. Delaying evaluation with
`#runtime(a)` or `#runtime(a[:])` grants no extra permissions. The
[probe](permissions.py) now requires check, build and vet to reject
all three calls at the original argument, with the same declaration
and forwarding notes. It compares ordinary and JSON exits without
launching the disputed program. The [incompatibility theorem](P3PermissionTests.lean)
shows that an observed success on the corresponding modeled request
contradicts the public guarantee, assuming a supported installation
and fair schedule. The native log still requires an independent bridge
to that exact invocation.

### B8 repair — read-only callback in a procedure group

On December 23 the local Thor 0.41.12 accepted this program with
`check`, `build`, `run` and `vet`. Replacing `selected` with `put` at
the call produces a read-only callback error in all four commands.

```thor
package main

put::proc(a:[]int)->int{a[0]=1;return a[0]}
use::proc(x:$T,a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}
number::proc(a:int)->int{return a}
selected::proc{put,number}
main::proc(){a:=[42];v:=use(1,a[:],selected);_=v}
```

Only `put` has the required parameter and result types. The
[slice rule](../../docs/slice-access.md) requires checking the selected
body for writes even though the caller has a writable array.
The [source controls](P3GeneralSourcePortInstanceCases.lean) require
the error at the group argument and a related location at the
writer's parameter. The [B8 tests](test_b8.py) require that diagnostic
for the fixed group, an alias and both member orders. A mutating
overload with an incompatible element type remains irrelevant.

<a id="open-compiler-bug--type-parameter-inside-a-return-query"></a>

### Compiler repair — type parameter inside a return query

On the same Mac the source checker accepts the following in the
formal model. The compiler now accepts it too. It previously reported an undeclared `U` in
the return type, pointing at the input of `use`. The receiver infers
`U` from the argument. The enclosing procedure does not refer to
that type parameter by name.

```thor
package main
import ti "thor:intrinsics"

peek::proc(a:[]int)->int{return a[0]}
use::proc(x:$U,a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}
wrap::proc(x:$T,a:[]int,read:proc(#ro a:[]int)->int)->ti.result_type_of(use(x,a,read)){return 42}
main::proc(){a:=[42];if wrap(1,a[:],peek)!=42{panic("bad")}}
```

The original error persisted with `42` as the first argument to `use` or
`int` as the first input type of `wrap`. Moving the query to a
local variable type with an explicit `int` return avoids it. The
[controls](P3GeneralSourcePortInstanceCases.lean) keep the positive
case distinct from actually losing a callback promise.

### B8 repair — single-result queries on overloaded calls

The old compiler accepted `value := pick(increment)` but failed to
resolve the explicit query below. When Thor cannot select an overload
and every candidate has one result, Odin can type-check the same
unevaluated call. The ordinary call must still execute exactly once.
Multi-result queries need independent handling of result labels.

```thor
package main
import ti "thor:intrinsics"

increment :: proc(n: int) -> int { return n+1 }
use_int :: proc(f: proc(n: int) -> int) -> int { return f(41) }
use_flag :: proc(f: proc(n: bool) -> bool) -> bool { return f(true) }
pick :: proc{use_int, use_flag}

main :: proc() {
    value: ti.result_type_of(pick(increment)) = pick(increment)
    if value != 42 { panic("wrong result") }
}
```

The [B8 tests](test_b8.py) check paired calls from the
[group cases](P3GeneralSourceGroupPortCases.lean), including a result
pack, a default and a narrow literal. They also exercise both a
[spread and a named variadic argument](P3GeneralSourceVariadicGroupCases.lean)
and [specialized slice and callback constraints](P3GeneralSourceSpecializedGroupCases.lean).
Every pair runs in both declaration orders. The two possible return
types differ so an incorrect selection is observable.

### Open difference in variadic type inference

The [placement rule](P3GeneralSourceProbes.lean) uses the first supplied
element as type evidence, then checks all the others. For
`first::proc(v:..$T)->T{return v[0]}`, the [existing source controls](P3GeneralSourceRestCases.lean)
therefore give `first(42,1)` the type `int`. On this Mac both Thor
and Odin `8169255` report that there is no variadic input. Odin also
rejects two typed integer variables. Passing a spread or a slice by
label works. Keep the distinction visible when reviewing which
behavior Thor inherits. General parity is still open.

### B8 repair — operator diagnostics

The [operator probe](operator_diagnostics.py) compares the published
[power rule](../../docs/language-rules.md#expr-power) and the
[source obligations](P3ArithmeticBoundary.lean) with check, build and vet.

* `n ** -1` and `n ** (1-2)` are rejected for an integer parameter
  `n`. A dynamic exponent is checked at runtime. Negative exponents
  remain legal for floating-point powers.
* In `T in [int, Same] && T not_in [int]` the second comparison fails
  when `T` is `int`. The full failed predicate occupies bytes
  `[104,138)`. Separate comma-delimited clauses point to the failing
  clause alone. The tests also check offsets after multibyte text.

### Invalid source

For invalid source, generation may refuse immediately or emit unusable
intermediate Odin. The paired checked invocation must diagnose a cause
of the original rejection. A usage failure does not count. For example,
`thor transpile forbidden.thor -o:speed` can emit a file that Odin
rejects. The model pairs this request with `thor build`, since `thor check`
refuses the optimization option before reading the program. The
regression checks the write at byte 83. The option classes are compared
with [the CLI catalog](../../cli/help.json). This distinction is
formalized in [P3Commands](P3Commands.lean), [P3Standalone](P3Standalone.lean)
and [P3Exact](P3Exact.lean).

[P3Collections](P3Collections.lean) proves that adding project and
support roots with the first available underscore suffix terminates,
leaves existing lookups alone and gives both new roots distinct keys.
The native pilot exercises consecutive collisions and a gap in the
suffixes. It checks the generated manifest and invokes Odin on the
untouched file. The proof is about the modeled naming rule. The Rust
implementation still needs its correspondence proof.

## How to trace a rule

Use `python3 verification/phase3/handoff.py --status
python3 -m verification.phase3.definition_audit` for a short list
of missing definitions. It reads the same assignments as the worksheet
and separates unbound inputs from proof placeholders. A placeholder may
require an arbitrarily long proof. The list describes the current draft
and cannot certify it or replace the Lean check.

Run [handoff.py](handoff.py) to print a JSON work list. For example,
`rules.attr-unused.obligations.extent.outstanding` points to name
resolution and static diagnostics. Its `steps` list reaches the declaration
register, lookup, mandatory checks and rejection report. Each entry in
`steps` identifies bridge names and the relevant entries in `fields`,
where the Lean type can be inspected. Each production fact names its
required property and the source sites to review. D3–D5 carry independent
review or release requirements. A list of associated fields is a reading
guide and cannot prove the correspondence for a fact.

### What the definition inventory measures

Each rule also has a `definition_review` entry. The
[assignment table](definition_map.py) identifies the main missing work
and points to the closest Lean modules. The workbench checks that the
table covers every registered rule exactly once, including rules with
existing local proofs. These categories describe what the independent
end-to-end statement still needs.

| Area | Rules | Meaning |
| --- | ---: | --- |
| `partial` | 83 | A restricted source grammar exercises part of the family. General cases remain. |
| `source` | 0 | Extend the source meaning. A lower-level model or lemma can help without covering a raw program. |
| `command` | 2 | Account for the analysis and editing behavior of ordinary commands. |
| `implementation` | 9 | Connect compiler operations such as helper generation and cache reuse. |

The review lists 41 families. It gives no completion credit. A family can
span several implementation passes, and a single shared definition can
advance many rules. The figures therefore cannot be treated as percentages
or as a count of unproved theorems. The 189 outstanding baseline entries
track different obligations, including interactions. Neither inventory
measures every inherited Odin construct.

### Does this source still depend on a missing definition?

[Extension.classified](P3ActiveSource.lean) considers one physical
entry and its effective read replies. For every conclusive probe it
proves an equivalence. The selected source answer stays the same for
*every* implementation of the remaining rules exactly when the probe
names one of the existing readers. If the probe says `pending`, the
entire plan is delegated. Two distinct rejection lists suffice to show
the answer is still open. This is about dependence on an input to the
theorem. It does not establish the correctness of an existing reader.

[Eventual classification](P3ActiveSource.lean) proves every entry in a finite
physical store has a depth after which all probes give the same answer,
even for cycles or failed reads. The depth may depend on the project.
[The entire book is independent](P3ExtensionTotal.lean) of the unfinished source rules exactly
when no such entry reaches the remainder. This criterion concerns the
source input only. It cannot discharge any implementation proof.

A probe that needs more import steps gives no answer. The proof excludes
a change of classification between any two conclusive depths. No timeout
counts as a missing definition, a diagnostic or a successful verification.
For example, [the controls](P3DefinitionCases.lean) prove the ordinary
build, run and vet interpretations of numeric multiplication, string
repetition, array concatenation and a simple interpolated string independent
of the remaining rules. Printing a floating-point literal still delegates
to them, even though the Mac compiler accepts the program.

### Adding source rules without changing earlier answers

A reader gets the canonical request and the original prepared input.
It can return a complete source plan or defer. It has no argument for
the compiler outcome or a second opinion about the same input.
[Composition](P3Extension.lean) gives earlier readers priority. If two
readers agree on every overlap, their order is immaterial. Conflicting
diagnostics give a counterexample to unrestricted reordering.

Keep the current sequence in [Extension.active](P3ActiveSource.lean).
Both worksheets and the driver classifier see this same sequence.
A new answer closes a dependency precisely when the earlier reading
was open and the additional reader supplies a plan. A closed answer
can still be wrong. [Progress and preservation](P3ExtensionTotal.lean)
apply to all prepared inputs. Printing an ordinary floating-point
literal remains a checked example where the missing input still matters.
Even eliminating that input over the entire language leaves the six
ordinary obligations and the separate translation and editing duties.

### Exact numbers

[Exact values](P3ExactNumber.lean) use mathematical integers and
reduced fractions. Decimal places come from the original digits.
Integer division truncates toward zero. Nonzero remainders under
`%` follow the dividend and under `%%` follow the divisor. Arithmetic
rejects a zero divisor before using total operations in Lean.
[Expressions](P3NumberSyntax.lean) carry their reads. The current
straight-line reader accepts direct constructors, contextual literals,
selected constant requests and projections. It does not model the full
host process for arbitrary staged expressions.

[Assignments](P3NumberPlan.lean) evaluate each right side in the old
environment. A named copy receives a fresh logical generation. Prior
owners retire after the last right side. Deferred cleanup follows the
final binding in reverse registration order. [Validity](P3NumberLifetime.lean)
excludes any later use of an ended generation in a completed schedule.
The [machine](P3NumberRuntime.lean) distinguishes named storage, zero,
readback, allocation failure and release. It abstracts native limb
layouts, temporary scratch and reuse. A failed schedule delegates.
It does not diagnose an invalid source by itself.

[Five source cases](P3NumberCases.lean) check output and ordinary
selection. [Trace controls](P3NumberControls.lean) also check the
order of copies, releases and reads. [Joint delivery](P3NumberDelivery.lean)
still requires the ordinary command laws. Mixed native conversions,
general digit and staging budgets, other literal forms, aggregates,
calls, and full error and allocation behavior remain open.

### Runtime value hashing

[The value reader](P3ValueHash.lean) resolves explicit FNV64a through
`thor:basic` and named imports of `thor:hash`. String escapes and
literal byte slices feed the same byte operation. The seed modifies the
initial value. A single octet escape and a UTF-8 character need not
denote the same bytes. [The machine](P3ValueHashMachine.lean) has a
proof for every argument list and input stream. It emits the lines
in order, leaves shared storage unchanged and has no bad accesses
on this literal-only path. [Examples](P3ValueHashCases.lean) and
[ordinary consequences](P3ValueHashDelivery.lean) include a
successful `try_hash` and a comparison with `.None`. The default
algorithm, XXH64, user-provided storage, composite and cyclic data,
errors and the actual native implementation still need coverage.

### Interpolated strings

[Field reading](P3RichSyntax.lean) works on raw bytes. It calls the
interpolation lexer to find matching braces and keeps separate positions
for the value, dynamic width and literal suffix. A nested quoted string
cannot close the enclosing field. The [expression reader](P3RichExpr.lean)
uses ordinary name lookup and evaluation for both nested expressions.
[Layout](P3RichLayout.lean) separates the sign and base prefix, precision
digits, grouping and padding. The [width theorem](P3RichProofs.lean)
connects the rule to the shared writer for any prepared field and width.

A temporary borrowed by a print, length operation or enclosing field
survives its consumer and is then released. The manual form `f!"..."`
leaves cleanup to the receiving code. [Nested calls](P3RichChains.lean)
provide a general case. In a chain of unary calls returning string headers,
the caller keeps the argument alive through the outer consumer. The proof
uses the argument and call instructions from the expression reader and
has no bound on chain length. Each successful direct monomorphic application
uses the symbol selected by the resolver. The proof assumes this call shape
and a final borrowed use. It does not establish that arbitrary procedures respect
the lifetime of their arguments.

A named result gets a heap identity, so
reading an alias after a release must touch the same storage. The checked
`fn` ledger tracks the obligation across a call returning fresh text.
It rejects returning a borrowed input or literal. The
[forwarding example](fixtures/format_calls/main.thor) returns an owned
header, passes temporary arguments to nested procedures and checks
Unicode output. The [field example](fixtures/rich/main.thor) uses observable calls in a field, a
width and a later field. [Kernel tests](P3RichCases.lean) check the full
output and final ownership, malformed fields, a width trap and the exact
path to a released read. [Command consequences](P3RichDelivery.lean)
depend on correctness of the production implementation.

These cases cover signed machine integers, booleans and a subset of
text rendering, including quoted Unicode, hex and truncation by rune.
Remaining work includes further numeric verbs, arbitrary bytes, numeric
snapshots, additional public helpers, escape through arbitrary calls,
branch-sensitive temporary lifetimes and general host evaluation. The command model
allows a sound abstention by vet. A warning is separate from a verdict.

### Bundled imports and allocating helpers

[Library openings](P3Library.lean) belong to the importing file. The
package reader recognizes the bundled API only for the installed Thor
collection. A different root produces ordinary project dependencies.
Wildcard, explicit alias, qualified and selected imports expose different
names. A local can shadow a bare import. The inventory test compares
the public names for `thor:basic` against its declarations, excluding
private helpers. Reserving a name does not assign it behavior.

[Calls](P3ServiceCalls.lean) cover the default, single-argument
`basic.print` and the allocating `format`, `format_options`,
`format_plain` and `group_integer` interfaces for supported scalars.
Static grouping selects the overload. Alignment and fill are literal
options. A runtime width is evaluated at its written position.
[Ordering](P3ServiceProofs.lean) preserves the two borrowed arguments
through allocation, restores their positions and unwinds cleanups in
reverse. The resulting string belongs to the caller. In particular,
printing a helper result does not schedule the automatic release used
for a temporary interpolated string.

The [library](fixtures/library/main.thor) and [selection](fixtures/selections/main.thor)
programs have [kernel checks](P3ServiceCases.lean) and
[ordinary command consequences](P3ServiceDelivery.lean). The tests include
a second file without its own import, a redirected collection, a static
grouping error, a dynamic width trap and an alias read after release.
The language rules still need the rest of the helper surface, including
variadic printing, buffer destinations and borrowed views, custom allocators,
registration and the implementation of the bundled packages in the target.
Opening a package is separate from proving its implementation correct.

### Integer slice operations and Boolean reductions

The [series program](fixtures/series/main.thor) passes a generic procedure
to `fmap`, sorts a copy, filters it through a callback variable with
reordered named arguments, and sums a subview. The [reader](P3ServiceCalls.lean)
uses the same file bindings as other library calls. The [machine](P3SeriesRuntime.lean)
reads each element from live storage before dispatch. A map stores the
returned value before the next read. A filter keeps the original element
only on a true result. A signed sort preserves duplicates and the original
slice. The reference uses insertion sort for kernel evaluation. Its
[proof](P3SeriesProofs.lean) requires an ordered permutation, independent
of which sorting algorithm the library uses. Addition wraps at 64 bits.

The [reduction program](fixtures/reductions/main.thor) distinguishes
short-circuiting inside the Boolean reduction from evaluating every
argument at the call. It includes empty calls, effects after a decisive
value, pure functions and required compile-time evaluation. The
[kernel cases](P3SeriesCases.lean) and [delivery consequences](P3SeriesDelivery.lean)
include a released alias passed to `sum`. The access supplies a lifetime
witness that rules out a safe verdict. An undetermined verdict is allowed. These
definitions cover the supported scalar calls, integer slices and
successful default allocation. Other element and callback types,
spreads, custom allocation and failure behavior still need definitions.

### Collection comprehensions and sets

The [reader](P3Gather.lean) evaluates range endpoints or the input
sequence once before introducing the iteration bindings. A name can
shadow its source. A literal captures its values while a slice or
dynamic array retains a view. A later iteration can observe an update
through another alias. A failed filter skips the output expression.
For a map, each retained row evaluates its key before its value.

The [operations](P3GatherRuntime.lean) accumulate private rows and
publish one logical owner. Spreading a view and looking up a key both
require readable storage. Logical rows describe integer keys and values
without specifying the allocator's physical hash table layout or its
iteration order. The [proofs](P3GatherProofs.lean) cover ordered
concatenation, key uniqueness, preservation of other entries and
last-write lookup, including duplicates.

The [kernel cases](P3GatherCases.lean) check three complete programs,
a forbidden immutable write and lifetime failures for a set alias, a map
alias and a released comprehension input. The [command consequences](P3GatherDelivery.lean)
exclude a safe verdict when a path witnesses such a failure. They allow
an undetermined verdict. The source fragment covers one integer range
or sequence, an optional filter, set literals and successful default
allocation. Nested generators, general element types, map literals with
feature flags, allocator failure and unordered traversal still need work.

### Named zip views

The [reader](P3Zip.lean) captures the arguments in written order, once
per label. Each label has a private header slot and the binding records
one common length. It borrows only the original element storage. The
[extent proofs](P3ZipProofs.lean) identify the signed minimum for
arbitrary nonempty lists of representable lengths and the exact byte
offset within each possibly shifted column. Selecting a row cannot grant
release rights. The [operation proofs](P3ZipAccess.lean) distinguish
allocations in argument expressions from zip itself and trace an indexed
write to the selected column's access demand.

The [program](fixtures/columns/main.thor) observes the same storage
through different offsets and mixes mutable and read-only columns. The
[kernel cases](P3ZipCases.lean) include single and empty inputs, the
first disallowed row of a longer column, overlapping destinations and
both spellings of a forbidden write. They also exhibit an access after
release. [Command consequences](P3ZipDelivery.lean) require the original
error spans and preclude a safe verdict on that path.

This covers inferred local zip bindings over named integer slices and
their direct subviews. Length belongs to the whole view. A column
multipointer has no separate slice length. General first-class views,
negative constant selectors, named row iteration, other element types,
promotion and propagation through calls still need source rules.

### Repetition and sequence concatenation

[Constant values](P3Constants.lean) distinguish text bytes from sequence
elements. The two orders of string multiplication have the same result.
An empty operand permits every nonnegative count. The 16 MiB limit
applies to the resulting byte length, with equality allowed. For example,
`"\xff"` contributes one byte and `"\u00ff"` contributes two. Each
escaped surrogate in an ordinary string contributes the three UTF-8 bytes
of U+FFFD, even when two escapes form a surrogate pair in JSON. A format
fill must itself denote a Unicode scalar. The
[proofs](P3ConstantProofs.lean) relate the mathematical product to the
division guard and show that a successful result retains its nominal type.

[Selection](P3Choice.lean) collects the operands of a `++` chain, including
grouped subchains, before choosing an element type. A typed or named
operand takes priority. With bare literals alone the first nonempty one
determines the type. A name fixes the type permanently. The [chain theorem](P3ConstantShape.lean) gives both directions of
acceptance once the reference type has been selected. It preserves each
original cell in order, even for nested slice origins.
[Source checks](P3ConstantCases.lean) cover explicit widths, partial
groups of empty operands, zero-filled arrays and nonconstant repeat
counts. The [multi-file cases](P3ConstantImports.lean) change a
dependency while keeping the caller unchanged, then switch between
qualified and selected imports. Duplicate text cases in a compile-time switch compare decoded
bytes. An unsupported or duplicate selection has no successful derivation
through this reader.

[Rendering](P3ConstantOutput.lean) is specific to one argument of
`fmt.println`. Only the final print consumes display bytes. The model
does not turn an array into a string argument to arbitrary functions.
[Delivery](P3ConstantDelivery.lean) derives the required output and two
mandatory failures from the ordinary command claims. More general
expected types, typed record literals, slice use at runtime, full library
formatting and general error recovery remain open.

## Proof structure

`check.py` reconstructs PhaseTwo from the pinned declarations and proof
bodies. It compiles the additional imports, embeds the exact reviewed source
files, elaborates the proof modules and checks the kernel dependency graph
in another Lean process. Only standard logical premises are admitted.
No placeholder proofs enter this build.

* [P3Standard](P3Standard.lean) states the external goal as
  `Standard.Correct book tools`. A reference fixes the options, published
  interface, permitted calls, allowed and required outcomes, host traces
  and mandatory errors for raw requests. [P3Transfer](P3Transfer.lean)
  derives this result from `Standard.Obligations book tools`. It requires
  both directions of domain correspondence, the original settings, the
  exact valid behavior and the mandatory diagnoses. The operational reader
  can be constructed in the proof. It cannot define the expected answer.
  [P3StandardTests](P3StandardTests.lean) refutes omitted inputs, changed
  errors, broadened observations, erased requirements and a successful
  retry offered in place of accepted standalone output. The theorem is
  relative to a reference. The 94 rules are not yet a closed Lean value
  of type `Book`. Equating the reference to the candidate reader would
  defeat the purpose of this check.
* [P3Statement](P3Statement.lean) states the inner goal as
  `Statement.Full specification processor`. This refers to the exact
  reviewed sources. It quantifies over admitted requests, applied settings,
  histories, entry points and executions. The specification fixes Thor,
  the Odin engine, dependency policy and resources. The processor fixes the behavior of
  the external toolchain and the events exposed by a run.
* `Work.discharge` reduces that goal to `Work.Realizes specification processor`.
  A proof can construct the six auxiliary witnesses for loading, resolving,
  translating, assembling assets, interfacing with the backend and decoding
  the cache. No witness can change either fixed input. `Work.impossible`
  proves a counterexample still defeats every choice of these witnesses.
* [P3Consequence](P3Consequence.lean) recovers a run for each permitted
  context and proves equality when the source has a single outcome. Its
  `warningBug` theorem requires a real entry, the original bytes and the
  independent native refusal. The local executable tests check those premises.
* [P3Root](P3Root.lean) defines the parameterized boundary, implementation,
  induction strategy and register interpretation. `Parts` contains the
  data still required for the production binding. `Proofs` is a proposition.
* [tasks.py](tasks.py) generates the 67 explicit premises in
  `Production.Work.Goals`. Twenty-five branches have a progress claim
  and a terminal claim. [P3Emission](P3Emission.lean) derives the other
  six pairs from successful, disjoint resource assembly and compatibility
  of shared bundles. Fifteen further claims cover the cache, scope,
  origin and launch guarantees, command settings, dependency observations
  and deferred rejection. Use `--goals` to print their identifiers and types.
* [P3Cut](P3Cut.lean) derives all four intermediate judgments. When
  inputs meet at the same state, the continuation must satisfy each
  origin. It cannot choose which obligations to retain.
* [P3Extraction](P3Extraction.lean) derives the adaptive request tree
  from the same processor and entry state as ordinary execution. Its
  read count uses the actual finite derivation. The disk selects the
  replay branch. The proof requires the processor's reply to agree at
  every lookup, even when both continuations return the same artifact.
* [P3Fair](P3Fair.lean) fixes compiler scheduling. Each continually ready
  task receives service. Every finite sequence of choices extends to a
  fair schedule, with arbitrary prior and concurrent cache edits. No
  obligation about scheduling the translated program is discharged by this.
* [P3Argv](P3Argv.lean) groups options before interpreting operands.
  `lossless` reconstructs the complete original argument list.
  [P3Input](P3Input.lean) resolves the literal path before collection
  fallback and selects the file or package through the effective overlay.
  Bindings use canonical absolute keys with slash separators. A negative
  listing on a resolved file distinguishes it from a directory.
* [P3Options](P3Options.lean) preserves working directory, executable,
  action, argument and collection boundaries. [P3Load](P3Load.lean)
  requires driver agreement on the input root and source settings.
  [P3Requests](P3Requests.lean) exercises collisions, paths, overlays,
  explicit tool choices, both dependency policies and missing observations.
* [P3Exact](P3Exact.lean) connects the input, original bytes, native
  executable, exit snapshot, exact command and resulting behavior in
  one proof. Its `allPrefixes` result covers arbitrary finite compiler
  scheduling choices. The kernel audit independently restates both
  generation and error-location consequences.
* [P3Literal](P3Literal.lean) and [P3Imports](P3Imports.lean)
  read package paths in the original syntax, including escaped Unicode.
  They collect import rows throughout the file, preserve lookup order when
  flags repeat and keep installed library references distinct from user
  overrides. A built-in SDK import stays in the syntax and goes to SDK
  resolution. It does not enqueue another user package.
* [P3Syntax](P3Syntax.lean) and [P3Walk](P3Walk.lean) give the source
  interpreter a project derived from the caller's own filesystem. A
  larger search index preserves the entire successful read log and
  result. Any finite completion can witness the limit. There is no
  fixed maximum. A reported missing dependency can reach diagnostic
  handling. An unanswered query cannot.
* `Reach.source` in [P3Exact](P3Exact.lean) characterizes inclusion
  without referring to a work queue. Each reachable file must be read.
  Its tree occurs exactly when an import path reaches that file and
  the independent parser selects and parses it. The theorem is conditional
  on the full obligations. It does not establish that the current grammar
  accepts all legal files or that all judgment rules are implemented.
  [P3SyntaxTests](P3SyntaxTests.lean) covers cycles, missing and unanswered
  dependencies, ignored malformed files, repeated imports, overrides,
  test filtering and the three single-file controls.
* [P3Bindings](P3Bindings.lean) derives lexical slots from the syntax
  tree and original bytes. It checks unconditional direct assignments
  in ordinary enclosing scopes. [P3BindingTests](P3BindingTests.lean)
  includes grouped names, shadowing and UTF-8 locations. The compiler
  route must use the same slots. Indirect writes, conditional declarations
  and other type-dependent cases require additional source laws.
* [P3Scope](P3Scope.lean) makes eligibility depend on a finite byte
  store, readable entry and external tool profile. An otherwise eligible
  request can be excluded only by an infinite required computation.
  [P3Host](P3Host.lean) defines compile-time jobs with adaptive reads,
  state and value continuations. Finite and infinite outcomes follow the
  evaluator step relation. [P3HostTests](P3HostTests.lean) checks the
  effect trace and distinguishes traps, wrong arity and missing replies.
* [P3Inventory](P3Inventory.lean) requires all active packets from the
  actual walk in order. Each packet must equal the independently
  parsed tree. An absent result no longer makes that equality optional.
  This requirement is on the proof of a successful translation.
  Unsupported valid examples still count against the claim. A direct copy must match its source slice. Empty
  directory keys, slash-terminated directories and rooted names have
  consistent spellings in loading, name resolution and diagnostics.
* [P3Origins](P3Origins.lean) constructs the file map from the independent
  source reader's effective file queries. Each primary and related site
  in a required diagnostic must fit bytes actually read, including
  overlays and the paired check for generation.
* [P3Entry](P3Entry.lean) selects the exact named file or reads the
  complete immediate package before interpretation. It rejects absent
  inputs, malformed argument boundaries and empty packages.
* [P3Launch](P3Launch.lean) exposes the executable, argv and environment
  of the final native command. Its target entry must agree with the
  image entry. The consumed bytes have to be the final revision.
  `Launch.Law` is an obligation to show that both Odin readings agree
  on ABI, permitted contexts and behavior. Lean proves how to transport
  preservation through that agreement.
* [P3Surface](P3Surface.lean) checks the independent target reader's full
  dependency trace against the visible filesystem at exit. Its local
  query vocabulary uses `.listing` for regular children and `.binding`
  for the Odin members of a directory, in canonical key order. A new
  member in an imported package or a formerly absent file can invalidate
  the trace. Only a complete read can establish rejection.
* [P3Execution](P3Execution.lean) proves the equivalence between preservation
  and the operational law on decoded programs. A coherent execution must
  account for worker order, ownership, entry points and required outcomes.
  These runtime facts cannot follow from unreachable printer states.
  [P3Extent](P3Extent.lean) ties these results to the same isolated
  route and delivered program on each invocation.
* [P3Witness](P3Witness.lean) requires the unmodified ordinary warning
  example and the positive control as admitted requests for both commands,
  alongside the invalid write. `Work.warning` derives standalone delivery
  of the warning example on the admitted platform for every permitted
  history. This pins a minimum scope without defining validity by examples.
* [P3Receipt](P3Receipt.lean) checks the final printed path, all immediate
  Odin files in a returned package and the selected tree against an exit
  snapshot. [P3Native](P3Native.lean) follows the same run from launch
  through exit. `Scaffold.physical` re-reads the exact bytes and recovers
  the target judgment using the initial request settings. Correct
  extraction of that snapshot and the actual options decoder remain
  production obligations.
* [bridges.py](bridges.py) checks the original 47 claim signatures and
  four joins against the conditional construction. [P3Chain](P3Chain.lean)
  connects the actual intermediate results of one request. The final
  statement adds the generation guarantees. [audit.lean.in](audit.lean.in)
  independently restates the required types and checks their dependencies.
* [library.py](library.py) links reviewed propositions and proof terms to
  their exact scope. The register contains 1,190 keys, including 626 rule
  obligations. Of these, 189 still have no model theorem in the release
  record. [P3Extent](P3Extent.lean) requires program-wide properties.
  Classifying claims by kind does not establish the particular implementation
  facts of all 54 requirements and seven combinations.

## Independent source meaning

[Reference.extend](P3Reference.lean) fixes the behavior of a family of
programs before any proof is supplied. It covers a default invocation
of build, run, vet, check or transpile on a single `main.thor` containing
the [scalar grammar](../../proofs/ThorScalar.lean) with an empty `main`.
The target must be a supported 64-bit little-endian host with the default
settings. The file may contain arbitrarily many immutable bindings. Each
takes a decimal literal times, plus or minus the preceding integer.
The last expression supplies the return value.

The reference checks the original octets, including a round trip through
the byte representation. Its expected answer uses modular arithmetic.
`slots` proves that the named-slot evaluation returns those bits, with a
single initialization for each distinct local. `fixed` proves that the
rest of the language cannot change any covered answer. `elsewhere` and
`idempotent` prove that other inputs retain their interpretation and
applying this definition twice has no further effect.

The conditional results `allCalls`, `builds`, `runs` and `vetDoesNotAccuse`
then require the generated package to implement those calls, the
published application to run silently, the child to exit successfully
and vet to avoid a false accusation. A genuine analysis gap may still
produce undetermined. The closed [directory tests](P3ReferenceTests.lean)
use the [same file](fixtures/arithmetic.thor) as the local compiler tests.
They also check truncated bytes, an out-of-range octet, changed operands,
duplicate names, another operator and signed overflow. The negative
cases must go to the rest of the reference, which may accept them.
Failing to match a specialized grammar is never a source error by itself.

### One execution behind the three commands

[Reviewed.standard](P3Reviewed.lean) installs the scalar rule first.
For all other inputs the worksheet takes a [source plan](P3Plan.lean)
rather than an arbitrary table of classifications and safety reports.
The plan can require a physical lookup, demand a host computation,
identify an error with original sites, or give a program. Only an
infinite required host computation can leave a prepared, supported
request without an answer. The source rules must still identify the
right computations and errors. A missing operational proof cannot
be used as evidence of divergence.

For plain `build`, `run` and `vet`, [threeCommands](P3SameProject.lean)
uses one decision on the same platform, prepared project and effective
store. It removes the verb and run arguments from source selection.
It preserves runtime arguments at launch, the original command settings,
working directory, stdin and overlay contents. Test builds, settings
changes and editing modes remain distinct. The three attempts can have
different cache histories and schedules. This is a consequence of the
conditional compiler theorem. It does not assume that a successful vet
process makes the compiler correct.

[Installation](P3Installation.lean) now groups the ordinary services by
platform, selected Odin tool and **ordered** collection flags. Plain
`check` and `transpile` participate along with build, run and vet.
Presentation options, bypassing the cache and changing arguments after
`--` do not pick another service. An explicit cache directory still
requires its own availability check. Editing policies, tool overrides,
test builds and behavioral options remain distinct. This grouping never
changes the actual arguments sent to a command.

[Five-command agreement](P3Joint.lean) starts with one physical selection.
Each other request supplies only facts about its CLI words. Correctness
then requires the original accepted meaning or original rejection for the
same project under distinct fair attempts. In the valid case the first
standalone output must pass the native interpretation directly. For
invalid input the raw output may be unusable, while the checked command
must reject it. A check or retry cannot substitute for valid standalone
delivery.

[Availability](P3Availability.lean) uses the mandatory positive and
negative controls to show that a proof cannot leave the plain commands
out of the domain. [The literal family](P3Floor.lean) constructs a finite
directory containing exactly the source of each nested declaration.
The platform must be fixed before the depth and branch contents are
chosen. [Delivery](P3FloorDelivery.lean) then requires an actual
process exit for all three ordinary commands on each of these inputs.
The built image and the child must both return silently for every
argument list and well-formed input byte sequence, preserving that input.
Vet may report an explained gap. It cannot report an unsafe trace for
these declarations. [Negative controls](P3FloorTests.lean) separate
empty input alone, silently consumed input and an invented memory fault.
This is a consequence of the proof obligations. The known
unused-local counterexample still prevents a closed proof.

[Joint delivery](P3Ordinary.lean) drops the premise that vet reported
safe. Given supported ordinary requests, fair attempts, a common project
and terminating required source work, the correctness claim has two
consequences. A mandatory error must yield the same ordered causes on
all three commands. Otherwise the published binary and the launched
child must both have executions under the run command's arguments and
stdin. They must preserve every required choice. When the source admits
one observable answer, both must give that answer after mapping source
locations. A safe verdict additionally requires a real source execution
behind each answer. An unsafe verdict requires a reachable failing
access. Exit status zero alone does not imply safety. The
[examples](P3OrdinaryTests.lean) derive both branches from fixture bytes
without assuming the compiler's outcome.

[Command selection](P3Profile.lean) also covers the same entry with
different reporting and cache controls. Under the same host and
collection mappings, changing to JSON diagnostics, disabling the cache,
selecting a cache directory, or asking vet to show or summarize its gaps
preserves the source decision. The [proof](P3Presentation.lean) takes
one prepared entry, the second parsed command and tool support. It
derives the second entry, including overlays, without assuming a
successful source read under that command. The language rules still
see all selection flags. The actual invocations retain their own
options and child arguments.

Under the command correctness theorem, a safe vet report and a
witnessed unsafe report for these two invocations are incompatible.
This implication permits an undetermined report. It does not require
identical diagnostics or search strategies. [Cases](P3PresentationTests.lean)
include live and retired storage, the original immutable write error
and negative controls for an alternate Odin tool, a changed collection,
editing and strict lint policies.

The [runtime](P3Flow.lean) takes successive instructions from the source
control state. It handles allocation generations, reads, writes, release,
relocation and indirect calls itself. The same instruction determines
the attempted operation for vet and the next observable action. Unknown
operations block a safety proof and cannot witness a definite failure.
They still have to obey the specified runtime behavior. An illegal
access leaves the subsequent result unspecified. Earlier observable
effects must still agree. The reference covers finite returns, traps,
silent divergence and infinite output. A required choice has to be
a real execution.

Lean checks the following links for **every** plan.

- `grounded` recovers the scalar rule or a runtime with this interpreter
  from each positive decision. The author cannot supply an unrelated
  memory graph alongside the machine.
- `actualFailure` recovers an execution prefix ending at an illegal
  attempted operation. Reported sites can omit internal steps and must
  preserve order, with the actual failure last.
- `covers` and `noFault` show that a safe startup has no such prefix.
  `published` applies this to the observations of the linked image.
  This result concerns startup from the project's empty initial heap
  with arbitrary process arguments and stdin. It makes no assertion
  about an arbitrary client calling a procedure with malformed inputs.

### Executable source rule for nested blocks

[Blocks.read](P3Blocks.lean) and [Blocks.step](P3BlockSteps.lean) handle
a second closed grammar, under the same default 64-bit conditions.
A single `main.thor` uses the literal package, fmt import and main
header in [scopes.thor](fixtures/scopes.thor). The body uses space
indentation, LF, one statement per line and at least one print. Names
are a lowercase letter followed by zero or more digits. There is no
shadowing of a visible name. The grammar includes four integer binding
forms, literals in 0 through 2⁶³−1, reads, single binary operations
`+`, `-` and `*` with a typed operand, assignment, signed comparisons,
Boolean conditions, nested if/else, conditional loops, bare return and
decimal output. Storage forms cover `make([]int, 1)`, full views,
element zero, owner deletion and deferred owner deletion. More complex
files, including multiple independent write errors, go to the remaining
source rules as a whole. This grammar has no execution depth limit.

[Kernel examples](P3BlockTests.lean) and
[command bindings](P3SameProjectTests.lean) cover all of the following.

| Same source as the Mac regression | Checked result |
| --- | --- |
| [scopes.thor](fixtures/scopes.thor) | The loop mutates a view four times. Main prints 10 and returns through deferred release. Every initial argument list and stdin is safe. |
| [retired.thor](fixtures/retired.thor) | A stale read is reachable. The six original spans run from procedure entry through allocation, two bindings, release and the failed read. Only vet inspects the program in the native test. |
| [locked.thor](fixtures/locked.thor) | Static checking rejects the skipped assignment at bytes [88,89) with a note at [52,53). |

[Finite checks](P3FlowChecks.lean) justify the witnesses. Running out of
steps proves nothing. A successful finite check yields a general safety
invariant only for deterministic control and coverage of every startup.
For deterministic control, `exclusive` also rules out any competing
finite or divergent outcome. A longer coherent output prefix cannot
exist after a terminal state. Changing stdin after entry cannot alter
an instruction that never reads it. The independent rules for the
remaining syntax, operations and target profiles still need review. In particular the machine cannot by itself
prove that a future source definition emits the right instructions, that
an opaque foreign contract describes reality or that the shipped Rust
frontend constructs the intended scopes.

### Calls, argument evaluation and shared memory

The third executable source rule is part of [Reviewed.standard](P3Reviewed.lean).
It reads the selected package after command normalization. It cannot
see a proposed type, a compiler trace, the native output or a vet verdict.

1. [Call syntax](P3CallSyntax.lean) groups matched tokens, keeps original
   file and byte positions, and builds all signatures before checking
   bodies. Forward calls, cross-file calls and recursive calls use the
   same package table.
2. [Expressions](P3CallExpr.lean) bind actuals to formal types, use the
   reviewed precedence table, evaluate operands in source order, and
   suspend the right operand of `&&` and `||`. [Bodies](P3CallBody.lean)
   check both arms of an `if`. An assignment to an immutable local
   requires an error even when its branch is never executed.
3. [Execution](P3CallSteps.lean) saves the caller's local cells, remaining
   operands and scope stack. Each call gets its own activation. Returning
   skips later statements and unwinds registered releases before passing
   results back. The heap is shared across calls. It is never restored
   from a caller snapshot. An early return cannot resurrect storage.
4. [Proofs](P3CallProofs.lean) connect deterministic finite startup to
   published bytes, child execution and shell status for any matching
   program. The command results assume the general compiler theorem.
   The source executions, including safety and failure, do not.

The [call fixture](fixtures/calls.thor) evaluates two printing arguments,
passes a view to a writer, calls a recursive sum, skips two printing
operands and returns a value through deferred release. Lean proves exactly
`2`, `3`, `29` on separate lines, with the initial shared state restored,
for every startup argument list and stdin. The Mac compiler matches the
output. Its vet currently reports `undetermined` for this safe example.
Soundness permits that outcome. A complete checker would require a
stronger theorem. The [stale argument](fixtures/call_stale.thor) has a
seven-site failure ending in the callee. The Mac vet reports that same
trace. The regression never executes the invalid access.
See [startup proofs](P3CallTests.lean) and [boundary cases](P3CallCases.lean).

This rule handles a restricted 64-bit package grammar. Use plain ASCII
filenames with alphabetic stems, package `main`, an optional file-local
`core:fmt` import, monomorphic `proc` and `fn` helpers, named
individual arguments, integer and Boolean expressions, single results,
and integer slices with full views and element zero. Only a subset of
declarations, loops, returns, deferred releases and calls is covered.
The parser uses source size for structural descent. Runtime call depth
has no fixed limit. Other forms delegate the entire input to the
remaining source definitions. In particular, overloaded or indirect
calls, generic types, additional imports, compile-time work, non-default
profiles and general diagnostics remain open.

### Local packages, collection roots and the import graph

The fourth source rule uses the same call semantics with a separate
[import reader](P3PackageSyntax.lean). It handles ordinary project
imports, explicit qualifiers, selected names, `_` with a selection,
and `*` with the original qualifier retained. It resolves a named
collection at the last binding. Only the destination's own declarations
enter the export table. Each file gets its own import scope. A spelling
like `../leaf` determines a default qualifier. A directory lookup
determines physical identity. Several spellings can share one file.

[Discovery](P3Discovery.lean) follows a finite store until the frontier
closes or a read fails. The proof counts unseen requests, then remaining
queue entries. A cycle therefore cannot force endless rediscovery.
[Linking](P3PackageLink.lean) checks the package dependency order
separately from recursion inside each package. A failed probe with a
small step count makes no claim about the eventual answer.
[Persistence and fallback](P3PackageProofs.lean) show that extra steps
cannot change a successful probe and that a project with no matching
probe passes through to the next rule. This includes cyclic packages
and requests that need diagnostics outside this rule.

For any closed walk, matching outgoing requests on the visited files
suffices to replay the entire walk. Under that agreement, a successful
load from the same root must produce exactly the ordered source list.
[The kernel checks](P3PackageCases.lean) compare requests from the
independent reader and the packet parser for the [same project](fixtures/modules).
Dropping both dependencies fails that comparison. The two readers
share the lexical scanner and path primitives. This is a checked
example of agreement, not a general parser equivalence proof.

[The startup proof](P3PackageTests.lean) gives output `21` for arbitrary
arguments and stdin, and proves that every attempted memory operation
in this example is legal. The general theorem would require the same
answer from the published binary and run child and preclude an unsafe
accusation from vet. The native tests check the ordinary commands and
direct Odin, change one dependency so the answer becomes `24`, then
restore it. In this example the Mac vet returns `safe`.

The grammar retains the call rule's expression and statement limits.
It accepts only simple Thor filenames, distinct package names, a
single main package, and unambiguous procedure bindings. SDK behavior
here is limited to the existing `core:fmt` support. Project inputs with
other SDK facilities, test selection, conditional files, attributes,
more general types and declarations, or extra flags need further rules.

### Record layout and generic calls

[Type judgments](P3Types.lean) resolve aliases and grouped parameters
in the declaring file. On the admitted 64-bit profiles a Boolean has
size and alignment one, an integer eight. Plain records align each
field and round their final size up to the largest field alignment.
The layout retains offsets of nested Booleans for validating an
external call. Named initializers evaluate in source order even when
fields have a different declaration order. Omitted named fields begin
at zero. Positional lists must supply every field unless empty.

[Instance construction](P3Instances.lean) substitutes plain types for
`$T`, checks repeated uses for agreement, and inspects both sides of
conditionals, short-circuit expressions and loops. The closure starts
with monomorphic functions. Recursion to the same instance reuses its
body. For a template with `k` different variables and `r` record types,
at most `(r+2)^k` plain assignments exist. The reader visits requested
instances only. This bound limits construction, never execution.
Incomplete construction and unused templates delegate to later rules.
The original closure supports plain type variables. The [callback
extension](#pure-callback-values) instantiates compatible function values.
General constraints, default arguments, overloaded calls, arbitrary
generic containers and pointer layouts still need definitions.

[General proofs](P3TypeProofs.lean) check the argument and result
substitution, the origin of newly installed bodies, the target and
argument order of every admitted generic call, and the exact bytes
changed by a field store. [One whole example](P3InstanceTests.lean)
resolves five instances in three files and produces three lines
`2`, `3`, `2` for arbitrary initial arguments and stdin. The command
consequences depend on `Standard.Correct`. They require this behavior
from the build image and run child and exclude an unsafe verdict.
[Cases](P3TypeCases.lean) vary field order, instance selection, input
bytes, type identity, aliases and the recursive body. The reader
does not assign an operational result to a malformed instance.

### Compile-time requests in typed calls

[Phase selection](P3Policy.lean) distinguishes required work, optional
folding, runtime barriers and override mode. The typed reader keeps
the use site and the concrete enclosing function on each request.
[Preparation](P3Stage.lean) substitutes earlier results and inspects
both arms of unknown tests. A known dead arm, skipped lazy operand or
zero-trip loop contributes no request. A pure call needed to decide
whether a directive is active may have to be evaluated even in required
or debug mode. In that case its value informs selection and its runtime
instructions remain in place. A read of a runtime binding is still a
runtime input, including an immutable binding initialized with a literal.

[The scheduler](P3Schedule.lean) resolves nested directives before their
consumers and follows dependencies into later procedure bodies. A host
request executes the [same call machine](P3Work.lean) in fresh storage.
Only one well-typed result with no shared references can be reconstructed
by these rules. An executed job cannot silently fall back to runtime.
The [selection proofs](P3StageProofs.lean) show that every selected key
belongs to the original program and is fresh. Site count bounds the
number of choices. `Stage.enough` proves that extra scheduling steps
do not change the schedule. This puts no bound on a running helper.
`Stage.meaning` proves both directions. The plan accepts a behavior
exactly when some finite replay witnesses the same runtime program and
host events. `Stage.once` proves that a successful trace uses only original
sites and never repeats a site in one specialization. A replay can
also witness a required rejection. Exhausting
a particular replay budget establishes neither.

In the [fixture](fixtures/staging/main.thor), five of eight requests
execute. The [checked derivation](P3StageTests.lean) gives `6`, `9`,
`10` and rules out an unsafe verdict. [Changing one argument](P3StageCases.lean)
activates an invalid read at bytes 341–345. Under `Standard.Correct`,
all three ordinary commands must refuse the edited program at that
location. The Mac compiler reports `undetermined` on the original and
rejects the edit. The soundness contract permits an inconclusive report.
It does not require vet to reproduce a full derivation.

This covers a restricted grammar of closed plain results. Owned host
values, general eligibility and purity, all target representations,
the full range of compile-time selectors, effects of host libraries and agreement with the
actual helper implementation and cache remain open.

### Source classification by local steps

[Bridge.bySteps](P3SourceRoute.lean) offers a second route to
`Standard.Correct`. Given an entry in the physical input domain, show
that parsing reached the packet list, local binding checks built the
pages, and the two plans match. An early error instead needs a finite
read of an incomplete view with exactly the reference rejection. The
proof uses stability of completed reads at larger bounds. It derives
the domain in both directions, the settings, the accepted behavior and
the ordered rejection causes. The literal minimum, production implementation
and command laws remain separate premises. The audit traces this route
through proof terms as well as the ordinary worksheet.

[Related](P3HostBridge.lean) follows the replies of the same external
world. A missing reply cannot supply a negative answer. Every reached
job must match for the same request site and result arity. The continuation
uses the actual returned vector and final state. After a trap or divergence
it is unreachable. At runtime entry the remaining requirement is
`describes` for all accumulated effects. An unsupported plan has no match.

[Alignment](P3HostAlignment.lean) permits a finite sequence of silent
steps on either side before each pair of matching steps or stops. Each
machine advances its own clock. Matching transitions must advance both
machines. The proof preserves the ordered effects, return or trap,
final state and divergence. [Arbitrary initial delay](P3HostPauses.lean)
is an example. [Controls](P3HostBridgeTests.lean) distinguish changed
values, changed state, missing replies and replacing a return by divergence.

[The immutable write](P3SourceRouteTests.lean) obtains the same error from
the block grammar and the packet route on build, run and vet, independently
of the remaining source definition. [The two-file example](P3HostProject.lean)
requires both the request in `main.thor` and the failing operand in
`helper.thor`. Both plans now use [Host.jobCause](P3Host.lean).
A different operand contributes a related location. A repeated primary
location contributes none. The demand replay distinguishes a missing
location, an exhausted observation bound and a corrected helper.
These examples do not establish `Coverage` for arbitrary source.

The [reviewed assembly](worksheet.py) now derives its second interpretation
from [the same source rules](P3RealizePlan.lean). An independent choice
of classifier could make the operational interpretation disagree even
before lowering. The assembly still checks local writes and missing
imports. Its early failure route can report an available refusal after
queries, but cannot invent the result of an unevaluated job.

* [Scalar entry](P3RealizeScalar.lean) returns the reference values and
  caller state immediately. No extra event or divergence is possible.
* [Import discovery](P3PlanGraph.lean) reconstructs the graph from file
  replies. The volume bound counts the root and all import occurrences
  in the parsed pages. A successful walk matches unbounded discovery.
  The [counting proof](P3PlanVolume.lean) also gives the converse for
  a complete set of pages. Every queued occurrence, including a duplicate
  or a cycle, consumes exactly one request. A missing file reply can end
  discovery at the original request. An unanswered query cannot.
* [Host execution](P3ProcessJob.lean) restarts from a private source
  step index. Silent evaluator steps cannot change the clock read by a
  host operation. The proof covers termination and divergence.
* [Runtime evaluation](P3RuntimeCode.lean) reconstructs state from
  the selected entry and a private history of choices. A [choice
  encoding](P3ChoiceCode.lean) permits arbitrary observations after an
  undefined operation without changing the already observed prefix.
  The [finite forward proof](P3RuntimeSteps.lean) preserves finite
  observations, including the suffix after such a fault.

[Regression cases](P3RealizeCases.lean) include a clock-dependent result,
a failed demand with unrelated later code, an unavailable answer, three
imported files and a completed execution. The result for non-scalar plans
still requires `Covered`. This includes availability of reached replies,
sufficient pages for the import walk and the full runtime equivalence
`Exact`, including the reverse and infinite cases. General agreement with
earlier mandatory diagnostics and full source semantics is also open.

### Compile-time selection and ordinary commands

[Selection](P3Choice.lean) keeps arms as source syntax until it knows which
arm to bind. It distinguishes the default arm from a successful match.
An undecidable earlier test defers to the remaining source rules. An
unknown name in a later, unneeded label cannot change a match. Ordinary
constant labels and ranges have a separate duplicate check before
selection. Overlapping comparison predicates use the first match.
The constant interpreter works with integers before machine conversion
and with Boolean expressions. It checks both operands of an operator.
Only the selected body contributes bindings, writes and host requests.

[The proofs](P3ChoiceProofs.lean) characterize first-match selection,
unknown labels, range disjointness and elimination of file-level
conditionals. [The command derivation](P3CalibrationCases.lean) handles
the direct call and linked package routes. It checks the actual loader
and every earlier reader on the original text. Its finite witnesses
supply evidence of success or a particular rejection. Exhausting a
witness cannot justify either conclusion.

The [example](fixtures/choice/main.thor) selects a helper, a constant,
a compile-time evaluation and a runtime assignment. Its [derivation](P3ChoiceTests.lean)
gives two lines, `13` and `15`. Raising the threshold from 5 to 21
selects the other arm and requires rejection at the original `value`
operand, bytes 580–585, on build, run and vet. The [cases](P3ChoiceCases.lean)
also change a dependency without changing the caller. The result changes
from 21 to 9. Qualified and selectively imported constants agree.

The Mac compiler passed these observations. On the unchanged example,
`thor vet --unverified` also reported lifetime and possible leak
findings at 22:21 and 34:11. Those calls occur in inactive arms. The
verdict was undetermined. The current soundness statement permits
abstention. These are separate precision issues in the pinned compiler.
For a switch expression the model requires a default, including in
assignment. A selected `break` may leave the destination unchanged.
This follows the language specification and the observed compiler.

Still open are file selection depending on imports, a general constant
and host evaluator, types beyond these scalar selectors, full structural
diagnostics and general result patterns. Absence of a derivation in
this grammar does not mean a source error.

### Signed subscripts and checked bounds

The [index rule](P3Subscript.lean) uses mathematical integers for
normalization and comparisons. Under Thor bounds, for every header of length `n`, an
element index is in range exactly when `-n ≤ i < n`. For a slice,
normalize supplied endpoints independently, default omitted endpoints
to zero and length and check the half-open interval without clamping.
A projected window retains the original allocation, generation and
mutability. It cannot release the backing allocation. The [reader](P3CallExpr.lean)
evaluates the base before the lower and upper expressions and the
destination before its right-hand value. The [machine](P3CallSteps.lean)
uses that saved header for both bounds. This part covers local `[]int`
bindings, positive fixed construction sizes, `len`, signed integer operands
and checked indexing. Successive selections can use a computed slice.
General sequence types, mixed integer widths, dynamic allocation,
indirect mutation of the base and broader unchecked policies still
require additional rules.

In the [example](fixtures/subscripts/main.thor), the endpoint calls
print 1 and −1. The destination call prints −2 before the right side
prints 6. The remaining lines show the view length 3, the updated
element 6 and the total 23. The Mac returned those values in all three
profiles and when running the standalone Odin. Vet reported
`undetermined` for live backing and bounds, effectful endpoint
evaluation and pending standard package identity. The reference
execution is safe. This verdict is allowed by the soundness claim.

The [trap derivation](P3Stops.lean) separates a checked bounds stop
from an invalid memory operation. [Reversing the bounds](P3SignedTests.lean)
preserves both endpoint effects, stops at bytes 338–358 and leaves the
owner registered. Under the ordinary command theorem every execution of
the actual binary must map the trap back to that site. The shell must
observe a nonzero status after the successful handoff. Vet may abstain
but cannot call the bounds stop an invalid access. The [cases](P3SignedCases.lean)
also cover empty views, endpoints at the length, the most negative
signed word, out-of-range endpoints, a read at the length and writes
through protected aliases. The native tests compile the trapping
examples without launching them.

### Arithmetic, membership and constraints

The [shared fixture](fixtures/arithmetic/main.thor) combines two generic
specializations, an alias, a contextual record literal, arithmetic,
ordered calls and a demanded host calculation. Its [source proof](P3ArithmeticCases.lean)
checks the 18 output lines. The [command proof](P3ArithmeticDelivery.lean)
derives the required build, run and vet outcomes for that program and
a mistyped list under the overall correctness hypothesis.

* [Operator selection](P3Choice.lean) parses powers right to left above
  unary signs. Integer constants use exact arithmetic subject to the
  representability check. [Runtime integer powers](P3Arithmetic.lean)
  use squaring at the selected width. The [proof](P3ArithmeticProofs.lean)
  covers every bit width and representable exponent. The reader currently
  instantiates the signed 64-bit case. A negative dynamic exponent stops
  at the operation even without assertions.
* Membership evaluates the needle first, then every literal element in
  order, including those following a hit. A typed needle supplies the
  implicit element context. Without one, a nonempty bare list infers it
  from the first value. An explicit fixed array supplies its own type.
  The stack theorem checks consumption of the whole list and preservation
  of earlier operands. Fixed-array expansion in `min` and `max` has one
  result. A seed, when present, precedes the array elements.
* A [predicate](P3Predicates.lean) gets the defining file's names plus the
  actual type substitutions. A [successful specialization](P3PredicateProofs.lean)
  with no errors requires every clause to evaluate to true. Unknown
  predicates cannot count as either a successful check or a proven refusal.
* The [record rule](P3Arithmetic.lean) uses ordered field offsets through
  nested, named integer fields and skips padding. Both operands run once
  in written order, including when the right operand supplies the type.

The [limits](P3ArithmeticBoundary.lean) include fixed literals used as
containers or expansion arguments. General array expressions, dynamic
spreads, conversions, other numeric types, overload filtering and
arbitrary record operators still need independent source rules.

### Runtime selection and conditional writes

[Decisions](P3Decisions.lean) reads integer intervals, conditional
expressions, statement switches and switches that produce plain values.
A missing selector means `true`. A selector runs once. Labels run in
source order up to the first match, including within comma lists. The
default runs only after all misses, even if written first. The signed
upper bound is compared directly, so a closed interval can include the
largest signed integer. A ternary arm can itself be a ternary. The
reader matches colons at the current delimiter depth.

A switch on the whole right side of `=` can return multiple expressions
or skip all writes. The [assignment rule](P3CallBody.lean) captures
destinations before the selector. A selected `break` consumes the
selector and captured addresses without leaving a surrounding loop.
It preserves earlier effects. The [control proofs](P3DecisionProofs.lean)
cover arbitrary destination counts, suspended frames, saved operands
and pending cleanup. The [trace proofs](P3DecisionTrace.lean) carry
these silent steps into runtime and vet on the same heap. First-match
priority for a list of already decided tests holds at arbitrary depth.
The effectful tests below exercise concrete paths.

The [fixture](fixtures/decisions/main.thor) prints 0, 3, 2 before either
result runs. The first two stores swap 7 and 22. The next assignment
skips its first iteration, then stores 23 and 22. Only one of the final
two classify calls contributes a host value. [Lean checks](P3DecisionTests.lean)
derive the full output and a safe execution under the ordinary command
statement. The Mac ran the original and 14 variations with the expected
output in all three profiles. The unchanged example also ran from the
standalone files. Plain vet abstained with four unresolved checks.

[Branch cases](P3DecisionCases.lean) and [interactions](P3DecisionInteractions.lean)
cover ordering, parenthesized skips, nonfinal defaults, predicates,
multiline expressions and nested choices. The [boundary cases](P3DecisionBoundary.lean)
change a dormant access to a selected bounds stop. They distinguish
runtime suppression from the host schedule of an explicit `#run`.
Wrong result counts, missing defaults, breaks in result position and
type mismatches currently leave this reader. They have no source
rejection proof here. Remaining cases include general result packs,
contextual conversions, enum exhaustiveness, nonplain results and
statement fallthrough.

**Open diagnostic discrepancy.** Change `x := 7` to `x :> 7` in the
fixture. The model requires the two original destinations at byte
ranges [312,313) and [549,550), both referring to [287,288).
On the Mac, build, run and vet each rejected the program and pointed
back to the binder. They also reported the entire first assignment
[298,470) in addition to its destination, and reported only the entire
second assignment [549,648). The native test distinguishes this exact
observation from the desired result. The formal requirement remains
the two precise source locations.

### Field promotion

In [the record example](fixtures/promotion/main.thor), `using p` exposes
`x` and `y`. The [binding](P3Promotion.lean) stores the original cell and
a projection. Assigning a new record to that cell changes both reads.
Declaring a different `p` in an inner scope leaves the outer projection
alone. The name `x` can itself be shadowed in a nested scope. Names
introduced into the same block still collide.

[Promoted paths](P3PromotionProofs.lean) retain the base cell, mutability
and sum of offsets through arbitrarily many fields. Reading a field
observes the current cell. Assignment uses the same patch operation as
a direct field write. Given `p := Pair{3,4}` and `using p`,
`p,x = Pair{1,2},y` leaves `{4,2}`. Reversing the destinations and their
corresponding values leaves `{1,2}`. Both RHS reads precede both writes.
A value parameter exposes read-only fields. An attempt to modify a
field of an immutable local must name the original binding as well.
The [cases](P3PromotionCases.lean) cover a specialized generic parameter,
a pure helper in `#run`, nested receivers, duplicate names, and the first
use of a declaration tagged `@(unused)`. The [command results](P3PromotionDelivery.lean)
require the same outcome after the observed edit and the primary and
related locations for rejected examples, conditional on ordinary command
correctness and setup.

The scope here is plain record locals and value parameters. It excludes
embedded fields, pointer promotion, import promotion, grouped parameters,
the policy disabling `using` statements, and the full ambiguity rules.
An unresolved schema gets no result from this fragment.

**Open compiler warning.** On the pinned Mac revision, vet reports
`'arg' declared but not used` at line 6 of the fixture. That parameter
supplies both reads in `return y*10+x`. Two applications of `vet --apply`
retain the parameter and preserve the output. The warning persists.
This concerns use accounting for the generic receiver. It does not
establish a memory fault or a successful safety verdict.

### Typed iteration

[Iteration.parse](P3Iteration.lean) resolves a range or slice in the
enclosing scope. The iteration name is visible only in the body. A
declaration inside it may shadow that name. The reader accepts braced
bodies and a single `do` row. Keep three kinds of work distinct.

* **Entry** evaluates the lower expression once, or takes a single
  view of the iterable. Capturing the header preserves subsequent
  writes through its aliases.
* **Test** evaluates a range's upper expression on each comparison.
  A half-open loop can evaluate it once more than the body runs. For
  an inclusive range, reaching equality commits to a final visit.
  The next test bypasses the expression even if the body changed a
  variable it reads. The older endpoint-saving model is useful for
  stable endpoints. It cannot justify this effectful case.
* **Visit** checks a narrow index before binding it, reads the
  current element for a by-value binder and records the successor
  privately. The body sees the current value. No successor is
  computed at an inclusive maximum. The index check is independent
  of assertions and bounds-check options.

[Control transfer](P3CallSteps.lean) distinguishes the nearest
breakable statement from the nearest loop. A switch nested in a loop
intercepts an unlabeled `break`. A `continue` crosses that switch.
Abandoned scopes retain every pending cleanup. Normal execution of
those cleanups can still fail. A return uses the original frame unwind.

[General proofs](P3IterationProofs.lean) cover signed successor
representability, the conversion boundary for every width, the shared
machine steps at a reached check, the inclusive stopping test and
preservation of cleanup order across arbitrary jump depths.
[Iteration.observations](P3IterationTrace.lean) follows the same
conversion through the runtime and vet projections without an
intervening element read or heap change.
[Raw programs](P3IterationCases.lean) exercise changed bounds, effects,
shadowing, nested jumps, a host evaluation and exact rejection sites.
The [129-element example](P3IterationBoundary.lean) has three paths.
A `break` or `return` after index 127 drains the owner. A `continue`
reaches 128, which traps before binding an `i8`. The normal cleanup
has not run at this trap. The pinned Mac compiler prints the declared
type position in the default profile. With assertions disabled it
can emit the same panic without a position.
[Command consequences](P3IterationDelivery.lean) apply the ordinary
build, run and vet statements to these source judgments.

This definition covers `int` ranges and by-value iteration over
`[]int` with a typed integer index. Narrower index uses are restricted
to explicit conversion to `int` or discard. The reader leaves an
implicit mixed-type addition unresolved. It does not silently give it
machine-integer semantics. Reference and fixed-array iteration, general
index expressions, other range types, labels, arbitrary deferred work
and other iterator protocols remain open.

### Multiple results and optional control flow

[Signature construction](P3Types.lean) keeps the written result order
and the site of each named result through specialization. The
[result reader](P3Results.lean) currently covers calls to named procedures
and functions with plain values and a trailing Boolean status. This includes
generic calls, grouped result names and qualified imports. Named slots
start at their type's zero value. A bare return reads the original slots,
even if a nested declaration uses the same spelling.

The [stack proofs](P3ResultProofs.lean) apply to arbitrary arities,
suspended callers and pending operands. The [trace proof](P3ResultTrace.lean)
starts with a completed producer in its own frame. It follows the actual
return, unpacking, status decision and payload selection up to the next
user expression. These steps preserve the heap and pending destinations
for both runtime execution and vet reachability.

* On success, skip the entire failure branch. On a miss, `or_else`
  drops the old payload, then evaluates each kept expression once in
  order. A blank matches a discarded position. The positional placeholder
  never evaluates user code.
* On `or_return`, abandon pending arguments, assignment addresses and
  expression operands in this activation. Return the earlier named values
  and a false status. Unwind registered cleanups from the innermost scope.
* On `or_panic`, stop at the original expression with its spelling, procedure
  name and status. A trap reached in a required computation gives a
  [rejection witness](P3StageProofs.lean) at the request with a second
  location in the helper. Neither a partial evaluation nor a step limit
  proves such a rejection.

The [Mac fixture](fixtures/optional/main.thor) combines an early exit,
a scoped allocation, a pending indexed write, a generic call and observable
defaults. [Source cases](P3ResultCases.lean) check the exact output, final
ownership, discard errors and both locations on a failed host evaluation.
[Interaction tests](P3ResultInteractions.lean) include shadowing, forwarding,
an interrupted argument list and operators on either side of an optional.
The [command consequences](P3ResultDelivery.lean) require the same source
outcome for ordinary build, run and vet under the production laws. Vet can
abstain on the memory verdict. It did so on this fixture. The [runtime
trap proof](P3Stops.lean) now preserves an arbitrary exact message. The
panic case requires the program launched by run to report failure. It
also requires that vet avoid an unsafe verdict for this checked trap.

Open work includes nilable errors, other optional producers such as map
access, indirect calls, lifetime-bearing payloads, arbitrary cleanup
statements and general expression and conversion rules. A binary expression
to the left of `or_else` that cannot be typed is left for the remaining
reader. It cannot acquire an implicit group around only its last term.

### Parallel assignment

For the covered grammar, `i, row[i] = 1, 32` writes the element selected
by the **old** value of `i`. Rebinding a slice header in the first position
likewise leaves the second position pointing into the original allocation.
Where destinations overlap, later stores win. A record field write changes
only its byte range in the value current at commit. Restoring a copy of the
record taken before the first store would incorrectly erase earlier writes.

* [Place selection](P3Places.lean) resolves lexical slots, inline record
  offsets, signed integer slice elements and discarded positions. The
  [reader proof](P3PlacePlan.lean) preserves bindings and earlier code,
  checks arity, and connects every successful reading to the plan.
* Evaluate the destination expressions left to right, then the right sides
  left to right. Discarding a result still evaluates its expression.
  [Operand pairing](P3Arrangement.lean) works for arbitrary arity and
  mixtures of static and computed addresses. [Runtime proofs](P3PlaceProofs.lean)
  retain the surrounding stack, the original allocation generation and
  the other bytes of an updated field. The permission, ownership, contract
  and staging judgments use the same operand order.
* The [source example](fixtures/places/main.thor) prints the destination
  effects `-2, 0, 2` and value effects `6, 7, 5`. Two aliases select the
  same element. The first two observed elements are therefore `7, 5`.
  [Command proofs](P3PlaceTests.lean) cover the ordinary build, run and
  vet outcomes, a checked stop before the last address and every value,
  and three original immutable destinations with the same binder. The
  [variant tests](P3PlaceCases.lean) include a subrecord overriding its
  field, the opposite order, and a change of slice header. All eight
  successful examples agreed with the Mac output in three profiles.
* [Interaction cases](P3PlaceInteractions.lean) distinguish a scoped
  owner from an ordinary binding with explicit deferred release. Swapping
  the contents of scoped allocations is permitted. Rebinding a scoped slot
  to a borrowed scoped view is rejected. The error spans the assignment
  and cites the originating binder, including through a direct local alias.
  The two-call staging example forces one `#run` and one `#runtime` and
  checks the host result separately from the two printed results.

The general rules for pointer and reference fields, escaped or
conditionally rebound aliases, mutating the header by reference during
capture, compound operations and multi-result expansion are still open.
A mixed group of direct and propagated permission errors is outside this
reader. It cannot be shortened to the most convenient single error.

**Contract boundary.** In [the contract example](fixtures/contracts/main.thor)
replace `xs[2] = 42` by `xs[0], xs[2] = 7, 42`. The independent judgment
permits both writes with `.write(xs)`, computes 42 and rejects
`.read(xs)` at the clause with the first write as evidence. The pinned
compiler declines both versions at the statement during build, run and
vet. Writing `xs[0] = 7` and then `xs[2] = 42` separately works under
`.write(xs)`. Preserve this limitation when comparing the two readers.
The [joint command result](P3PlaceDelivery.lean) connects each successful
calibration to a shared source meaning across build, run and vet.
The [Mac tests](test_pilot.py) exercise the difference. Native code for
an invalid ownership case is never required to run.

### Native Odin companions

The [file reader](P3PackageSyntax.lean) checks native declarations
against a [shared grammar](P3Companion.lean) before it applies Thor
elaboration. It accepts scalar and slice parameters, explicit returns,
integer arithmetic and comparisons on two parameters, length,
indexing, subviews in length queries and writes through a slice.
A source suffix determines the indexing policy at the body, independently
of the caller. [Selection](P3CompanionProofs.lean) carries this property
into the recipe. Unsupported native files still require the remaining
reference rules. This does not assign Thor interpretation to arbitrary
Odin, including the names reserved only by Thor.

[Project replay](P3ProjectReplay.lean) constructs a finite directory
from a list of names and texts. It checks that each command really
selects that ordered file list and that earlier readers do not take
the request. The import walk, host replay and ordinary execution each
have a separate witness bound. An incomplete search gives no evidence.
A nonempty error list must match in full, in order.

[Examples](P3CompanionCases.lean) include a negative runtime index
in the caller, a slice shared with the helper, a host call into the
second file, and the same bytes interpreted with different suffixes.
[Command results](P3CompanionDelivery.lean) require output 42, a clean
vet exit and, after changing the helper, a rejection at the two bytes
of `-1` in the original Odin file. The live tests also rename the file
back and forth without clearing the cache. They run out-of-bounds
accesses only in checked profiles.

### Migrated files and checked bounds

The [package reader](P3PackageSyntax.lean) inspects the bytes after the
package name before dropping comments. The exact `/*odin-bounds*/` marker
may follow zero or more spaces or tabs. An intervening newline or comment
leaves ordinary Thor bounds in effect. The [proof](P3Migration.lean)
connects this decision to the independent grammar and carries it through
signature construction and type binding. The file containing the access
chooses the rule, even when another file calls a generic helper.

For an [integer slice](P3Subscript.lean), both rules agree for nonnegative
operands. Under Odin bounds, the [typed reader](P3CallExpr.lean) reports
a negative constant at the operand. A negative runtime value stops the
checked execution at the access. A reversed nonnegative constant interval
is a source error at the closing bracket. The [tests](P3MigrationCases.lean)
exercise writes, both slice endpoints, markers with similar spelling,
diagnostics and the ordinary build, run and vet consequences. Moving the
marker in the [two-file example](fixtures/migrated/main.thor) changes a
successful read of 42 into a checked stop without changing the call.

This covers the supported constant evaluator and checked integer slice
fragment. General names after migration, reflection, explicit command
overrides and additional sequence types remain open.

### Slice access through calls

[Parameter parsing](P3Types.lean) associates each `#ro` or `#mut`
with one name before expanding a grouped type. [The access pass](P3Access.lean)
reads the linked instructions before host evaluation. It distinguishes
bindings by instance and declaration site. A requirement is either a
direct demand, such as making a writable alias or declaring a parameter
`#mut`, or an argument passed to another parameter with a requirement.
Reads of scalar elements and independent factory results do not carry a
slice requirement. Both runtime arms count. Only active compile-time arms
reach this analysis.

[The graph proof](P3AccessProofs.lean) shows termination and exact
agreement with finite paths for arbitrary finite graphs. Each productive
round removes at least one pending edge. A cycle alone cannot create a
demand. [The diagnostic proof](P3AccessSound.lean) shows that a requirement
on a locked slot cannot silently succeed when the reader returns a
package, and that the pass preserves all runtime instructions. The
[command proofs](P3PermissionTests.lean) connect the example and its
swapped arguments to build, run and vet under the overall claim.
[The cases](P3PermissionCases.lean) include mutually recursive procedures,
writable aliases, views, stage barriers, grouped names and specialization.

This proves closure for the **extracted graph**. It does not establish
complete extraction for all syntax. The reader covers integer slices in
its typed fragment, including concrete slice parameters alongside plain
type variables. Arbitrary reference fields, variadics, slice-valued
type variables, indirect calls with custom contracts, returned borrowed views and multiple
simultaneous access errors still require general source rules.

### Returning an owned slice

The source [ownership judgment](P3Owners.lean) checks a restricted
fragment of pure functions before scheduling host work. It assigns
an identity to each allocation or owned result. A local that aliases an
owner carries the same identity. A full slice expression still yields a
borrow. A parameter starts as a loan. Calling another checked function
does not let the callee give away the caller's owner.

On a return the model evaluates the result before unwinding. It checks
that the owner will still be live after pending cleanup. Every other
named allocation on that path must have cleanup. A scoped declaration
registers cleanup alongside ordinary defers. The registration records
the lexical slot. Each release reads the slot when its scope unwinds.
Replacing a slice with a fresh constructor or checked factory leaves
any debt on the old allocation intact. Heap generations distinguish
calls to the same allocation site. Scoped cleanup is shallow.

[Theorems](P3OwnerProofs.lean) cover the following claims.

* For a pure body that requires this check, acceptance means the
  judgment found a nonempty set of paths and closed every one without
  an outstanding issue. The judgment delegates loops that would require
  allocation identities spanning back edges.
* A successful whole-owner exit in the ledger has a live result and
  accounts for each other named allocation. Releasing through an alias
  invalidates whole and partial views of the same identity.
* The return transition passes the exact window to its caller with the
  shared heap unchanged. This describes the reference execution. Native
  scratch storage and materialization still need correspondence proofs.

The [fixture](fixtures/owners/main.thor) returns a slice through a
helper twice. Its two live results produce 4 and 8. The
[command derivation](P3OwnerTests.lean) covers normal build, run and vet
and a second program returning an alias of an input. The latter requires
a primary span on the result type and a related span on the parameter.
The [mutation checks](P3OwnerCases.lean) include eager and deferred
deletion, a replacement allocation after release, branch-local returns,
read-only access and outstanding names.

The [reassignment example](fixtures/renew/main.thor) saves an alias,
replaces the slice, deletes the old allocation and enters a loop.
Its three calls cover zero iterations, ordinary fallthrough and early
return, producing 0, 3 and 6. [Scope proofs](P3ScopeProofs.lean) show
that unwinding preserves the saved result and selects the last binding.
The abstract loop rule compares each outgoing edge with the head.
Any number of accepted back edges preserve existing slot identities,
claims and pending defers. Local scalar values may change. The rule
does not establish that a general loop has this invariant.
[Command proofs](P3RenewTests.lean) connect those bytes to build, run
and vet. [Variants](P3RenewCases.lean) cover explicit and scoped
cleanup, a checked factory, nested scopes and short circuiting.
The model delegates the three edits that omit a release, use the old
alias or release it twice. The Mac tests require the compiler to
reject each edit with the corresponding primary and related spans.

The [read-only tests](P3ReadOnlyCases.lean) check that any number of
`#runtime` barriers preserves the source of a protected read. With
read-only `b`, the declaration `alias := #runtime(b)` requests writable
access and is rejected at the name, even if the only later use is a read.
Use `alias :> #runtime(b)` for a read-only alias. A write through two
such aliases is rejected at bytes 316–325 with notes on `b` and both
aliases. A mutable buffer may still provide a writable alias. A function
that constructs a fresh result gets independent storage.

The early-release variant is only passed to vet in native tests. In
the model the second invocation succeeds, then the read through the
first result fails. The proof reconstructs the failing prefix from the
source and excludes a safe verdict under the command theorem. The Mac
compiler reported undetermined on the direct edit. Greater precision
is a separate goal. Limits on this derivation include nested owners,
anonymous argument lifetimes, assigning a borrowed view, indirect calls, general loop
invariants, host storage and full diagnostic sequencing. Tests that
check the first diagnostic allow the compiler to report additional
caller errors. These tests do not establish the exact error list.

### Ownership contracts on direct calls

The [clause reader](P3Clauses.lean) keeps the attribute on the
declaration, binds each path in the selected signature and requires a
matching guard on both halves of a destination move. Explicitly writing
`.write(dst)` once has the same meaning as omitting it when
`.owns(dst, data)` supplies the write. A duplicate permission, unknown
name or mismatched guard cannot provide a summary. Failure to understand
a declaration goes to the remaining source judgment. It cannot serve
as a proof that the compiler must reject the program.

For direct calls in the supported flat integer slice fragment the
[linked reader](P3PackageLink.lean) runs [contract checking](P3ContractCheck.lean)
after inferring slice permissions and before host work. It checks the
annotated definitions, including uncalled bodies, and checks callers
using those promises. Recursion reuses the same contract. A checked
`fn` has separate owner rules. The caller receives a new owner from an
owned result and must discharge it, including when it forwards that
result. Returning a view gives no right to free its backing store.

[Call effects](P3ContractCall.lean) check the earlier arguments again
after the last argument is evaluated. Two ordinary borrows may overlap.
An exclusive borrow or transfer needs a different allocation from the
other arguments. The [frame](P3ContractFrame.lean) marks a prior loan
as expired on conflicting access and reports a conflict on a subsequent
use. This permits a completed borrow to stay in scope. A direct Boolean
selector with known value and resolved parameter identities can select
one alternative from a multiple-source return. Otherwise all listed
sources remain possible. For a guarded move, both outcomes enter the
caller independently. Overwriting the Boolean cannot retroactively
change which path gave up the owner.

The [general proofs](P3ContractProofs.lean) establish disjointness
checks, absence of retired inputs on a successful use, preservation
of retired aliases when ownership returns and agreement of every
guarded demand with every represented path and possible result.
[The command example](P3ContractTests.lean) carries the output `42` to
ordinary build and run under the command theorem, and rules out an
unsafe verdict. Changing a writer's promise to read-only must blame
the clause and the write. Using the recursive view after transferring
its owner must blame the use and preceding move. [Exit cases](P3ContractCases.lean)
and [path cases](P3ContractPaths.lean) use the same bytes as the
[compiler tests](test_pilot.py). Those tests also check results for
the built executable, run, vet and standalone generated Odin.

[Wrapper inference](P3ContractFrame.lean) can follow an unannotated
procedure whose whole body passes its parameters once each to one
known target. It uses the resolved input positions, so changing the
order or names preserves the relation to each caller argument. The
[derivation proof](P3RelayProofs.lean) covers any successful number of
inference rounds. Each new summary leaves the function intact and
requires a previously available summary. Without an initial contract,
a cycle cannot supply one. A computed input or a repeated parameter
needs a different derivation.

[The wrapper tests](P3RelayTests.lean) check two nested wrappers, a
Boolean guard passed in a different position and two possible view
origins. A precision limit is visible in the last case. Calling
`choose(a, b, true)` directly can narrow the source to `a`. Calling
`relay(b, a, true)` when `relay(x, y, flag)` returns
`choose(y, x, flag)` keeps both inputs in the inferred summary. The
current compiler may reject an intervening exclusive access to `b`
even though this result refers only to `a`. This is a limit of the current
analysis. Revise the summary and the paired regression if more precise
inference becomes part of the contract rules.

[Container signatures and effects](P3Containers.lean) cover the
distinction between transfer, drain and consumption. An in-place
transfer leaves the physical allocation unchanged and advances the
ownership ticket. A failed insertion changes neither owner nor
destination. Draining releases all independently owned rows once,
in any permutation, and preserves the authority needed to release
the table. Consumption additionally releases the table. [The tests](P3ContainerTests.lean)
bind the polarity to the attribute on the actual source declaration.
The [body reader](P3RowSyntax.lean) now selects actual parameters by
declaration site and reads slot assignment, tests of the count returned
by a one-element append, Boolean locals, early returns, and complete row
deletion loops. The [path rules](P3RowPaths.lean) keep repeated reads of
the same flag consistent. They record each attempt, including failure.
Each block performs its pending releases after computing the return
value. A partial traversal cannot stand for the complete loop.

[Replay](P3RowEffects.lean) takes the recorded actions for one formal.
It derives the resulting owners or releases independently of the
annotation. Given the caller's whole owner, sufficient space for a
successful store and separate live storage, a clean exit realizes the
declared transfer. For a table of arbitrary length, the release proof
uses each intermediate heap. It distinguishes retaining the outer
owner from giving it up. [Cases](P3RowCases.lean) test the real helper
bodies, retry, Boolean correlation, partial traversals and cleanup order.

[Individual releases](P3RowTrace.lean) retain the deletion site for
each row. A [typed caller example](P3RowTraceTests.lean) uses the body
reader's cleanup sequence. Releasing the outer table leaves no owners.
Reading a retained alias after draining the table instead yields a
four-site failure trace. This proves both outcomes for that caller
model. General source translation of the caller still needs work.

[Mandatory errors](P3RowTests.lean) reach build, run and vet even for
uncalled helpers. The [dispatcher](P3RowRoute.lean) requires complete
discovery and checks every helper, then interprets a closed caller.
The regular linker has priority. Unrecognized syntax, incomplete
ownership histories and multiple independent errors still delegate
to the rest of the source rules.

#### Closed row callers

The [caller](P3RowMain.lean) resolves actuals and local names by
declaration site. [Path construction](P3RowPlan.lean) checks all actuals
at entry, replays the helper's chronological actions across formals,
and handles saved flags, negation, branch scopes and deferred releases.
A single-element append to a growing list can fail. An append with
room cannot choose failure. The [two-append example](fixtures/row_results/main.thor)
has three possible histories. Success followed by failure would require
a growth attempt that never occurs.

The [machine](P3RowMachine.lean) chooses one feasible history at startup.
It keeps the ownership ticket separate from the value of each row
header. A move invalidates the old ticket. Loading a header copies
the view without creating another owner. A drain reads and releases
each row in turn, leaving the enclosing table for the caller. List
growth copies the pointer metadata, retires the old block and preserves
the live row objects. [Public calls](P3RowInterface.lean) require
separate, live, whole owners and a writable destination. The model
reads and writes only the 24-byte data, length and capacity prefix of
a dynamic list on this target. The allocator state beyond it survives.

[Safety](P3RowSound.lean) uses all possible histories. The
[observation proof](P3AllResults.lean) shows that a uniform finite
answer on all of them excludes any different output, silent divergence
or infinite trace. This extra universal premise matters for a
nondeterministic source. The finite bound belongs to the test witness.
The [ordinary command proofs](P3RowApplications.lean) derive exact
execution of the published and launched images, and exclude an unsafe
vet report, conditional on compiler correctness. The [cases](P3RowExecutionTests.lean)
also check slot writeback, failure without transfer, growing a full list,
overlapping arguments and release during branch cleanup.

The pinned compiler reports an unsupported caller at the first
`rows` in `alias := rows[1]` in the paired tests. The reference
derives a clean return when the alias is used only before the drain.
It declines the variant with a later read. That refusal to classify
does not establish a mandatory error. The separate trace model above
demonstrates the bad access. The native comparison checks the diagnostic
in both cases without running the stale read. General alias inference,
nested fields, custom allocators, partial initialization, indirect calls
and arbitrary iteration remain open.

### Declaration attributes and ordinary calls

[The declaration reader](P3Attributes.lean) and [the edit reader](P3EditRules.lean)
use the same [grouping and original byte ranges](P3Nodes.lean). An
attribute on a declaration sets policy for that binder. The rule names
inside an ignore set never resolve as values. An ownership contract in
the same group still goes to its own checker.

* [Unused declarations](P3AttrUses.lean) retain the initializer's
  effects. An explicit reference through an alias, assignment, discard
  or delete is a use. A generated cleanup is not. A reference inside
  `if false` counts, while the inactive arm of `when false` has no
  binding judgment. An inner declaration may reuse the same spelling.
* [Allocation checking](P3Allocation.lean) begins at every annotated
  body in the linked fragment. The graph keys contain both the
  specialization and argument facts. An indirect call reads the
  previously evaluated target below the arguments. Branches keep only
  common facts and a loop cannot rely on the first iteration. A
  required host job producing a scalar is separate from optional
  folding. The latter cannot excuse a runtime effect.
* [The path proof](P3AttrProofs.lean) checks the graph against the
  typed bodies. Given a successful inspection, every procedure reached
  by any finite path through those summaries, including a path around
  a cycle, has a summary with no forbidden operation. Graph construction
  can decline a program. An incomplete graph never proves success.
  [Direct allocation and cleanup](P3AttrIntegrity.lean) derive a
  stronger result from the policy check itself. No selected procedure
  on such a path has a top-level creation or release step. This still
  needs a general proof that the summaries include every relevant
  nested, source and generated operation.
* [The edit proof](P3AttrEdits.lean) applies the original declaration
  policy to the same changes that explain actual source writes in the
  command theorem. Removing an ignored import, inserting an unwanted
  `@(unused)`, promoting an ignored procedure, changing a protected
  binding or deleting a protected semicolon fails the replay test.
  A procedure's attributes do not silently cover the locals in its body.
  The separate finding classifier keeps definite issues and mandatory
  errors visible. It does not supply a memory safety verdict.

[The source cases](P3AttrCases.lean) check the original declaration,
first use, call chain, diagnostics and ordered output. The [ordinary
command consequences](P3AttrDelivery.lean) require the still-open
correspondence laws. The [shared program](fixtures/attributes/main.thor)
prints `41` and `7`. Replacing `when false` with `if false` requires an
unused-reference error. Changing the guard on `relay()` to true
requires a diagnostic on the scoped allocation with both call sites.

This is a restricted model. Outstanding cases include file-wide policies,
mixed native annotations, additional local and multi-name declarations,
complex selectors and captures, general path conditions, allocation
effects in the SDK and generated helpers, host jobs using storage,
competing diagnostics and observation of advisory messages. The legacy
string-list edit case is an executable check. The set forms and the
path and replay theorems are kernel checked. A declined fragment is
still owed a source meaning.

## Ordinary commands

[The command boundary](P3Client.lean) and [the public theorem](P3Standard.lean)
refer to a single terminal record reconstructed from the original invocation.
The command claims cover ordinary native executables, analysis and
source writes. Cross targets, non-executable output modes and alternate
lint policies retain separate translation obligations.

| Field | Required observation |
| --- | --- |
| `command_build` | Publish the final link output at the default or specified destination. The bytes must implement the source behavior for each admitted startup, including mandatory choices. The generated Odin still has to support all permitted package calls. |
| `command_run` | Spawn that image once with the requested arguments, input, output streams and working directory. Resume from the same handoff. Returning from main succeeds, an explicit child exit passes through its observed status, a trap fails and a divergent child never yields a shell status. |
| `command_vet` | Emit one [sound memory verdict](P3Verdicts.lean). Safe requires startup and legality of every reachable attempted access. Unsafe needs a reachable witness with the reported sites in order and the failure last. Undetermined reports an outstanding obligation. Safe and undetermined exit 0. Unsafe exits 3. Leak counts have no effect on this judgment. |
| `command_reject` | On mandatory errors reject at original sites, without publishing, starting a child or reporting a project verdict. |
| `command_rewrites` | Observe exact source changes. Require permission and preservation across configurations. Ordinary apply must finish with no verdict and leave no further changes for a second invocation. |

The actual observations of emitted binaries and the continuation after
launch are external machine semantics. The source reference must supply
the reachable operations, including those inside helpers, independently
of the searches in vet. A checked bounds trap occurs before an attempted
read. An unsupported operation cannot prove an actual violation or
justify a safe verdict. These statements do not establish completeness
of the analysis or correctness of the separate leak counts. The
[regressions](P3ClientTests.lean) exercise stale storage, source traces,
replacement binaries, duplicate launches, exit status and command parsing.

`invariantIff` proves that covering every reachable prefix is equivalent to
having an invariant that includes every startup and is preserved by every
possible step while proving each access legal. The loop regression contains
infinitely many reachable even states and a bad operation at an unreachable
odd state. `shownFailure` turns an ordered explanation into a witness with
the same failing site, even if internal call frames are omitted.
`justified` combines the existing search decision with independently
checked evidence and the process status. Neither an unexplored suffix nor
a successful run for a single input suffices to establish safety.

### Evidence behind a vet verdict

[The report projection](P3Native.lean) includes the analysis facts from
the same execution as the report. These are observations for the proof.
Users do not need a new flag. The operational correspondence must justify
the observation of each attempted path, the final runtime startup result,
the ordered causes before filtering and the final cleanup findings.
The public JSON alone cannot reconstruct these internal facts.

[Replay](P3VetReplay.lean) starts with a single open path for a unique
entry. A split replaces the current path with two. An ordinary exit or
a checked trap closes one path. A blocked path leaves an outstanding
obligation even when the queue is empty. The 32-path cap can stop a
nonempty queue, or a complete invariant from the entry can replace the
search. An attempt replaced by that proof is recorded as `invariant`.
A possible violation requires a nonempty trace and an eligible entry.
A failed final startup check retracts that trace.

[The queue proof](P3VetQueue.lean) characterizes exhaustion by an
independent inductive relation. A complete tree has one more leaf than
split and at most 32 visits. The ordinary command now requires both
[the selected verdict](P3VetDelivery.lean) and the independent access
judgment. Reporting a gap for every successful analysis no longer
satisfies this statement. Leak counts and cleanup stops come from
separate categories in the final findings. Summary and detail modes
select the same reason count. The last reporting option controls which
reasons go to the renderer. The proof concerns that projection, before
text layout and suppression of duplicate lines.

[Configuration](P3VetConfiguration.lean) derives the first reasons
from the test mode and the ordered flags. Ordinary user defines are
covered, while reserved `-define:ODIN_…` settings are outside the
analysis. The [source comparison](P3VetConfigSource.lean) checks
the literal flag table and both insertion sites in the reviewed
Rust source. It does not establish their execution.

For a valid ordinary vet request, the [delivery theorem](P3VetConfigDelivery.lean)
requires status 0, an undetermined verdict, an empty verdict trace and
a positive gap count if the configuration is outside the analyzer's
scope. Detailed output must preserve the ordered configuration reasons
ahead of later gaps. The command tests also check that a separate
lifetime warning stays at the bad read. Passing a collection directory
directly to `thor vet` can trigger this rule. The permission to supply
required collection paths to standalone Odin serves a different purpose.

[Source path replay](P3VetPath.lean) consumes startup arguments, stdin
and a list of alternative numbers. Each number selects a transition of
the source machine. The machine supplies the actual operation, site,
control and heap. Every legal finite prefix has such a representation,
including prefixes of nonterminating runs. A prefix that stops or has an
unresolved operation cannot justify a later violation.

The [equivalence proof](P3VetEvidence.lean) characterizes source safety
by a nonempty startup domain and the absence of disallowed operations
over **all** these prefixes. One unsafe report needs a single replayable
execution. Its last printed site must be the illegal operation. Prior
sites may be omitted, but each printed site needs its own occurrence in
the right order. These conditions are equivalent to the existing source
judgments. The [delivery proof](P3PathDelivery.lean) applies them to the
ordinary report and retains the separate empty-main case. It does not
infer safety from the compiler's bounded path search.

[Path cases](P3PathCases.lean) cover repeated sites, silent steps, an
opaque edge and a stop. They replay the exact set-alias trace as well
as a shorter trace, and reject a reordered trace, a duplicated event,
another filename, a shifted endpoint and a missing fault. The Mac
comparison checks every byte interval in the printed trace with default,
uncached and repeated cache settings.

Both [entry](P3Flow.lean) and replay require physical stdin bytes.
The boundary case uses a machine that fails only on one particular
input. An input byte of 255 can witness failure. Lean proves that a
putative byte of 256 or more cannot. Empty input remains admissible.
The [deterministic execution proof](P3FlowChecks.lean) constructs a
local invariant from a completed run without assuming a global verdict.

[Controls](P3VetReplayTests.lean) include dropped paths, wrong trace
order, startup failure, a late violation, proof replacement, hidden
reasons and recounting cleanup stops as possible leaks. The Mac
[comparison](test_pilot.py) exercises the four decision bits where
available. They are test observations only. The individual visit
sequence, diagnostic content and proof of the underlying findings still
need their compiler and source connections.

## Driver selection and failed imports

The worksheet binds [the driver](P3Driver.lean) to the original grouped
command and to the prepared project. Its policy table is derived from
active files, including overlays, native files and the marker following
the package name. The raw command matters because the native flags no
longer contain `--odin-compatible`. An identical spelling in a flag
operand or the program arguments cannot change a file's policy.

[The table proof](P3DriverProofs.lean) covers every successful walk.
[Availability](P3DriverRoute.lean) starts with the independently read
project and a translation request. It constructs a successful load with
the same ordered trees, effective settings, SDK and valid read journal.
It assumes entry preparation and the project derivation. It does not
assume that the loader or the compiler already succeeded.

A package can import a child and then a missing sibling. The child can
itself import a missing grandchild. Thor checks all paths in the
parent before descending. The first failure is therefore the sibling.
The [source rule](P3Missing.lean) reads original token groups. The
[operational reader](P3DriverImports.lean) extracts origins independently
from import rows in the selected packets. Both preserve file order and
import order within each file. A site begins at `import` and ends after
the path literal, before a selector list. A successful negative binding
is required. An unanswered query supplies no evidence of absence.

[The command rule](P3MissingProofs.lean) requires the original diagnostic
on ordinary build, run and vet under the public correctness hypothesis.
[The loader result](P3DriverFailure.lean) connects interrupted physical
walks to the operational reader and refused execution. The two derivations
still need a general agreement proof. The tests cover [mixed files and
option grouping](P3DriverCases.lean) and [competing failures](P3MissingCases.lean).
[The concrete source theorem](P3MissingApplication.lean) checks entry,
finite storage, rejection priority and the same cause for all three commands
regardless of the supplied continuation.
These rules apply to previously decoded imports. Failures inside the batch
being parsed, missing entry roots and other early errors still need rules.
The model orders the diagnostic over the observed prefix. It does not
establish identity of the speculative read schedule in Rust.

## SDK files and resource delivery

The reviewed proof fixes the last part of lowering and the resource
reader. This matters when the same package has original SDK files,
an unsaved overlay, generated code and unchanged siblings.

1. [Mirror](P3Mirror.lean) chooses roots for checked shared targets,
   parameter witnesses, kept host files and overlays. A host rewrite
   expands to the other shared files in its package. A changed file
   cannot also be a link. The native root admits `base`, `core`,
   `vendor`, `shared`, `bin` and `lib`. A directory with a change
   below it is inspected. An unchanged directory is projected as a
   unit. An installed runtime package uses the filtered backend view,
   while a file at the runtime root retains its original authority.
2. [Projection](P3Projection.lean) takes a draft of the planned outputs.
   Generated code takes precedence over a raw replacement at the same
   path. A plan with no matching root or inconsistent directory names
   fails. Refusal, failure and divergence of the upstream machine are
   preserved. A successful result carries the calculated dependencies.
3. [Resource observations](P3Resources.lean) distinguish a proposed
   destination from a read of the backing file. The resource world uses
   sorted child names, with a trailing slash for each directory. This
   enumeration is separate from the source reader's regular files.
   [Exact capture](P3ResourceProofs.lean) fixes response values, order
   and multiplicity. A missing response differs from a zero-byte file.
   A stale plan cannot succeed by reading the previous output.
4. [Publication](P3ResourceDelivery.lean) reduces `assemblyFiles` to
   freshness and disjoint file names for each demanded input. Every
   published resource must have a backing read. [Sender preservation](P3ResourceSend.lean)
   uses the actual edit check on retries. Both the accepted files and
   every earlier launch of that run retain the resource bytes.
5. [Route accounting](P3MirrorRoute.lean) recovers the draft from the
   same lowering execution. Every selected link occurs in the emitted
   resources and every emitted resource comes from such a link. The
   ordinary result is compared by behavior, so cache layouts may differ.

These are claims about a normalized file view. The proof still needs
the incoming classification of shared files, physical output names,
helper bytes and evidence that the observed inventory corresponds to the
real filesystem. A directory link in Rust need not read all descendants.
The finite projection describes the resulting visible files. Relating
that view to lazy native reads, physical aliases and empty directories
remains open. The encoding of dependencies is internal to the model.
It makes no assumption about a Rust serialization format.

An ordinary source-relative `#load` or `#exists` is a different case.
Its path continues to refer to the original package. The native regression
edits a same-length payload and creates and removes a file with the
source unchanged. It checks build, run and vet in a directory containing
decoys with the same leaf names. [Kernel tests](P3MirrorTests.lean)
exercise SDK selection, overlays, resource reads and negative cases.

### Corrections and the source snapshot

The [edit policy](P3Standard.lean) is deliberately distinct from the
plain verdict law. Plain commands must leave the input files alone.
`vet --apply` checks the program, can apply changes, and suppresses the
old memory verdict even when there are no fixes. A fresh plain vet makes
a claim about the new snapshot. The [permission test](P3Corrections.lean)
reads the grouped options. A value passed to `--cache-dir`, a program
argument after `--`, a declined confirmation and an unsaved overlay
cannot authorize writes.

The native history records each file replacement. Require the original
file and bytes in the entry project, a unique path per changed file and a
single [replay](P3EditSyntax.lean) from the prior bytes to the observed
result. The replay checks for whole tokens, preserved comments and
ordered, nonoverlapping edits. It distinguishes a semicolon in a
formatted expression from one in the literal text. The location map
translates trap and witness positions. It cannot change program output.

For every previously valid configuration of the entry, require the
revised source to have the same settings, public interface, host work,
permitted inputs and allowed and required behavior. Preserve memory
safety and the set of reachable violation traces after shifting source
locations. One script has to work across all those configurations.
The [repeat proof](P3EditProofs.lean) requires actual
termination and zero further writes on the second ordinary apply, even
with different cache history. Neither a refusal nor a timeout can count.
[Source cases](P3EditCases.lean) replay the same five edits as the Mac
test and check rejection of stale snapshots and invalid scripts.

[After applying an edit](P3EditedCommands.lean), a fresh build must
publish an image that preserves the original program's permitted and
required outcomes. Run must launch the revised program and preserve its
observable behavior. A fresh safe verdict also establishes safety for the
old snapshot. A fresh unsafe trace must have an original witness whose
locations move to those in the report. An undetermined verdict still
requires a positive gap count. The [tests](P3EditCases.lean) show why a
deleted token can collapse several offsets and why a stale violation
trace cannot be reused. These are consequences of the command laws for
one entry, even across changes of target or cache. They do not assume the
editor wrote anything or that either command succeeded.

These laws constrain the whole batch. A lexical check alone cannot
establish that a declaration is unused or safe to convert. The proof
still needs per-rule selection evidence, treatment of ignored code and
dependencies with uncertain initialization, mapping of remaining
diagnostics and correspondence to physical source writes. The permission
reader covers ASCII confirmations. The repeated-run requirement applies
to noninteractive ordinary apply.

### Pure callback values

[Typed copies](P3GeneralCallbackBinding.lean) use the declared signature
at each step. The selected instance travels with the value. The same
rule applies when binding a parameter or a result. A compatible runtime
target alone does not authorize a conversion.

The [signature reader](P3Types.lean) keeps purity, ordered parameter
types and the result separate from the native spelling. An ordinary
procedure slot can hold a pure function. Reading the value back through
that slot cannot promise purity. A type alias retains the original
promise. [Argument checking](P3Operands.lean) specializes a generic
callback against the expected type and records demand for its body even
when all the calls are indirect.

[Dispatch](P3CallSteps.lean) saves the selected address before evaluating
the arguments. It checks the callee's concrete signature and enters the
frame with the arguments in declaration order. A nil call from a checked
function traps. Attempting unchecked indirect access in an ordinary
procedure instead produces an event for the memory analysis. The
[lemmas](P3CallbackProofs.lean) distinguish these outcomes, cover the
one-way purity conversion and show which stack prefix survives.

The [source examples](P3CallbackCases.lean) include a copied value that
outlives reassignment, an effectful argument, a generic target during
`#run`, a guarded action, a borrowed input with a fresh owned result and
four forbidden conversions. [Delivery](P3CallbackDelivery.lean) applies
the conditional command theorem to the successful executions and one
refusal. The native tests check the trap fixture by compiling it. Lean
checks its trap at the call. The compiled mixed example gives the expected
output, while the native analyzer returns undetermined. The model does
not require every safe program to receive a positive verdict.

This fragment covers first-order values with scalar or integer slice
ports and at most one result. Higher-order signatures, stored fields,
captures, returning callbacks, metadata, overloaded and constant targets
and complete diagnostics remain open.

### Trailing inline callback defaults

[Argument completion](P3Operands.lean) first infers a generic instance
from supplied arguments. When only the final callback is missing, the
reader can select the inline procedure declared by that routine. Its
private key is distinct from source identifiers. The
[proofs](P3DefaultProofs.lean) show that the call preserves the original
argument instructions and appends one address. Supplying a value, even
`nil`, skips this step. The helper cannot be called by its internal name
as an external entry.

The [examples](P3DefaultCases.lean) check the printed order, a runtime
override, explicit nil and the helper inventory. Overriding a default can
avoid specializing an inapplicable body, but it cannot hide a capture
of the enclosing procedure's runtime parameter. The capture example
requires a rejection at the reference to `b`. The
[command proofs](P3DefaultDelivery.lean) use the same original bytes for
ordinary build, run and vet. The mixed case is undetermined on the Mac.

This covers one trailing inline callback whose type variables can be
inferred from its arguments. Multiple defaults, general global lookup,
callback-local declarations, value-dependent parameters and overload
selection remain open.

### Result type queries

The [package reader](P3PackageSyntax.lean) recognizes the installed
`thor:intrinsics` module and its file-local qualifier. A project package
with the same member name does not confer the intrinsic. A top-level
alias such as `Selected :: ti.result_type_of(choose(mark(91), mark(92)))`
checks the complete call. [Type resolution](P3Instances.lean) retries
forward references after progress, resolves formal arguments and checks
generic predicates. Only the result type enters the alias table.
[Erasure](P3Query.lean) shows that changing the instruction sequence of
an already checked witness has no effect on that insertion. Neither
the host nor the running program executes the witness.

In the [example](fixtures/query/main.thor), only the later ordinary call
prints the argument values and the marker inside `choose`. The expected
output is `7, 1, 2, 93, 3` on separate lines. [Error cases](P3QueryCases.lean)
identify the conflicting argument in both a direct and a generic call.
A wrong argument count or a call without a value points to the query.
An unknown declaration must go through further resolution.
[The diagnostic proof](P3QueryProofs.lean) accounts for earlier readers
and [command delivery](P3QueryDelivery.lean) uses the original bytes.

This fragment handles a single concrete result and direct procedures
with available signatures. Local type expressions, type-only generic
instances without executable uses, inferred overloads, computed targets,
multi-result names and general type-parameter defaults require further
rules. Existing translation tests exercise several of those behaviors
separately.

### Dependent type defaults

[The parser](P3Instances.lean) binds a trailing `$R: typeid =
ti.result_type_of(f(x))` in the declaring file. The qualifier must
resolve to the intrinsic import. The witness reads the **types** of
earlier arguments in the written order. [Specialization](P3Types.lean)
checks the callback's ports and adds the unique scalar result to the
type environment. The [caller](P3Operands.lean) can supply that type
positionally or by name. A conflicting scalar type requires a diagnostic
at the original call. The permission pass must preserve that diagnostic.

[General lemmas](P3DependentProofs.lean) recover the type substitution,
preserved body, runtime arity and order of evaluation. In the
[fixture](fixtures/dependent/main.thor), two distinct callbacks produce
two instances of `apply`. The explicit and inferred integer results use
one instance. [Kernel checks](P3DependentCases.lean) cover the reflected
names, nine printed effects, bad qualifiers and conflicts.
[Command consequences](P3DependentDelivery.lean) apply the public build,
run and vet obligations to both the successful case and the error.

This definition handles one trailing default in a procedure with a
single scalar result, plain earlier operands and a direct callback
witness. It does not yet cover job expansion, packing multiple named
results, dependent expressions, arbitrary overrides or full diagnostics
when resolving the witness fails.

### Caller expressions and locations

[Signatures](P3Types.lean) store automatic and overridable caller defaults.
The target of a capture is an ordinary parameter position, recorded before
specialization. Names may change across a callback conversion. A different
automatic target remains incompatible even when the native parameter types
are identical. Reading the hidden parameter in the callee gives its value
type. The automatic constraint applies at the call boundary.

[Capture](P3Capture.lean) reads the syntax at the invocation. It renders
positional scalar expressions and whole calls, and projects the original
one-based line for `int(loc.line)`. Captured text is static. The modeled
values contain the observable text or line, with no assumption that their
bytes encode a native pointer. A defaulted argument has empty captured
text when omitted. The [proofs](P3CaptureProofs.lean) separate the original
argument code from the static metadata and reject attempts to supply an
automatic value. [Command cases](P3CaptureDelivery.lean) connect the
[fixture](fixtures/metadata/main.thor) to ordinary build, run and vet.
A [second fixture](fixtures/metadata_target/main.thor) distinguishes
captures of the first and second of two same-typed arguments.
The delivery proofs assume the main correspondence claim. They do not prove it.

Remaining work includes all other location fields and path flags, the
general Odin expression printer, argument reordering, nonliteral defaults,
variadics, foreign and exported procedures, the full conversion rules,
forwarding through generated helpers and mapping payloads. The case
reader uses original ASCII file offsets and declines unsupported syntax.

### Native command selection

[Routing](P3Routing.lean) decodes the delivered file or directory, tool,
action and options. A malformed image fails internally, even when the
response adapter would have accepted a launch. Only generation can
succeed without a launch. [The proofs](P3RoutingProofs.lean) recover the
entry, executable and verb of the final invocation after mapped edits or
a retry with one module or one thread. The last invocation uses the files actually delivered.
[Cases](P3RoutingCases.lean) include a malformed action, file-mode
conflicts, raw diagnostics and retries.

The [lowering interface](P3Envelope.lean) accepts a destination and
generated content. It has no field for replacement arguments. The loader
records the caller directory followed by the argument list in the
snapshot. These are separate strings, so spaces and delimiters are
preserved. [The route proof](P3EnvelopeRoute.lean) derives agreement with
the original source settings from a successful five-pass computation.
It recovers the tool, action, flags, working directory and ordered
collection bindings, even after a retry. The emitted destination is
still a planner choice. `Envelope.command` now supplies the worksheet
field that distinguishes generation from all other driver requests.
The [tests](P3EnvelopeCases.lean) distinguish
identical arguments from two caller directories, a directory named
`build`, arguments following `--`, and malformed requests.

[The switch proof](P3Mode.lean) compares the parsed user flags to the
argument vector in the last native invocation. For build, run and vet
it proves exact order and multiplicity for `-no-bounds-check`,
`-no-type-assert`, `-disable-assert`, `-debug`, `-o:speed`, `-o:size`,
`-o:none`, `-warnings-as-errors` and `-ignore-warnings`. It drops the
verb and entry by position. [Regression cases](P3ModeCases.lean) include
switches embedded in setting values, repeated operands and module retries.
This covers the modeled isolated route. Cache agreement and equivalence
to Rust execution still require proofs.

[Flag selection](P3NativeFlags.lean) retains the order and duplicates
of forwarded user arguments. It projects collection paths, application
settings, source policy and platform instrumentation. Only publishing
can replace this vector. [Examples](P3NativeFlagCases.lean) cover
duplicate definitions, resource quoting, explicit linkers, unchecked
policy inputs and cross-target selection. The worksheet binds the
sender to this operation. The installation, resource selection, policy
status, diagnostic mode, output and environment must agree with the
real compiler.

### Native attempts and generated file repairs

The five-pass worksheet constructs the [response](P3NativeReplay.lean)
from process results. A service cannot directly mark a compilation
successful, request a retry, or supply a replacement bundle. The
[decision](P3Child.lean) separates a silent compiler fault eligible for
one serial retry from a link collision eligible for one module retry.
[The command proof](P3RetryPath.lean) allows exactly five command
sequences between edits. The two retries may occur in either order.
A generated file repair is a separate step. It requires a matching
declaration for every reported error and applies the
[byte edits](P3NativePatch.lean) in the specified order. Each step
retains the original settings, entry and resource files.

Both worksheets now [decode](P3OutputDecode.lean) raw compiler stderr
before the retry, edit and diagnostic decisions. Whole JSON objects keep
their metadata. Interleaved packets preserve diagnostic and progress
order. Invalid UTF-8 is replaced in progress, but invalid bytes inside a
JSON string reject that object. The [row projection](P3OutputJson.lean)
keeps file presence separate from an integral byte offset. The
[command proofs](P3OutputAccount.lean) exclude module retries in the
presence of a source error and require an eligible declaration and
matching first message for every error in a repair. This does not yet
prove agreement with Rust for all bytes.

Schema 21 replaces a supplied final diagnostic decision with
[source-pass inputs](P3BackendNotes.lean) and a [report policy](P3ReportPolicy.lean).
The service can supply the frontend's preliminary rows. It cannot take
the capture and return an arbitrary split between fatal errors and other
messages. [The proofs](P3ReportProofs.lean) retain each distinct report
key after normalization and rule out accepting an ordinary native error
on a successful exit. The [transcript](P3Carry.lean) uses the exact
launch list and the process and declaration observations for each attempt.
It prepends only recovered warnings from repaired attempts. Serial and
module retries contribute no rows. The last attempt contributes its own
messages and information. The legacy success target stores the launch
list, so the transcript is reconstructed separately.

[Command reporting](P3ReportCommand.lean) distinguishes source findings
from the memory verdict and gives precedence to a failed native exit,
then reported errors, then a proven violation. A project-level gap alone
does not trigger `--unverified=error`. This projection handles non-editing
commands and final source positions. Proving the origin of the source and
analysis rows, suppression of dependent errors, general remapping, exact
rendered bytes and correspondence with every shipped execution remains
open. [Controls](P3ReportCases.lean) include a two-launch transcript and
reject wrong calls, stale bytes, reordered, missing and surplus launches.

[Packet controls](P3OutputCases.lean) run in the ordinary Lean audit.
Run `python3 verification/phase3/check.py --with-packets`
for an additional local comparison against the Rust reader and actual
Odin output. It needs the locked serde_json dependencies cached offline.

The [declaration index](P3DeclIndex.lean) uses the generated snapshot
and the original sources. Prefer exact paths. On a miss, require a
matching filesystem identity. Reject names outside the destination,
non-block declarations, explicit file vet policies and original names
outside a procedure. The [parser](P3DeclSyntax.lean) accepts the supported
grammar first and consults the remaining syntax input only on a miss.
This fallback is keyed by file bytes and language, independently of the
diagnostic, target offset and requested name. The [repair proof](P3DeclProofs.lean)
recovers the two parsed files and original identifier for each error.
Deriving the physical file observations and source snapshot from the
loaded project is still required.

Each repair [reconstructs the span map](P3Remap.lean) from the same
byte edits. Copied intervals limit how far an exact source span can
extend. Insertions keep the original variable's location. Empty edits
own no locations. At a boundary, take the following interval, except at
end of file. [The provenance proof](P3RemapProofs.lean) traces every
new location to an old location for that file or a nonempty insertion.
This is the position lookup used for subsequent diagnostics. Reconstructing
separate debugger regions and on-disk map metadata remains a distinct duty.

The [attempt ledger](P3ChildAccount.lean) accounts for each invocation
of a successful isolated delivery, including failed invocations.
[The route theorem](P3ChildRoute.lean) starts at the caller and recovers
the last process result for ordinary build, run and vet. It checks the
executable bytes, directory, argument vector, invocation number and
delivered files. The last compiler process exits successfully without
timeout or oversized output. A subsequently launched program can
still fail or diverge. [Retry](P3RetryCases.lean) and
[repair](P3PatchCases.lean) cases exercise both orders, refusal
conditions, UTF-8 boundaries and duplicate reports.

Actual process results, diagnostic decoding, declaration lookup, origin
updates and policy findings still need independent definitions at the
production boundary. Equivalence to the Rust implementation and warm
execution remain open. The separate standalone Odin requirement allows
no repair or retry.

### Selecting the input for the resolver

The [front pass](P3Inspection.lean) computes the packet list from the
snapshot that entered the pass. It scans the active files and checks
that keys are unique and the rows refer to the original bytes. The
binder receives this computed input and can return active sites,
bindings, a graph and layouts. It cannot replace the snapshot or give
the next phase a different tree. If packet construction fails the
binder can still refuse with diagnostics. An attempted success in that
case is a model failure and cannot certify a valid build or an invalid
input.

`Inspection.forced` proves packet agreement even for two different
binders and schedules on a common snapshot. The [route proof](P3InspectionRoute.lean)
identifies the effective file, including overlaid files, using the
physical read and the original image validity obligation. The remaining
selection proof still has to account for actual file reads, permissions
and locations. For each unconditional direct write in the lexical
fragment, `Inspection.assembled` requires a record at the exact use
and requires every record there to name the same slot. A declaration
with several names has several slots. The check never repairs missing
or contradictory records. `Inspection.recorded` now supplies this part
of the route proof even without a premise of source validity.
The [tests](P3InspectionCases.lean) exercise all three ordinary commands,
a broken inactive file, changed and unrelated overlays, duplicate keys,
incomplete input, refusal, divergence, shadowing, multi-name assignment,
duplicate records and UTF-8 offsets. Writes through a selector, index or
conditional declaration still require the general resolution rules.

## Cache correctness across histories

The [worksheet](worksheet.py) gives proof authors three concrete cache
requirements. [The equivalence proof](P3CacheInterface.lean) reconstructs
the original three fields from them and also proves the converse. It uses
the existing positive example to ensure that a real invocation is in scope.
The number of outstanding proofs is unchanged.

* `Entries` checks each value the decoder accepts. Run the independent
  dependency computation for its key using only answers recorded in the
  packet. Require the same payload **and** exact read sequence, including
  order, repeated queries and negative observations. A missing file is
  different from a query with no recorded answer. [Replay](P3PacketReplay.lean)
  proves this equivalent to existence of an originating world. Even an
  unused slot matters under the current statement. An arbitrary prior
  history can publish any bytes in three edits before the positive example.
* `Queries` requires the native computation to finish and every reached
  memo transition to give the independently computed reply for the
  current world. The [proof](P3CacheReplies.lean) covers replies ignored
  by the continuation. A finite failure meets the termination clause only.
  It cannot replace successful delivery.
* `Comparison` compares the fresh model on the isolated request to the
  observed native result on the original history under the existing
  renaming relation. The proof connects them through the journal and
  actual request trace, including interruptions and concurrent edits.
  No additional restriction on histories or schedule is required.

[Native command traces](P3CacheTrace.lean) preserve the complete list
of actual memo operations and replies up to exit. Given an ordinary
command duty, [observer erasure](P3CacheErasure.lean) proves that the
monitored and original computations have the same unique sequence,
including mandatory refusals. At each position replay starts with the
previous disk, applies that position's competing edits, then applies
the command's own edits. Matching the resulting sequence is equivalent
to the original native execution condition for any codec. It is a
separate obligation from command output correctness.

On any two such sequences with verified replies, equal keys and equal
input worlds imply equal replies. For a successful lookup only its
recorded observations have to agree. The second invocation can use
a different slot, see unrelated file changes and have a different
history. [Order controls](P3CacheOrders.lean) include two ignored replies
that could produce the same terminal status but admit no consistent
codec, a move to another slot and interrupted competing updates.

[Controls](P3CacheTests.lean) include a correct payload with a missing
repeated query, incompatible replies to one query, a changed directory,
a key in a different layer, an interrupted second writer and a later
change to the file. These results do not show that the shipped decoder
validates all accepted bytes. The actual decoder, dependency computation
and processor still need independent definitions. If the codec relies on
a trusted writer, the unrestricted prior history is a substantive proof
obligation and cannot silently be restricted to successful past builds.

## Parallel mapping

The ordinary call reader recognizes `thor:basic`'s `pmap` on an integer
slice with a single integer argument and result. [Argument binding](P3ServiceCalls.lean)
evaluates the written operands once, in order, then rearranges their
captured values. The [boundary checks](P3MapBoundary.lean) distinguish
all six orders and reject an untyped nil callback from this reading.
That case needs overload information and cannot acquire a signature
from the job type alone.

[Execution](P3MapMachine.lean) suspends the caller with its cleanup
stack intact. The workers and the caller step through shared storage.
Each callback reads a current input element and writes its own index
in the output. The scheduler can switch workers between instructions.
A nested map executes serially within its lane. A negative request
traps even for an empty slice. Refusal of the output allocation traps,
missing work storage uses a single chunk, missing task storage runs
the original partition locally, and failed starts leave their chunks
in the caller queue after chunk zero.

The [partition proof](P3MapProofs.lean) counts jobs with multiplicity,
establishes one owner per index and rules out early resumption.
[Lifting instructions](P3MapEffect.lean) preserves available and illegal
access attempts, sites, effects and heap transitions for vet.
[Shape rules](P3MapShapes.lean) use the ordinary generic substitution
and distinguish a single whole element from spread struct fields.
They cover fixed arity, omitted trailing defaults, actions, and
named, unnamed or explicitly renamed outputs. The worker receipt
theorem connects accepted resource choices to the existing abstract
schedule laws. It still needs a proof relating every completed
instruction trace to that log.

[Local execution](P3MapLocal.lean) uses a different argument from
running an example with one schedule. A batch with at most one job
or an explicit request for a single worker has the same partition
under every resource choice. Every alternative step has either the
checked successor or a terminal trap. Induction over the heap trace
then proves safety for every input and every choice. The [cases](P3MapSafety.lean)
include an offset subview, an empty batch, a single worker and an
invalid request. A possible remote start, a stale read or an exhausted
witness cannot earn this certificate.

[Sampled schedules](P3MapTrace.lean) witness possibilities. They
cannot justify safety or the only possible outcome. [Source examples](P3MapCases.lean)
and [interleavings](P3MapInterleave.lean) cover reassignment, partial
creation, printing between chunks, overlapping nested allocations and
six explicitly disproved alternatives. [Ordinary commands](P3MapDelivery.lean)
under the six primary duties permit different callback print orders
while preserving row order in the examples. The released input
supplies a source failure, so a verifier may decline to decide but
cannot call it safe. Only vet sees that fixture in the native tests.

The executable reader still needs general dispatch for other job and
result types, actions, defaults and variadics. Also open are custom
allocators, exact context inheritance, general callback effects and
races, fairness, compile-time mapping and native worker correspondence.
The wider shape checks are separate from the integer runtime path.

## Checked worker loans

The [reader](P3WorkerSyntax.lean) checks the selected installed
`thor:workers` collection, a single integer slice, direct callbacks
and straight-line calls with deferred waits or deletion. Callbacks
traverse the slice, reading or incrementing each element. The reader
requires a fresh name for the result of `join`. It runs only after
the previous readers have declined the input. Unsupported programs
continue to the remaining specification. They acquire no verdict
from the worker reader.

[Loan compatibility](P3WorkerLoans.lean) uses the allocation identity
and a different token for each job. A read can overlap another read.
Two simultaneous writers need disjoint explicit ranges. Waiting for
one job does not give back storage another job is using. Transfer
requires a matching join. [The history proof](P3WorkerHistory.lean)
checks every prefix of an accepted command list, including deferred
operations in execution order. Normal completion requires exactly
one release, after the caller regains the owner. A deferred deletion
remembers the named binding. If a transfer consumes `a` and the join
returns `b`, a prior `defer delete(a)` cannot release `b`. Registering
`defer delete(b)` after the join works. This is a static statement over
the accepted operations.

[Execution](P3WorkerRuntime.lean) uses the same storage operations for
the runtime and for vet. Every callback receives a projected window.
Remote work can interleave with the caller between a load and a store.
A failed thread creation runs the same action inline. Failure to
allocate a task traps before starting that task. An explicitly empty
range still calls the worker. The [partition proof](P3WorkerProofs.lean)
shows every element belongs to exactly one piece and pieces are
nonempty when the job count is bounded by the length.

[Examples](P3WorkerCases.lean) use the original files and compare
effects, final storage and termination for three schedules. The
[command theorem](P3WorkerDelivery.lean) uses the independent ordinary
duties to relate the same selected program to the vet verdict, build
image and run child. The schedules establish possible executions.
They do not establish all-schedule safety. Full correspondence with
the native scheduler, aliases and nested payloads, indirect actions,
mailboxes, arbitrary control flow and diagnostics remains open.

## Shared handles and guards

The [block reader](P3Blocks.lean) resolves the actual `thor:shared`
import, including an alias. It tracks the role and payload type of
each handle at its lexical binding. The [instructions](P3BlockSteps.lean)
use the same heap as ordinary operations. A deferred release reads
its slot on scope exit. A retained child is a separate owner, and its
cleanup is still pending when an early return unwinds the outer scope.

The [pool](P3TicketPool.lean) distinguishes three results of requesting
a handle. A granted ticket is fresh, a denied request returns an invalid
handle, and exhausting the per-type generation counter traps. Assignment
copies a ticket. It cannot grant another independently releasable one.
[A single operation](P3TicketProofs.lean) projects onto the
[existing ticket semantics](../../proofs/VetTickets.lean).
For [any finite history](P3TicketHistory.lean) of one generation,
including unrelated changes preserving its book, an expired ticket
stays expired. Access through a slot requires a current ticket and a
matching guard role. Once there are no owners, even a live weak ticket cannot
restore the payload. The number of requests to destroy the payload plus
the final pin bit is one. This counts logical releases. The proof that
the native implementation performs each request remains separate.

[Six source examples](P3TicketCases.lean) cover aliases and independent
retains, nested children, copied slices, late evaluation of defer,
reader exclusion inside a loop with early return, and a stale read guard.
Lean derives each final observation for arbitrary input. The last case
traps at `shared.get(t)` before a memory access. [Delivery](P3TicketDelivery.lean)
requires every run of both images to agree, assuming the ordinary
command duties. A sound vet can return safe or undetermined on these
sources. Reporting a memory fault would contradict the proven traces.
[Boundary tests](P3TicketBoundary.lean) distinguish wrong imports,
unsupported types and roles, old generations and exhausted pools.

The reader covers local integers, Booleans, single-element integer
slice copies and nested children, with successful allocations.

For the [general handle rule](../../docs/ownership-composition.md),
use one book per cell generation in the pool for the exact payload
type. Pass the same pool and heap through calls and defers. A handle
denotes its type, slot, generation and kind. A shallow copy preserves
all four. Apply `VetTickets.step` to that book alone. On denied
acquisition return the invalid handle without advancing the counter.
On success issue a fresh ticket in that cell and advance the pool's
generation. Exhaustion or a failed required allocation traps before
delivery. Reusing a slot cannot revive a ticket. Closing an inactive
ticket has no effect. For an active ticket, release the payload exactly
on the transition from pinned to unpinned. Retain the book while a weak
ticket survives. Upgrading requires a live strong ticket in that book.
Use the separate worker protocols for concurrent sharing. A worker
cannot use this single-threaded pool.

For payload effects compose these operations in order, stopping on
failure and preserving earlier effects.

* A retained child is its own strong ticket. On parent destruction
  close that ticket. Obtaining a child under a live guard retains a
  new ticket. A stale guard returns an invalid child.
* For `create_copy` clone before installing. For `snapshot` require a
  live read or write guard before cloning. Each clone uses the
  [graph rules](P3GraphTopology.lean) with the heap allocator for both
  destination and scratch. Its owner is the cell or the snapshot caller,
  respectively. A slice copy uses the caller's current allocator.
* For `replace_copy` require a live writer, clone the new graph,
  install it and then free the previous graph. A clone failure leaves
  the old graph installed. A release failure after installation cannot
  restore it. Free the current graph on loss of the last pin. Propagate
  graph errors as traps, including any partial releases. The same rule
  applies to the caller's `free_snapshot`.

Deriving the native pool layout and proving the shipped implementation
performs those operations remain separate.

## Deep copies of cyclic record graphs

The [graph rules](P3Graph.lean) read a root, discover its reachable
records, reserve all destinations, rewrite their pointers, then
store the patched records. Assignment of an ordinary record instead
copies its immediate bytes and reference identities. Destruction
walks the current graph before freeing anything. It cannot use the
work list from an earlier clone operation.

The [block reader](P3Blocks.lean) derives one homogeneous recursive
record layout from a declaration with an integer payload and one or
more typed pointer fields. It handles address assignment between
outer records, ordinary value copies, pointer aliases, field paths,
payload reads and writes, cloning from a local address or a pointer,
and destruction from the returned root. The two qualifying calls
use explicit error tests. The execution here models the successful
allocator case. [Block steps](P3BlockSteps.lean) use the same memory
instructions as runtime and vet. The stack cleanup and graph
destruction steps are separate.

* [Discovery](P3GraphScan.lean) relates the frontier to actual
  references in loaded values. [Termination](P3GraphWalk.lean)
  counts unseen heap objects, then pending edges. Repeated edges
  cannot prolong the walk indefinitely. A completed snapshot
  contains exactly the reachable record bases, each once.
* [Reservation](P3GraphReserve.lean) reads each generation from the
  heap allocation it performed. For a fresh heap the copied references
  are separate from the starting objects. [Topology](P3GraphTopology.lean)
  proves preservation of every finite field path and both directions
  of alias identity in the patch list, including interior offsets.
* [Heap execution](P3GraphMemory.lean) gives a reachable access fault
  or the actual release or store sequence. After successful destruction,
  the surviving references are exactly the old live references outside
  the reachable generations. The [combined result](P3GraphContract.lean)
  links the table, path properties and store sequence. Proving general
  readback from all stored layouts and proving successful operation for
  every valid graph remain separate from this result.

[Source cases](P3GraphCases.lean) check [a cycle with a shared child](fixtures/graph/cycle.thor),
the nil case, [a stale alias](fixtures/graph/expired.thor), and delegation
for unsupported declarations and paths. The cycle prints four lines
(`12`, `7`, `5`, `3`) and restores the initial heap for every admitted
startup. On the stale read at bytes 305–312, a safe verdict contradicts
the checked trace. [Command results](P3GraphDelivery.lean) specialize
the ordinary duties to both examples. The conclusions depend on the
six command proofs. The native comparison exercises these paths separately.

The [library contract](../../docs/deepclone.md) also covers mixed
layouts, interiors, overlapping extents, dynamic collections, schema
validation, allocator choice, rollback and partial release failure.
These remain open for the general source reading.

## Scoped arena lifetime

The [block reader](P3Blocks.lean) accepts `context.allocator = basic.scoped_arena()`
under an explicit `thor:basic` import, along with scalar code, branches,
loops, early returns, one-element integer slices and shallow views.
[Storage](P3Arena.lean) records the creating allocator and the dynamic
depth of each installation. A slice belongs to the active arena even
when it is allocated inside a deeper lexical block. Creating another
view does not transfer release authority. Reassigning a view changes
which generation it names.

[Conservation](P3ArenaProofs.lean) holds for arbitrary linked stacks.
Destroy the child blocks first, then return the management cell through
the saved parent. A parent arena can retain that allocation until its
own destruction. Each step removes a logical allocation or shortens
the active chain. At the root, the release sequence accounts for all
owned storage. [Instruction traces](P3ArenaDrain.lean) cover both
fallthrough and return. [Heap replay](P3ArenaHeap.lean) proves that
a bad cleanup leads to a reachable fault or the surviving references
are exactly the previously live generations outside the release list.
The linking invariant is a premise of this general result.

The [closed examples](P3ArenaCases.lean) derive the behavior directly
from the files. In [nested.thor](fixtures/arena/nested.thor), three
loop activations preserve one outer alias and the early return prints
`10` with the original shared heap restored. In
[expired.thor](fixtures/arena/expired.thor) the assignment to `b`
leaves a view of a retired generation. Lean derives the bad read at
bytes 274–278. [Delivery](P3ArenaDelivery.lean) requires a verifier
satisfying the ordinary duties to exclude a safe verdict there.
On this Mac the compiler issues a definite lifetime warning with an
undetermined whole-program verdict. The test only runs vet for this case.

The block semantics assume successful allocation and abstract each
allocation as a logical block. They leave explicit allocator parameters,
manual deletion in an arena script, allocator failure, resets, temporary
allocators, escape through calls and physical page layout open. The
native tests exercise additional runtime behavior independently.

## Proof worksheet

Run `python3 verification/phase3/check.py --worksheet` to print a Lean
draft. The 77 fields all have types in `Prop`. The draft supplies five
checked terms for the loader and one for command selection, leaving 71
proof placeholders.
A field shared across several stages has one proof. The adjacent
comment lists its uses. The main build supplies the missing terms as
hypotheses, checks the reconstruction with the same six proved terms,
and walks its actual proof dependencies.
The separate `--goals` command prints the inner 67 obligations only.
`Load.progresses` proves termination even when the options, directory
or settings reader fails. The bound driver cannot halt at the toolchain
selection step. The other three exit proofs still have to establish that
the chosen result matches the language definition.

The proof task has three inputs. Keep them separate when preparing a batch.

| Name in the worksheet | How to supply it |
| --- | --- |
| `remainingSource` | Supply independent source rules for the rest of the language through `Flow.Source`. The worksheet applies `Reviewed.standard` to `Extension.finish remainingSource`. It fixes request selection, command normalization, scheduling of required host jobs, all reviewed readers and the interpretation of runtime instructions. The remaining rules must cover all other combinations independently of the compiler. |
| `installation` | [Provision.Process.Station](P3Station.lean) fixes the deployment, machine transitions, compiler service and Odin interpretation. Its derived [system](P3Provision.lean) supplies all five ordinary services. The theorem uses the reviewed Thor source bytes. |
| `construction` | Four inputs remain in `Sheet.Assembly (Extension.finish remainingSource) installation`. Supply the binding pass, lowering planner, native settings, project observations, missing syntax and preliminary source findings in one front record, and the cache codec. The installation supplies the same process response to both models for identical compiler requests. The assembly derives the source classifier, driver, input packet reader, SDK projection, resource reader, original command settings and ordinary argument construction. Review and freeze these inputs before assigning individual proof bodies. |

The draft deliberately cannot elaborate in the absence of these bindings.
No `sorry` is emitted for a binding. The checked `Sheet.exactSheet`
theorem proves that the existence of a construction with those 77 fields
is equivalent to `Standard.Obligations` for the fixed reference and
tools. This equivalence uses the general seven-component `Construction`.
The worksheet uses `Sheet.forInstallation` over `Sheet.withLoader`. It
makes no claim that every possible construction uses the selected driver, packet reader or resource projection. No closed proof can validate the current standalone failure.

The independent source requirements have different jobs.

| Requirement | What would fail it |
| --- | --- |
| `reference_literals` | Classifying a plain local declaration as an error or inventing a divergent computation to drop it. The grammar allows four binding forms and arbitrary nesting under literal Boolean conditions. |
| `reference_domain` | Omitting a supported input or adding an unsupported input to the model's scope. |
| `reference_settings` | Using different source configuration or native settings, including for invalid requests. |
| `reference_valid` | Rejecting source required to succeed, losing a valid caller, adding or omitting an allowed effect, or dropping a mandatory possibility. |
| `reference_invalid` | Accepting source required to fail or changing a required cause, phase, site or related location. |

The reference rule for locals is an independent minimum. Its plain
invocations exclude flags that make warnings fatal. It expects no
effects from evaluating integer literals and returning from `main`.
This holds even with nonempty stdin and runtime arguments. The
reference separately requires empty host effects and safe memory.
It does not discard side effects from unused initializers in general.
The runtime regression counts those calls in all three build profiles.

## Before assigning proofs

A published instance must fix the independent reference and tools first.
A proof author can supply the remaining components as witnesses. Keep the
actual definitions visible for review. The following implementation work
remains even though the corresponding mathematical obligations are typed.

| Area | Checked examples and definitions | Outstanding production binding |
| --- | --- | --- |
| Meaning | [History](P3History.lean), [control](P3Control.lean), [observations](P3Meaning.lean), [calibration](P3Calibration.lean) | Typed source judgments beyond the scalar, block and call grammars, including how every access generates its instruction, the supported tool profiles and independent Odin semantics. The compiler schedule is fixed. Its implementation still needs a fairness argument. |
| Execution | [Pinned tables](P3Revision.lean), [invocation and result reconstruction](P3Native.lean) | Fix the trusted toolchain semantics and justify extraction of the observed events. Compiler source identity alone does not imply operational equivalence. |
| Input | [Overlay](P3Physical.lean), [walk](P3Load.lean), [packet](P3Frontend.lean), [project](P3Project.lean) | Validate the actual path, command, tool and target projection. Complete import and packet forms, errors, name and type judgments, specialization and all mandatory checks. The graph theorem assumes successful derivations. |
| Transformation | [Order](P3Order.lean), [storage](P3Storage.lean), [authority](P3Authority.lean) | Define the production binder on the computed packets and the lowering planner and actual primitive behavior, including host operations and all optimizations. |
| Delivery | [Maps](P3Diagnostic.lean), [publication](P3Publish.lean), [sender](P3Send.lean), [shipping](P3Shipping.lean) | Input classification for the [resource projection](P3Projection.lean), helper generation, worker and storage implementations, host inputs for the derived native flags and response classification. Printer assembly alone does not model helper construction. |
| Reuse | [Journal](P3Journal.lean), [adaptive replay](P3Replay.lean), [ranks](P3Rank.lean) | Bind the real byte codec and dependency program and prove that all reads are observed. Establish [exact entry replay, reached replies and agreement with isolation](#cache-correctness-across-histories). |
| Scope | [Register](P3Register.lean), [extent](P3Extent.lean) | Independently audit each claimed implementation fact, exclude vacuous cases and recheck the final closed root before changing release status. |

The theorem for an arbitrary `p : Parts` and `h : Work.Goals p` cannot be
used as a proof about the reviewed executable. A counterexample to a
universal claim can make its premises impossible even if the implication
type-checks.

## Representative proof index

These are checked proof bodies. Each entry names an example of the
reasoning that can be reused when proving the general production claims.

| Phase | Where to look | What the proof checks |
| --- | --- | --- |
| 3.1 | [P3Meaning](P3Meaning.lean) · `acceptedRuns`, [P3History](P3History.lean) · `coherentPrefixes` | A permitted context has a run. An infinite trace belongs to a coherent execution. |
| 3.2 | [P3Revision](P3Revision.lean) · `routed`, [P3Native](P3Native.lean) · `executionRequired` | The reviewed command table routes each action. Successful execution requires a build and a run on the recorded input. |
| 3.3 | [P3Rank](P3Rank.lean) · `descendsIff`, [P3Cut](P3Cut.lean) · `exactLaw` | Descent follows the execution. Merged intermediate states must satisfy all their origins. |
| 3.4 | [P3Physical](P3Physical.lean) · `exactPackage`, [P3Origins](P3Origins.lean) · `replay` | An unchanged set of observed answers preserves the effective source reading, its options and locations. |
| 3.5 | [P3Inventory](P3Inventory.lean) · `mustRead`, [P3Project](P3Project.lean) · `namedSlot`, [P3Exact](P3Exact.lean) · `soleWrite` | Active packets equal the independent parse of observed source bytes. Each successful lookup recovers the definition and name slot. |
| 3.6 | [P3Control](P3Control.lean) · `nestedCleanup`, [P3Order](P3Order.lean) · `operands`, [P3Authority](P3Authority.lean) · `notResurrected`, [P3Host](P3Host.lean) · `diverges` | Cleanup nesting, operand order and fresh storage identities are observable. |
| 3.7 | [P3Emission](P3Emission.lean) · `branches`, [P3Execution](P3Execution.lean) · `wrongOwner` and `workerOrder` | Assembly obligations reduce to files and compatibility. A changed owner or schedule can refute equivalence. |
| 3.8 | [P3Launch](P3Launch.lean) · `handedOff`, [P3Extraction](P3Extraction.lean) · `requiresReply`, [P3CacheInterface](P3CacheInterface.lean) · `factor` | The last invocation consumes the delivered image. Every actual cache response has to agree. |
| 3.9 | [P3Statement](P3Statement.lean) · `derive` and `uniqueReading` | [P3Transfer](P3Transfer.lean) gives the external claim under the explicit premises. A single invocation cannot choose different Odin verdicts. |
| 3.10 | [P3Extent](P3Extent.lean) · `combine`, [audit.lean.in](audit.lean.in) · `auditFields` | Related obligations refer to one route. All 67 operational, five source and five command projections occur in the public construction. The earlier result omits the final invocation obligation and fails that test. |

Projection coverage is a dependency check. It cannot establish that a
proposition says enough, that a branch is reachable or that the premises
hold for the shipping compiler.
