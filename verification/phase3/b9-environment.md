# B9 — the production statement and external environment

[Roadmap](../../docs/validation/translation-phase3.md) · [Progress](step-b-progress.md) · [Lean definitions](P3FinalEnvironment.lean)

## Completion audit update

The [subsequent audit](b-completion-audit.md) adds a seventh revision
obligation, `link.returned`, for executable and source file delivery at
physical exit. The current inventory has one observer and 28 open proofs.
The counts below describe the earlier checkpoints.

## B9.4c integrated statement and audit

**The proof-only test still fails.** The [joint statement](P3FinalStatement.lean)
now derives the five external services from a deployment and two language
descriptions. The [declaration](production-theorem.lean.in) still needs
one independent input, `documented : ReferenceRules`. Removing the local
variable and checking the declaration with automatic implicit arguments
disabled gives `Unknown identifier documented`. The [inventory](production-inventory.json)
records that absent definition separately from the observer and 27 proof
slots. Their breakdown is unchanged from [B9.3d](#b93d-final-statement-audit).

One observer must work for all four Cargo recipes. For each recipe the
external rules must admit an implementation, a defined Rust execution and
a usable Odin application. All implementations satisfying those rules must
meet the revision, ordinary command and source obligations. Both sides use
the same actual Cargo arguments. The source, command and emitted-file
requirements still apply, including standalone Odin with dependency paths,
mandatory errors, regular builds, execution, vet and edits.

The [signature check](production-signature.lean.in) compares the entire
proposition to an independently expanded expression. It checks quantifier
order, walks the actual proof constructors and keeps the draft out of
the audited imports. No external rule depends on a Thor verdict, the
selected revision, or a proof of its correctness.

### What still needs a definition

The toolchain assumption says the tools implement their language rules.
To use it in Lean we need a way to tell what those rules say about an
input. For example, the type of Rust elaboration admits a function
that rejects every source. Then no package resolves and the Rust
existence requirement fails. Even after excluding empty domains, the
[controls](operation-bindings.lean.in) show that two readers of the same
type can agree on an example and disagree on the next. These are tests of
the interface. They do not establish that both readers obey Rust or Odin.

The missing input must identify the installation policy and the intended
Rust and Odin judgments independently of Thor. This includes how source
becomes a typed object, which primitive steps it may take and how the
specified library and tool services respond. The process and service
rules below already say how to combine those judgments. They can use
relations without an executable interpreter.

For the next review, trace one real Rust input and one emitted Odin
input back to independent rules for those primitives. Record exactly
which rules would have to be imported or defined for arbitrary inputs.
Keep the choice of rules outside the proof. Quantifying over arbitrary
readers, choosing a reader inside a proof or silently introducing a new
axiom would change the claim. Repeat the standalone check with the
independent binding before marking the statement ready for C.

### B9.4 validation

The local Mac replay matched all 380 pinned inputs before and after the
build. The combined audit checked 38,701 theorem declarations and their
dependencies with 1,381 explicit imports, including the four worksheets.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the
statement definition. This count excludes the draft proof.

The workbench, definition audit and assertion hygiene suites passed all
98 tests. Separate temporary checks rejected 27 deliberate changes to the
draft, Cargo selection, path rules, native responses and quantifiers.
The standalone check failed on the missing input as expected and
`python3 verification/phase3/check.py --require-complete` returned 1.

## B9.4a deployment and package inputs

[Deployment](P3Deployment.lean) derives the site from an inventory of
installed tools. It checks the host against the [installer](../../install/from_source.py)
matrix, matches the exact executable bytes and retains the collection
pairs, profile support and resource policy. The matrix concerns native
hosts only. The target of a cross compile remains a separate input.
The existing baseline must have a working installation. No Thor project
or compiler result is an input to this policy.

The previous offline command is a logical build key. The release paths
use different actual arguments. In workspace-relative paths these are
the offline reference, the source and patch builds, the explicitly named
bundle binary, and the local release build. Preparation sees each real
argument vector, the complete original workspace, manifest, lockfile,
Cargo configuration and build script. Added files cannot shadow the
originals. The compiler proof still owes the entry point and the effects
of its own build script. No equality of different binaries is assumed.

The [checks](deployment-bindings.lean.in) cover the ten native pairs,
host aliases, missing or ambiguous images, all four recipes, missing
inputs, changed arguments and attempts to replace an original file.
Local offline Cargo metadata identified `thor-rust`, `rust/src/main.rs`
and `rust/build.rs`. That inspection is independent of the Lean obligations.

## B9.4b operational contracts

[Rust](P3RustOperations.lean) uses one static elaboration operation on
script and application sources. It cannot see the future user's command.
Each object supplies a state machine. Every reachable state must have a
step, and every possible step must be defined. Exit and fault end a path.
Only private steps with unchanged visible data may disappear. Possible
and required traces both come from complete paths, including divergence.
Script preparation additionally requires well-founded execution and one
agreed expansion on every exit. The expanded application must itself pass
Rust elaboration before the Cargo contract requires a binary. These are
obligations for the pinned sources, including the actual build script.

[Odin](P3OdinOperations.lean) uses the selected executable, inherited
operations, working directory, actual command and root files. A missing
read, a rejection, a link failure and a completed check are distinct.
The same typed object supplies the program and the input to publication.
Dependency reads can affect the diagnostics and service budget even on
a rejection. The existing program semantics determine execution from
the entry, storage, procedure table and steps.

The [operation checks](operation-bindings.lean.in) also show a limit.
Two candidate static readers agree on one input and disagree on a
second. Both fit the operation types. Local Rust 1.89.0 and Odin
dev-2026-10:8169255b9 accepted both well-typed examples in their own
languages and rejected an extra Boolean-to-integer control each. The
examples distinguish candidate readers. They cannot identify the intended
reader for all source texts.

## B9.3d final statement audit

This historical audit used a five-field specification directly.
[B9.4c](#b94c-integrated-statement-and-audit) supersedes that input.

**The production statement has been assembled. The proof-only handoff
is blocked.** The [declaration](production-theorem.lean.in) targets
`ProductionStatement documented`. Its [definition](P3FinalStatement.lean)
expands to [the revision obligations](P3RevisionLink.lean) at one fixed
toolchain interpretation. The [inventory](production-inventory.json)
records the missing external input separately from the open proof work.

| Scope | Open slots | Required result |
| --- | ---: | --- |
| Observer | 1 | Construct one causal observer, fixed before choosing an implementation. |
| External domains | 3 | Exhibit a provider, a defined Rust entry and a usable Odin executable independently of the Thor obligations. |
| Revision | 6 | Establish the build, defined execution, loading, observable runs, service use and emitted Odin for each conforming provider. |
| Ordinary commands | 1 | On the baseline, exhibit a fair attempt and valid and invalid inputs to each of build, run and vet. |
| Source | 6 | Read, ground and classify every supported input, account for faults, establish agreement and meet the literal rules. |
| Commands | 11 | Establish valid output, mandatory refusal, build, run, vet, rejection, edits, literals and the three example requirements. |

The first slot is a construction. The other 27 are propositions. A single
provider establishes consistency only. Every provider satisfying the
external laws must meet the remaining requirements. The same external
interpretation supplies the native operations for the source, the Cargo
and Rust rules, the Odin reading and deployment support. Neither the
observer nor the compiler proof can choose it.

### Why the handoff is still blocked

The checkout defines the type of `documented` and the conditions for
an implementation to conform to it. It has no independent Lean definition
of the five meanings for the intended deployment. In particular, given
any candidate `s`, the record

```lean
{s with resolve := fun _ _ _ => none}
```

has precisely the same type. It cannot satisfy `Live.rust`, which
requires a resolved crate, or `Link.built` on the baseline. Moving
`Live` into a premise would let that example pass vacuously. Even a
nonempty model of unrelated tools cannot establish what the selected
Rust and Odin services mean. Leaving the choice of model inside a
`sorry` would let the proof select its own standard.

The [signature audit](production-signature.lean.in) therefore elaborates
the proof term locally with a rigid input. It reports the slots directly
from the elaborated constructors and exports no declaration. Filling
these slots in the local check alone would not supply the missing input.

**Next requirement.** Independently bind the deployment, inherited
operations, Cargo resolution, Rust behavior and Odin reading to reviewed
external rules. Those rules can be relations and need no executable
interpreter. They must cover the selected toolchains without assuming
anything about Thor's success. Check the declaration with the real import
and no local variable. Audit that import for circular dependencies and
unapproved assumptions before setting `proof_only` to true. The size of
this work depends on the available external semantics.

### Repairs found by the audit

* The old example witnesses covered transpile and check. `OrdinaryDomain`
  now also requires the actual premises of the positive and negative
  build, run and vet rules. It uses the source book and command parser
  independently of compiler output.
* A private cache read between a child's exit and the parent's final status
  could leave the physical trace unchanged but make the parent model fail.
  Both now consume the delivered cache reply. Hits and misses can select
  different continuations. A second handoff remains a failure.

Run `python3 verification/phase3/check.py --production-inventory` for the
recorded inventory. The regular workbench check also compares it with
Lean. The release guard must continue to fail while the binding or proofs
are missing.

### B9.3d validation

The focused Mac replay matched all 380 pinned inputs and checked 26,928
existing theorem declarations and their dependencies across 710 modules.
All 98 tests in the workbench, definition audit and assertion hygiene
suites passed. No draft proof entered the audited imports.

Lean rejected nine malformed declarations and 23 changes to the statement,
observer, revision or service contracts. The checks included omitting vet,
using the valid source for the invalid decision, weakening trace agreement,
ignoring a cache reply and inserting the desired claim into the external
laws. As a control, swapping the source files for the command parser alone
made no difference. Both invocations have identical arguments and that
parser only reads arguments. Removing the local toolchain input left
`documented` unbound as expected. The completion check remains closed.

## B9.3c production correspondence

Fix the documented toolchain interpretation `s` first. The [revision
statement](P3RevisionLink.lean) then asks for

```lean
∃ o : Observer, Under s fun w =>
    Link s o w ∧ OrdinaryDomain s w ∧ Claim (reviewedSource s.native) (endpoint w o)
```

The five fields of `s` are external inputs. Use the deployment's published
support policy and installation for `site`, its inherited library and ABI
contracts for `native`, Cargo's workspace resolution for `resolve`, Rust
source behavior for `rust` and ordinary Odin on the selected executable,
arguments and dependency reads for `odin`. Resolve and interpret the same
crate, including the build script's effects. No field gets to assume a
successful Thor computation. `Under` retains the three nonempty-domain
duties and ranges over **every** implementation meeting those contracts.

| Open field | What the revision must justify |
| --- | --- |
| `built` | Resolve the executable rooted at `rust/src/main.rs` and build the pinned workspace with the locked, offline release arguments on the baseline and every equipped platform. Each reviewed path must select its original bytes unambiguously. |
| `defined` | Establish defined Rust behavior for every admitted fair request, including invalid source and the paired check of a transpilation. Defined behavior can include divergence. |
| `loaded` | Load exactly the bytes returned by that Cargo invocation with the original files, arguments, stdin, overlays and schedule. |
| `observedRuns` | Establish progress and equality of complete visible runs in both directions after adding private evidence. This includes child status, failures and divergence. |
| `services` | At every reachable call, including retries, check the selected executable, roots, adaptive reads, actual reply and resource index on the live and selected snapshots. An unavailable or interrupted call still needs an explanation under the service rules. |
| `emitted` | Require a normal independent Odin reading for the final launch, or for the exact receipt from standalone generation with the original settings and permitted collection paths. Valid output must preserve behavior. Deferred invalid output must be rejected by Odin. |

The last field deals with delivered files. `Claim.commands` separately
requires delivery on valid inputs, the paired diagnostic on invalid input,
and the build, run, vet and edit guarantees. Neither a missing result nor
a link failure can discharge those obligations.

The [observer](P3RevisionObserver.lean) is one proof witness for all
providers. It can insert a finite list of selection and analysis notes
at each physical step. It sees the request and prefix, with the private
marks and current vet report removed. It has no method for changing
the process, cache reply, child, published image, edit or printed report.
An irrevocable handoff (`.issue`) is now visible even if disk and stdout
stay unchanged. The reconstructed vet evidence must satisfy both
`Vetting.Replay.consistent` and `Vetting.Sound` for the actual display.
This certifies an explanation of observable behavior. It does not claim
that an optimized binary retains each private analyzer data structure.

**B9.3c scope.** The [worksheet](revision-bindings.lean.in) checks the
six open fields in isolation. `Required s` is relative to the external
meanings fixed above. The checkout does not contain a Lean implementation
of Rust or Odin. An arbitrary Lean record cannot certify its own fidelity
to those languages. Keep that interpretation fixed outside the proof when
integrating the statement. Quantifying over arbitrary specifications or
choosing a convenient one would change the claim. The current form above
includes the ordinary command requirement added in B9.3d.

### B9.3c validation

The local check matched 380 pinned inputs and audited 26,928 theorem
declarations and their dependencies across 710 Lean modules. All 97 tests
in the workbench, definition audit and assertion hygiene suites passed.
The separate worksheet elaborated with six `sorry` slots. No admitted
proof entered an audited import. This was a focused replay.

The binding checks rejected all 21 temporary changes. These included
a different crate root, missing source inputs, the wrong executable,
omitting the paired check, one-way trace inclusion, changed cache and
selection handling, omitting an irreversible handoff, feeding a printed
report back into its explanation, ignoring a retry index, reading a
different tree, switching the source semantics, and treating a link
failure or acceptance of invalid output as success.

## External interpretations

This section records the earlier B9.1 design. The current statement uses
the [service contracts](P3ExternalContracts.lean) and the six
[revision duties](P3RevisionLink.lean) above.

Fix the Rust semantics and the operating environment independently of
the Thor proof. The existing assumptions cover the external toolchains,
their dependencies, the platform, SDK and applicable foreign contracts.
Thor's own Rust, Odin helpers, build scripts and runtime remain in scope.

* `Rust.start` gives the independent meaning of a Rust build and request.
  It receives the kit, literal files, build arguments, attempt and input.
  `none` means undefined Rust semantics. Divergence can still have a defined
  start and infinitely many steps.
* `World` supplies the provisioned site, inherited operations, Odin service,
  Cargo and host. Cargo sees only the kit, file bytes and build arguments.
  The host reports the actual loaded bytes and state together. A missing
  image is observable even if the state would print a plausible result.
* `OdinLaw` states the external linking contract on the selected installed
  Odin, disk snapshot, command and resource limits. An actual response
  must survive the adapter. An ordinary linked host program must admit
  execution at accepted startup contexts, stay within its own Odin behavior
  and retain required choices. No native acceptance, product or agreement
  with Thor is assumed.

The [station](P3FinalStation.lean) now has a single construction from
`World` via `Boundary.installation`. The language reads the same native
operations as the selected Odin. The driver uses the actual loader state,
including the file tree, stdout, cache replies and process resumptions.
Child execution uses the host's application loader and transitions.

## B9.1 contact duties (superseded)

| Field of `Contact rust w` | Required fact |
| --- | --- |
| `built` | Cargo builds the literal reviewed UTF-8 files with the pinned release arguments on the baseline and every equipped platform. |
| `loaded` | For every admitted request on a fair schedule, the actual image is present and equals the product of that build byte for byte. |
| `defined` | The Rust meaning of those sources and flags is defined on the same request, including invalid Thor source. |
| `observed` | The Rust start and the actual loader state agree at every protocol observation and stay related under matching replies. |

The last duty uses a relation on private states. It preserves the disk,
stdout and current operation across arbitrary numbers of continuations.
It compares protocol points, so CPU instruction counts can differ. It
includes Thor's internal selection, cache and vet observations. Ordinary
Rust compilation alone cannot guarantee those observations. Their
correspondence belongs in the conclusion.

## B9.3b independent service contracts

The [revised plan](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof)
supersedes the two constant bindings proposed below. Fix one
[`Specification`](P3ExternalContracts.lean) independently of the Thor
revision. Its fields describe the installed equipment, inherited operations,
Cargo resolution, Rust source meaning and Odin reading. Each provider
must meet the same specification. The service contract has the shape

```lean
Under s goal = (Live s ∧ ∀ w, Laws s w → goal w)
```

`Live` adds three open duties. Exhibit a consistent provider, a defined
Rust package entry and an ordinary executable Odin request with an
accepted startup on the baseline. These go **outside** the implication.
They rule out empty domains. They cannot establish the lawfulness of
the actual toolchain or coverage of any particular Thor request.

This isolated worksheet shows the three new proof slots. The temporary
parameter stands for the independently documented specification. It
would be false to assert that every arbitrary specification is live.

```lean
import P3ExternalContracts
open Production.Standard.Final.Boundary.Contracts
section
variable (documented : Specification)
#check (show Live documented from {
  consistent := by sorry
  rust := by sorry
  odin := by sorry
})
end
```

| Service | Requirement |
| --- | --- |
| Cargo and Rust | The documented resolution of an executable crate requires a build artifact. Every defined execution of that unit at the same inputs requires loading that exact artifact, progress and the specified observable outcomes. |
| Platform | A successful load cannot substitute bytes. The [process relation](P3ExternalExecution.lean) records one coherent run with the delivered cache value, native response and child status. It retains changes to files or stdout even during otherwise private work. Explicit exit, failure and divergence differ. |
| Odin | Compare the independent and installed readings on identical tool bytes, flags, roots and disk. A specified request must get a transaction. Normal service requires a completed response, including a real product at the required path for an executable. An interrupted capture, launch failure, rejection and link failure are distinct. |
| Libraries and ABI | Both readings and the source interpretation use the same externally specified operations for the selected tool. Calls, layout, host effects and required choices must agree. Thor-owned helpers and argument adaptation remain compiler work. |

`Realizes` requires an execution, permits only specified outcomes and
retains required alternatives. The Rust contract observes displayed vet
results. It makes no promise that an optimizer preserves private analysis
steps. The [binding checks](contract-bindings.lean.in) check signatures,
dependencies and distinguishing cases without claiming any of the laws.

### Handoff to B9.3c

The formulas above are relative to fixed external meanings. A value of
`Specification` alone supplies no evidence that those meanings are the
documented ones. Do not quantify over arbitrary reference meanings or
let the proof choose them. Bind the selected toolchain rules independently,
then require the pinned bytes, scripts, dependencies and flags to resolve,
all admitted executions to be defined, and the actual Odin calls and
standalone files to fall under the applicable service rules. This includes
accounting for failures and resource limits. Derive the Thor protocol
observations, including selections, edits and private vet evidence, from
execution. Applying `Shipped` directly to arbitrary private labels on
`w` would be too strong. Prove the observation adapter separately.
Keep the original source, rejection and command obligations.

### B9.3b validation

The focused local check compiled 708 modules and checked 26,903 theorem
declarations and their dependencies. All 380 pinned inputs matched.
The workbench, definition audit and assertion hygiene suites passed 97
tests. The B9.2 draft still has 21 open proofs. No proof placeholder
entered the audited imports. The full Phase 3 replay was outside this check.

The binding checks rejected 13 temporary changes. These allowed missing
Cargo output, different loaded bytes, the wrong launch, missing progress,
an absent Odin transaction, no response to a normal request, abnormal
termination as rejection, a chosen provider, an empty specification,
different native operations, empty executions, a substituted cache reply
or a hidden file or stdout change.

## B9.2 statement and remaining binding

The superseded B9.2 statement at the independently fixed Rust and
host interpretations was

```lean
Boundary.OdinLaw w →
  Boundary.Contact rust w ∧ Shipped (Boundary.installation w)
```

The B9.2 declaration named
`reviewedRust : Boundary.Rust` and `reviewedWorld : Boundary.World` in
`Production.Standard.Final.Reviewed`. Its only explicit premise is the
existing external Odin linking contract. Building Thor, identifying the
loaded executable, interpreting the Rust and matching its observations
are all required conclusions. The same world supplies the six source
and eleven command duties, including ordinary build, run and vet.

**Binding gap for B9.3.** The checkout supplies the two interfaces.
It lacks independent definitions of those names for the real toolchain.
The B9.2 temporary signature check introduced
the names as local parameters solely to elaborate the unchanged declaration.
It exports no theorem. A universal claim about these parameters would be
false. A world with Cargo always returning `none` can satisfy `OdinLaw`
and fail `Contact.built`. Letting the proof pick a favorable world would
also miss the goal.

The revised plan above replaces this temporary signature. No assumed
Thor result or successful build may enter through the new contracts.
Replacing the 21 draft holes alone cannot establish the production
result. The release check remains closed.

### B9.2 validation

The focused Mac run checked all 380 pinned inputs, the original source
and command inventories, the two worksheets and the new statement. The
kernel dependency check covered 26,678 theorem declarations in 699
modules. The draft was checked separately with no object file. Lean
found exactly four correspondence, six source and eleven command holes.
The 97 selected Python tests passed. This was a focused check, with no
full Phase 3 replay.

All eight temporary variants failed. They assumed build success, assumed
the correspondence, accepted a caller-supplied installation, combined the
source proofs, combined the correspondence proofs, replaced the entire
proof, hid an extra premise or changed the Cargo service on one side.
Omitting the two test parameters also failed on both missing names.

## Checks

The [binding checks](environment-bindings.lean.in) run under
`python3 verification/phase3/check.py`. To print the draft holes without
adding assumptions or declarations to the checked modules, run

```sh
python3 -c 'from verification.phase3 import worksheet; print(worksheet.contact(draft=True))'
```

The Mac run verified 380 pinned inputs, recompiled 695 dependencies and
checked the new environment and two proof worksheets. The focused kernel
audit checked 26,678 theorem declarations and their dependencies across 698
modules. The workbench, definition audit and assertion hygiene suites
passed 96 tests. The full Phase 3 replay was outside this check.

Ten temporary, independently compiled changes failed the binding checks.
They removed platform support, changed Cargo flags, dropped the requested
executable, argv or Cargo sources, compared the loaded image to empty
bytes, omitted the Rust sources, observed another process, discarded
replies or erased child transitions.
These checks establish statement structure only.
