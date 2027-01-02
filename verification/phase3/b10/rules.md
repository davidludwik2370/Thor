# Minimum independent rules before C

[Counterexample and checked handoff](README.md) · [Trust boundary](../audit/trust.md) · [Step B tracker](../step-b-progress.md)

**Current boundary.** The [Odin review](#what-the-installed-odin-tool-determines)
shows what the same installation and service fix, and why a successful
receipt can still lose its executable meaning. The [call and exit rules](#rust-call-and-exit-rules)
connect independently parsed Rust to the execution judgment for a
finite fragment. The shipped program still falls outside that fragment.
The previous [artifact assessment](#artifact-assessment) explains why
physical evidence alone cannot close this gap. C remains on hold.

## Proposed shape

Define a predicate `Admissible e` on the [primitive imports](ProductionBinding.lean).
Its rules concern general installations, programs and machine operations.
They may inspect the files supplied to an operation. They must never import
the reviewed Thor revision, an observer, the source book, a desired compiler
answer, a production proof or the user's guarantee.

If the rules are strong enough, the proposed outer statement is

```lean
(∃ e, Admissible e) ∧
  ∀ e, Admissible e → ProductionStatement (Binding.documented e)
```

Require an independent consistency proof for the first conjunct. The
second must work for **all** interpretations satisfying the rules. It
still owes each recipe's existing liveness proofs. This makes neither
an empty class nor one convenient choice sufficient. It adds one
consistency duty if adopted. The current worksheet is unchanged in size.

Nonemptiness alone cannot establish that the intended tools belong to
this class. Before freezing a rule, identify the external operation that
justifies it and check that every behavior permitted by the agreed
toolchain contract remains possible. A rule forbidding a permitted
failure can be as misleading as a rule allowing arbitrary failures.

The intended external tools must meet these laws under the agreed
toolchain trust. Review each law as a precise statement of an already
trusted external operation. Flag any stronger premise before adopting
it. A predicate called “correct Rust” or a sample suite is insufficient.

## Cargo input assessment

[Manifest declarations](rules/CargoInputs.lean), [lockfile edges](rules/CargoLocked.lean)
and [configuration](rules/CargoSelection.lean) determine a plan from
file bytes, command, environment and target facts. The plan distinguishes
the package, library, executable and script. It retains the release
settings and feature requests. Direct dependency selection follows the
root's locked edges before filtering by target family. A matching version
elsewhere in the lockfile is insufficient.

[Package operations](rules/CargoOperations.lean) feed that plan into the
existing Rust interface. For a recognized plan, script typing and
expansion cannot fall back to the previous reader on failure.
`preparation` proves both directions. The preparation result is produced
exactly when the script typechecks and its machine is defined, terminates
on every path and gives the same expansion at every exit. `terminal`
extracts an actual normal exit, `unique` excludes alternative products
and `application` connects the selected root, input files, flags,
environment and application typing. The [directive rule](rules/CargoDirectives.lean)
uses the script's actual stdout. The [handoff check](rules/CargoReview.lean)
shows why the same obligations are necessary for the existing slots
at the baseline for each recipe if these operations are used.

**Scope.** This covers a grammar for the reviewed single-package layout,
numeric release requirements, registry lockfile v4, one configuration
layer, selected flag overrides, and a subset of script output. Unsupported
syntax gives no independent conclusion. It does not remove that source
from the production obligation. The base interpretation remains open for
other configurations. ABI facts, tool versions, SDK availability, registry
contents, transitive feature unification, artifact production, environment
setup, exact invocation details and script or application execution are
not established by the selection rule. The normalized flags express
semantic inputs, not the complete rustc command. No implementation of
`Operations` is assumed correct or installed in the production theorem.

**Checks.** The [revision controls](rules/CargoRevisionCases.lean) run
the four recipes against the 380 pinned files, varying macOS, Linux and
two Windows target descriptions locally. They alter the manifest,
configuration, profile and lockfile and remove actual entry files.
[Small controls](rules/CargoInputCases.lean) and [script tests](rules/CargoDirectiveCases.lean)
cover ambiguous edges, invalid versions, overrides and directive changes.
Offline Cargo 1.89.0 matched all 60 comparisons of direct name, version,
role, requirement, features and defaults across the four target descriptions.
Eight local flag comparisons included an empty override and the combination
of array-valued build flags with an environment value. Local package
builds with both default and explicit release profiles passed all four
recipe layouts, including a changed script value observed in both library
and executable. Wrong linker targets and nonzero script exits failed as
expected. These are tests on this Mac, not native runs on other hosts.

## Complete script assessment

The [grammar](rules/RustBuildSyntax.lean) checks the imports, recursive
helper, main body and end of input. It uses the statement rules below.
Only the [test](rules/RustRevisionScript.lean) supplies the reviewed
names, paths, option strings and syntax witness. A mismatch in any
part of the source leaves the judgment open.

* [Path rules](rules/RustPaths.lean) distinguish the spelling printed by
  the script from the workspace path used for a read. They handle
  parent components, final extensions, component ordering, duplicates,
  empty directories and reported walk errors. Lean proves the multiset
  of matches is preserved and their sorted order is independent of
  directory enumeration. The [walk pattern](rules/RustPathSyntax.lean)
  applies when no intervening code observes insertion order.
* [Stream operations](rules/RustBuildOps.lean) preserve each watch line
  before its read, the byte separators, environment order, sorted feature
  pairs and the queried tool's stdout. The external digest receives just
  the accumulated bytes. Missing data, a failed subprocess and interrupted
  writes have explicit failure results including output so far.
* [Machine connection](rules/RustBuildBoundary.lean) compares all
  terminal snapshots and success statuses in both directions. Given a
  typed script and this agreement, Lean proves that preparation requires
  defined, terminating execution on every path, at least one service
  choice, and the same successful expansion for every permitted choice.
  The converse holds too. One permitted failure rules out preparation.
  [The review](rules/RustBuildReview.lean) derives these obligations
  from the existing handoff for each recipe under the stated conditions.

**Limits.** The walk assumes a stable regular-file view with canonical
component names. Empty directories and errors are host inputs. Aliases,
links, concurrent changes and non-Unicode environment values are outside
the fragment. Its successful computation gives no evidence of standard
name resolution, library availability, termination of an external process
or the correctness of a supplied digest. The permitted services and the
machine agreement are unproved. No production assumption changed.

**Checks.** The [path controls](rules/RustPathCases.lean) and
[stream controls](rules/RustBuildCases.lean) include reordered inputs,
missing and unreadable files, output truncation, non-ASCII environment
values, stale names and wrong arguments. The pinned control changes the
recursion, ordering, delimiters, query and formatting. The current watch
check compares the complete ordered path list with an independent selection
from the reviewed files. It exercises nested paths, extra data and ignored
extensions. The crate check compares module paths separately from embedded
files so a stale total cannot stand in for the file inventory.

In the earlier comparison, a local executable
compiled from the actual unmodified script matched the model on all
303 selected paths from the 380-file snapshot. Each comparison used the
model's 6,546,736 input bytes with the standard library digest and checked
all stdout bytes, including the final directive. The four environments
varied target settings on the Mac. File paths and tools were native to
that Mac throughout.

**Why application rules are still needed.** The review constructs an
alternate application checker that refuses more than one compiler
argument. It preserves every script preparation, every script observation
rule and, if satisfied before, the earlier arbitrary-depth entry rule.
Lean proves it cannot meet the handoff when the offline package plan
is selected. This is a counterexample to the combined rules' sufficiency,
not an observed compiler failure.

## Application input assessment

[Argument decoding](rules/RustCrateInputs.lean) reconstructs the normalized
Cargo request, preserving option order and the mapping from dependency
names to artifact paths. It keeps both crate roots, all original and
generated files, and the script-adjusted environment. Lean checks that
decoding round-trips and that the resulting request retains these inputs.
The [dispatch lemma](rules/RustCrateDispatch.lean) starts with an opened
workspace on a supported host, successful script preparation and a decoded
request. Resolution then returns exactly this crate if the independent
Rust typechecker accepts it, and fails if it rejects it. None of those
starting conditions is assumed for Thor in the production statement.

The [reader](rules/RustModuleItems.lean) records lexical candidates for
out-of-line modules and literal file inclusions. The [graph](rules/RustModuleGraph.lean)
keeps a logical module path separate from the physical filename and
search directory. A repeated path along one branch stops the traversal.
Siblings may name the same file. The number of files bounds the depth
of any acyclic path. Missing, ambiguous and unsupported inputs give no
conclusion. This pass cannot decide which items are active after
configuration and macro expansion, validate library artifacts or
establish Rust typing. In particular, the file list alone cannot justify
discarding the other bytes supplied to the compiler.

[Small controls](rules/RustModuleCases.lean) exercise nested paths,
overrides, aliasing, cycles, comments, strings, embeddings, order and
duplicate dependency names. The [pinned control](rules/RustCrateRevision.lean)
also changes a generated file, a dependency path, flags and the binary's
module file. A local locked offline Cargo release check gave the same
sorted paths and external names as the Lean request for both crates.

| Crate | Rust files | Embedded files | External names |
| --- | ---: | ---: | ---: |
| `thor_compiler` | 292 | 6 | 14 |
| `thor_rust` | 2 | 0 | 15 |

The binary also names the local library. The 29 occurrences therefore
refer to 15 distinct names. The comparison used rustc dependency files
and Cargo's actual external names. It did not compare full command lines,
prove artifact contents or run another host.

## Rust static assessment

[Source](rules/RustStaticSource.lean) checks the complete bytes, including
joint punctuation, before selecting active function declarations.
[Typing](rules/RustStaticTypes.lean) collects signatures before checking
bodies. This permits recursion and forward calls and checks unused active
functions. It tracks public module paths, the type of a tail expression,
discarded values, explicit returns and the argument of `std::process::exit`.
The fragment covers zero-argument functions with unit, Boolean and explicit
32-bit integer values, feature conditions and selected codegen flags.

[Linking](rules/RustStaticLink.lean) recomputes library declarations from
source. A catalog supplies the originating root, options and identity
for each referenced, closed library. The same source graph with an
unrelated catalog entry added gives the same result. A missing or
ambiguous origin yields no conclusion. Artifact provenance and the
actual installation's support for these settings remain separate.
The catalog cannot supply a successful typecheck or an expected answer.

[Static.Rule](rules/RustStaticBoundary.lean) distinguishes a derived
program, a definite error and a gap. A positive case requires a body
whose fixed projection recovers the independently resolved program.
For an error the application checker must reject. When the derivation
is missing the original obligation remains. The rule is consistent
in isolation. It implies the matching Cargo resolution for an opened,
successfully prepared and decoded request. It does not imply a step of
execution. [Lean checks](rules/RustStaticReview.lean) that even a machine
with no instructions can meet this static rule. It also proves that the
actual previous countermodels that rejected nested paths or multiple
arguments violate it, independently of the catalog.

**Coverage condition.** [Restrict](rules/RustBuildReview.lean) just the
multi-option applications to the ones with positive derivations. This
keeps the earlier script, path and [static rules](rules/RustStaticCoverage.lean).
If this interpretation meets the handoff, each selected recipe must
resolve the actual crate to a positive derivation. In particular,
[requiredSyntax](rules/RustStaticEntry.lean) proves the pinned entry bytes
must admit the declaration grammar. Adding generated files cannot replace
those bytes. This is a necessary condition for the proposed family of
rules. It does not imply that every sound approach must parse Rust itself.

**Observed limit.** The [pinned control](rules/RustStaticRequests.lean)
requires the entry to exist and checks that the current grammar gives
no judgment. In `rust/src/main.rs`, the first `use` after `mod help;`
already exceeds it. The broader local scan found no complete module in
this grammar among 292 library and two binary files. The 300 matched
paths measure input discovery only. The production application passed
the offline Cargo check.

[Regression cases](rules/RustStaticCases.lean) include the changed type
of a referenced function, inactive and unused bodies, shadowing, broken
module paths, malformed options and stale origins. A small package
goes through manifest planning, request decoding and a library call.
The 112 independent local rustc comparisons matched, with 60 accepted
and 52 rejected. They cover 45 edition and option combinations, 24
return checks, 12 feature selections, 12 module paths, 10 library
cases and nine entry or recursion cases. They test the fragment only.

## Rust branch assessment

[Statement rules](rules/RustPrefix.lean) match tokens against the bytes
at a supplied live statement boundary. They check both arms, evaluate
the selected arm, restore block scope, append lines to stdout and keep
the exact unconsumed suffix. The syntax witness supplies no values or
branch decisions. The grammar covers plain ASCII literals, immutable
string bindings, environment comparisons, conditional values, simple
blocks and captures in `println!`. Failure to match gives no judgment.

[Machine composition](rules/RustSegmentMachine.lean) proves that a finite
sequence of forced, legal steps preserves the build criterion in both
directions. The suffix still owes defined behavior, termination on every
path and the same product at every exit. Applying this to a script
requires separate evidence for elaboration, the live source position,
binding of standard names, the supplied environment, successful writes
and agreement of the actual machine with the continuation. In particular,
`Front` checks a path to a supplied register state and its visible files
and stdout. It cannot establish how those registers encode locals or
the remaining source. No such evidence is assumed in the handoff.

[Scope tests](rules/RustPrefixCases.lean) cover shadowing, missing captures,
unselected arms, comments and token boundaries. [Machine tests](rules/RustMachineCases.lean)
exclude a competing fault and a nonterminating continuation, and require
exit zero and the requested product. The [pinned control](rules/RustScriptCases.lean)
locates the body by text in the test only. It checks four target
descriptions, rejects a stale witness even on an unselected branch,
and observes a changed linker argument with the updated syntax.
On the Mac, rustc 1.89.0 matched all 16 runs of the extracted statements
followed by a marker, varying environment, optimization and source.
Three missing-name variants failed as expected. These runs exercise
the statements alone.

## Result and revised minimum sequence

[Lean constructs a model](rules/CargoModel.lean) of the fragment laws.
The [boundary checks](rules/CargoBoundaryCases.lean) establish three facts.

1. `notFlat` rules out the earlier interpretation that refuses every
   nested Rust entry. `anyRoot` in the [interface](rules/CargoBinding.lean)
   leaves the depth unrestricted and preserves the selected root.
2. `pilotInsufficient` uses the *same* model that satisfies these rules.
   It can leave nonempty configuration undefined. The pinned
   [Cargo configuration](../../../.cargo/config.toml) has content, so
   this model cannot deliver the reviewed binary. There is no cutoff on
   the number of files. This is a missing formal case, not an observed
   Cargo failure or a claim that the configuration is invalid.
3. `moreRustNeeded` disproves the proposed outer statement when its
   Rust condition is just this fragment, even with **any** additional
   independent condition on deployment and Odin. It takes a candidate
   from the nonempty clause and replaces only Rust. An empty class
   cannot pass either.

The next work should follow dependencies rather than the number of
passing examples. The following are necessary areas, not a claim that
their union is already sufficient.

| Order | Minimum independent rule | What would distinguish it from an incomplete rule |
| --- | --- | --- |
| 1. Cargo inputs | Resolve the actual recipe, target predicates, configuration precedence, package and binary names, library, lockfile, features and dependency declarations. Preserve the original bytes and paths. | An irrelevant setting must leave flags alone. An applicable setting must change them. Changing an unrelated file must leave the selection alone. Check the three selected targets and all four recipes. |
| 2. Rust execution | Cover script and application syntax that affects observations. Compose calls, branching, iteration, library contracts, exits, faults and cleanup. Interpret file, environment and process effects. Derive Cargo directives from actual script output. | Changing a printed setting must change the expansion. Allowing a typed program to return another status, silently omit an effect or hide an undefined operation must fail. |
| 3. Odin and deployment | Tie the supplied tool, SDK, resource limits and reads to independent typing, execution, linking and reporting rules. Preserve arbitrary user Odin. Reuse unchanged code only with equal bindings, representation, context and effects. | For one dependency and a renamed, modified [example](../fixtures/quad.odin), distinguish a failed read, negative lookup, diagnostic, link failure and changed value. Check and build must share the typed unit. |
| 4. Audit | For every [obligation](../audit/obligations.json) identify a rule or prove independence from the unspecified result. Require consistency and the implication for every admissible interpretation. | A countermodel that leaves the admitted input set unchanged but can suppress a required observation keeps B open. Recheck the existing 29 slots and the user guarantee with identical meanings. |

**Do not assume the selected workspace builds.** [Build script](../../../rust/build.rs)
termination, the actual expansion, [driver](../../../rust/src/main.rs)
behavior, the generated files and their correctness all stay on Thor's
side of the proof. An isolated Odin example cannot remove the Rust obstruction.
Adding an exception for one path or assuming a particular script result
would invalidate the independence test.

### Smallest next decisions before C

Work backwards from a result the existing obligations demand. Keep a
primitive abstract wherever varying it cannot change that result. For
each remaining operation specify its inputs, the ordinary result, legal
alternatives and observable failure. Prove against all allowed choices.
Avoid expanding each library's implementation or writing an interpreter
for syntax never needed by the obligations.

1. **Cargo and the script.** The complete script now has a restricted
   source rule. Use the selected package, artifacts and installation
   to establish when the imports have their standard meanings and
   which external services can respond. Keep actual typing, termination,
   correspondence and the computed expansion on the proof side.
2. **The Rust application.** Start from the decoded request. Define
   how active syntax, imports and library identities determine a typed
   body or a diagnostic. Changing only the spelling of equivalent, valid
   inputs must preserve typing when the spelling is unobservable.
   Changing a binding used by the body can matter.
   Test the [nested path](HandoffCases.lean) and [multiple argument](rules/RustBuildReview.lean)
   counterexamples. Keep successful typing of the actual application
   as a proof obligation. Then give the body local call, return, cleanup
   and machine rules with external effects, errors and required choices.
3. **Deployment and Odin.** Require the same installed bytes, ABI and
   collection bindings on both sides. For unchanged user code, quantify
   over its common meaning, with equality of context and effects still
   owed. For changed or generated code, require independent typing,
   evaluation and reporting rules. Never treat an unsupported user
   construct as an excluded invocation. A renamed input with a changed
   dependency must follow that dependency through checking and linking.
4. **Stop test.** For each open external choice, vary just that choice
   while retaining all other rules. If this can erase a required result,
   identify the missing general law. Otherwise carry the choice universally
   to C. Check nonemptiness, inclusion of intended tools, the exact
   obligations and the implication to the original guarantee. Keep the
   release guard closed until the actual production proofs also pass.

### Minimum static contract

Start with one independent relation on the actual input bytes, SDK,
target, edition, artifact identities and options. Allow three cases.

| Evidence from the independent rules | Required behavior of the external checker |
| --- | --- |
| A derivation assigning a body and bindings to a complete crate | Accept it with those bindings and that body up to representation. |
| A derivation of a static error | Reject it. Keep the distinction between a diagnostic and an unavailable tool. |
| Neither | No conclusion. This is a gap if a production proof needs that decision. |

A positive derivation has to justify active syntax, macro results,
resolved declarations, types and obligations of the bodies, including
unused bodies subject to checking. A library name alone cannot establish
the identity or contract of a linked artifact. Permit a common environment
to support many crates. Require agreement on the declarations actually
read when reusing evidence for an unchanged part.

The [checked assessment](#rust-static-assessment) exercises equivalent
entry descriptions, multiple switches and a changed dependency. A
derivation for the actual compiler would remain a C obligation once
rules exist from which to derive it. The current fragment cannot
supply those rules.

### Cost and alternatives after the static assessment

**Do not keep adding one syntax form at a time.** The 294 observed Rust
files contain about 142,000 physical lines. A text scan found import
syntax in 279 files, macro calls in 278, implementation blocks in 239
and derive attributes in 114. These overlapping counts are scope
indicators, not a parse or a count of active items. The first unsupported
import is a symptom of the scope. Full source-based coverage would
require expansion, binding, generic inference, trait selection, borrow
checking and external libraries, including obligations in unused code.
A separate Rust frontend looks like hundreds of hours or more, before
machine execution, installation and Odin. This is an order-of-magnitude
planning judgment with high uncertainty.

## Artifact assessment

**Decision.** Keep artifacts as optional inputs for finding proofs.
Do not use a binary, log or printed intermediate program to define the
source judgment. The [existing toolchain laws](../P3ExternalContracts.lean)
require a build for an independently accepted crate. When an execution
is defined, they require the built image to realize its behavior. Neither
law implies its premise from an observed build or run.

### What independent checking can establish

[Evidence](rules/ArtifactCertificate.lean) pairs an exact record of the
job with either a resolved program or a specific static error. The key
includes the original workspace, recipe arguments, tool and SDK bytes,
target, environments, actual crate files, options and dependency origins.
The checker compares the key against separately supplied inputs and
recomputes the static derivation. A missing decision can never validate
an error. It does not parse rustc output. Dependency origins still need
independent justification. This check says nothing about the contents of
an actual linked library or loaded image.

* `exactCheck` characterizes acceptance in both directions. `scope`
  proves an artifact can pass exactly where the independent rules
  give a decision. This result concerns this checker.
* `useEvidence` connects a checked result to the existing Rust resolver
  under the proposed typing rule and an independently prepared crate.
  Neither premise is supplied by the artifact. Both remain outside
  the production worksheet.
* [24 controls](rules/ArtifactCases.lean) include a stale library body,
  the same stale result with an updated key, a missing callee, duplicate
  origins and changed settings. In local mutation checks seven incorrect
  checkers each failed at least one control.

A local two-crate test changed only the body of a library function from
`3i32` to `4i32`. On rustc 1.89.0 both executables changed exit status
from 3 to 4. At optimization level 0 the caller's printed MIR stayed
byte-identical. At level 3 the caller contained the changed constant.
The library listing changed at both levels. Returning a Boolean instead
failed with E0308 in both. This illustrates why callers alone are
insufficient even when one particular build exposes a dependency.

### What a complete build record leaves open

1. [Static gap](rules/ArtifactScope.lean). Given an accepted multi-option
   job outside the independent grammar and a conforming provider,
   `staticGap` preserves the same image, all six provider laws and the
   static pilot. An alternative interpretation can still refuse the job.
2. [Dynamic gap](rules/ArtifactExecution.lean). Even grant the original
   typing decisions. Recover the identical original body by projection,
   preserve every build-script preparation and resolution, and withhold
   instructions just where the dynamic pilot gives no decision.
   The missing first step violates `Machine.Defined`. All other
   application executions are unchanged.
3. [Production consequence](rules/ArtifactDelivery.lean).
   `physicalEvidence` applies to any observations of a physical provider
   for each recipe, including its identity. Given such witnesses it
   preserves them and their laws. The alternative still meets the pilot
   rules whenever the original does. Yet no observer can meet all the
   production duties. The ordinary build clause supplies a real request
   and the definition duty requires execution of the pinned entry. The
   file test `outside` is a premise here, checked separately by a local
   Lean control on this revision. `dynamicLive` separately preserves
   liveness given a retained baseline witness. No provider, witness or
   compiler success is assumed to exist unconditionally.

This is a result about the strength of the formal laws. It makes no
claim that the actual compiler stops at its first instruction. Evidence
that *proves* an independent source-to-execution relation is outside
the physical-only class above.

### Minimum remaining work under the same assumptions

1. Find or define an independently justified relation from Rust inputs to
   typed bodies and from those bodies to machine effects. Keep proof
   search outside Lean when possible. A producer may suggest bindings,
   types, calls and library summaries. The checker must establish their
   validity, including active source and dependency selection, without
   asking whether the desired Thor result was achieved.
2. Before investing in broad syntax coverage, require a candidate relation
   to rule out both counterexamples on the two-crate test. Check a changed
   callee, a changed type, no first instruction, a wrong effect and an
   omitted reachable failure. A correct final exit on one run does not
   establish definedness, required alternatives or divergence. A checker
   using the current fragment still has the [production coverage
   obligation](rules/RustStaticEntry.lean).
3. Apply the same independence test to deployment and Odin. A fixed Rust
   revision still has four recipes and multiple supported installations.
   Arbitrary Odin jobs depend on the user's source, collections and native
   declarations. The existing two-way Odin service law compares replies
   against a reading whose meaning still needs independent rules.

**Cost.** This assessment gives no basis for reducing the earlier
source-semantics estimate. A proof-producing export could reduce the
cost of finding individual proofs in C. It cannot, by itself, close
B10.2 or B10.3. Do not start a full frontend or assume a stronger
compiler contract on the strength of this assessment.

## Rust call and exit rules

**Independent source rule.** [Returns](rules/RustCalls.lean) selects
a unique typed body by its resolved name. A call delivers a value or
exits the process. Discard applies only to values. An exit in a callee
propagates through every enclosing caller. In a resolved
`std::process::exit(f())` wrapper, `forwarding` gives both possible
origins of a portable status. An ordinary return from main gives zero.
The fragment interprets explicit exit codes 0–255 only. It makes no
judgment on recursive cycles, stack exhaustion or external effects.

`sound`, `complete` and `unique` prove that replay agrees exactly with
finite derivations when given sufficient depth. Running out of depth
has no negative meaning. [Tests](rules/RustCallCases.lean) include
an unbounded proof that a direct self-call cannot derive a finite exit.
Canonical nonnegative i32 literals now use a bounded digit fold so the
kernel can reduce a complete source example without native evaluation.

**Connection to the existing operations.** [Transport](rules/RustEffectTransport.lean)
compares two source machine representations in both directions at
related states. It checks snapshots, every transition, and required
choices on entire paths. It transports definedness and both possible
and required observations, including an infinite path. The relation
compares individual abstract steps. It is a sufficient proof technique,
not a requirement that a physical executable take the same steps.
[Controls](rules/RustEffectCases.lean) distinguish missing faults, dead
ends, undefined alternatives and a dropped requirement on silent divergence.

[Execution](rules/RustEffectBinding.lean) uses the start of the body
that actually typechecked. [The call law](rules/RustCallEffects.lean)
uses a single abstract exit transition for these pure finite bodies.
`certified` derives resolution and the exact visible status from a checked
static receipt, a successful replay and independently justified preparation
under this proposed law. A separate witness establishes consistency for
this fragment. It cannot run scripts. No pilot rule is an assumption of
the production theorem.

**Remaining limit.** The [kernel example](rules/RustCallBindingCases.lean)
checks an exit of 3 from literal Rust and excludes the old missing-step
model for that job. A separate executable check recognizes the source
span of the pinned main. It establishes neither the identity of
`entry` in that crate nor its behavior. [The coverage check](rules/RustCallReview.lean)
retains both the original pilot and these new rules while withholding
steps from other crates. The pinned root still has no complete declaration
derivation. Given that independently tested file condition, Lean shows
the revised interpretation cannot discharge the production obligations.

The local checks included 46 native cases at optimization levels 0 and 3,
seven deliberately changed checkers, and a rerun of the static matrix.
Next require rules for the real callee's effects and all reachable
alternatives. Establish source binding before applying a wrapper rule.
Do not infer either from a matching text span or a successful binary.

## What the installed Odin tool determines

**Result.** A fixed physical installation and its entire observed
service constrain much of the Odin meaning. They still allow a build
product to lose its executable classification. The following checks
use the existing laws unchanged.

* [Installation](rules/OdinInstallation.lean). For any two readings
  served by the same provider, a successful inventory lookup in one
  has a corresponding lookup in the other with identical image,
  collection membership, profile support for that tool and resource
  predicates. The native operations agree at selected tools. This
  follows from the installation and inherited-operation laws. It does
  not reconstruct a manifest from a binary or justify a tool's ABI.
* [Observations](rules/OdinObservations.lean). For the same selected
  tool, command, roots, cwd and dependency snapshot, the readings agree
  on whether there is a request, rejection or acceptance, the public
  interface, accepted contexts, possible and required observations on
  those contexts, and host effects. They give the same service class
  at every actual allowance. For a normal response they agree on
  failure, success without a file or the reported file path. This
  uses the provider's semantic check, which contains more information
  than an exit code or a recorded invocation.
* [Separation](rules/OdinProduct.lean). Reclassify chosen executable
  products as ordinary files at the same paths. Retain the checked code
  and replay the original reader on the same disk for reports. This
  preserves dependency reads' results, including missing replies, with
  no hypothesis about report uniformity. The countermodel makes no
  assertion about a real tool performing these extra reads.
* [Effect on the statement](rules/OdinDelivery.lean). An ordinary
  file requires a clean return and matching path. An executable also
  requires progress and execution correspondence for the returned
  bytes. Every provider satisfying all six laws still satisfies them
  after the reclassification. With all jobs selected, the required
  executable witness becomes impossible, so no observer can meet the
  29 duties. Separately, choosing only jobs outside the baseline tool
  preserves an existing live witness. The blanket countermodel itself
  fails liveness. Neither result assumes a witness.

### Minimum product rule

For a successful build with a reported file, just one more distinction
suffices to recover the output constructor. The [candidate
rule](rules/OdinMode.lean) reads that distinction from Odin's arguments
before looking at any Thor result. It recognizes ordinary executable
and object builds with a small set of flags. It allows link failure.
Unknown options, repeated mode flags and other verbs give no judgment.

Lean proves that equal completed receipts for accepted jobs satisfying
this rule force equal output constructors. A successful executable
receipt recovers the existing linked-image obligation on the exact
returned bytes. The rule excludes relabeling such an executable.
It cannot prove a job was checked, that it succeeds or that its
behavior agrees with Thor. The rule stays outside the production
assumptions. The [controls](rules/OdinModeCases.lean) cover flag
placement, ambiguous commands, unsupported modes, receipt classes,
interruptions, missing replies and unchanged unselected jobs.

Local Odin dev-2026-10 (8169255b9) passed 58 checks including executable
launches and object inspection, static errors and missing collections.
The checked, assertion-disabled and optimized unchecked builds used
the same quad input. The optimized build used `-o:speed` only on build
commands. The default object build produced 17 files in the checked
configuration and one in the optimized configuration on this Mac.
The model observes at most one product receipt. It cannot establish
a complete inventory of side files from that receipt. No assumption
about the count, extension or unique filename should enter the rule.

### Consequence for the roadmap

The [artifact assessment](#artifact-assessment) and the Odin test
complete the low-cost assessment. B10.2 and B10.3 stay open under
the strict criterion. Avoid a separate rule for each example or each
observed artifact. Reuse the installation and observation results to
carry irrelevant choices universally. The smallest remaining independent
specification needs the following general operations.

1. Establish input selection and dependency identity from the actual
   tool, package, environment and target. Preserve missing dependencies
   and finite resource failures. Installation equality handles agreement
   once a provider is fixed. It does not establish availability.
2. Give independent static and execution judgments for all reachable
   Rust build inputs, including the complete active crate subject to
   typing. A proposed checker must derive the judgments from those
   inputs or validate evidence against rules that do. Reject test
   variants with a changed dependency, missing step or lost alternative.
3. Derive the Odin check, effects, reports and link classification for
   generated code and its dependencies. Share unchanged user operations
   only after establishing equal resolution, representation and context.
   Use the product test above to detect loss of the execution obligation.
4. Before C, test consistency and inclusion of the intended tools,
   then recheck the implication with those general rules. Universal
   parameters whose variation cannot affect the guarantee can stay
   abstract. The current 29 slots alone do not meet strict B.

There is no reliable completion ETA for this scope. The [Rust source
estimate](#cost-and-alternatives-after-the-static-assessment) concerns
only the independent frontend. No compiler change, new premise, or
release authorization follows from these checks.

## What the path pilot tests

* [Selection](rules/CargoFragment.lean) reads one canonical manifest and
  its declared root from a unique file map. It checks a relative path,
  the requested binary, the edition and a small Rust token grammar. No
  judgment is made about other syntax. In particular, a missing rule
  differs from a recognized invalid body.
* [Interface](rules/CargoBinding.lean) checks a deployment-shaped package
  with a lockfile, empty configuration and empty build script. The entry
  may be nested. The rules use the existing preparation, static
  acceptance and execution functions. A normal return has one visible
  exit with status zero, no output and no change to the initial visible
  files. The initial view itself still belongs to the deployment rules.
* [Controls](rules/CargoCases.lean) exercise path depth, exact file
  lookup, edition and lexical boundaries. Cargo 1.89.0 also rejected
  names starting with a digit or a hyphen and the reserved target names
  `build`, `deps`, `examples` and `incremental`. The fragment excludes
  those names. It does not specify arbitrary TOML, aliases, file-system
  limits or platform-specific normalization.

## Calibration and estimate

I checked the sample choices locally using Cargo and rustc 1.89.0.
A package with a declared binary and an empty main function checked
at `main.rs`, `pkg/src/main.rs` and `another/directory/here/main.rs`.
A missing file, a malformed entry and the wrong target name failed.
Odin dev-2026-10 (8169255b9) accepted the original, renamed and
arithmetic-adjusted quad examples. All three ran in both checked and
optimized unchecked configurations. The wrong argument type and missing
collection were rejected. These are observations of these tool versions,
not proof of the proposed rules.

The pilot took about **19 active minutes**, including a local dependency
rebuild. All 38 Lean controls, the resolver examples and the consistency
and separation proofs passed. Seven native Cargo build controls agreed
with the pilot. Offline Cargo metadata agreed on the library, binary,
build script and direct dependency declarations (16 normal, one build)
between the checkout and the 380 pinned files. Metadata agreement
does not establish compilation or behavior.

The configuration and target-selection assessment took about 18 active
minutes including the local dependency build. The branch assessment reused
that build. The path and complete script assessment took about 17 active
minutes with a fresh local dependency build. The application input review
reused it. The static review took about 19 active minutes, including
the dependency build and controls. The artifact assessment
reused the same dependency build.
The full handoff ETA remains open. No new premise has been added.
