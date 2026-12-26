# Trusting tool interfaces without trusting Thor

[Step B](../step-b-progress.md) · [Fixed guarantee](../audit/UserGuarantee.lean) · [Current assumptions](../audit/trust.md)

**Assessment complete.** [Recommendation and open obligations](#5-step-b-reassessment) · [Rust trial](#2-rust-extraction-on-the-mac) · [Odin proposal](#4-minimum-odin-contract)

## 1. Trust boundary

The question is whether the proof can start from the operations performed
by the shipped program. It must still prove that those operations implement
Thor. The following is a proposal for review. It changes no production
assumption, source file, claim, proof slot or release gate.

**Freeze external facts first.** An installation describes available tools,
dependencies, settings, resources and supported platform combinations.
It cannot inspect the user's program to decide whether an invocation is
admitted. Keep [the domain](../P3Scope.lean), all four [recipes](../P3Deployment.lean),
the [live witnesses](../P3ExternalContracts.lean), one common observer and
[all command obligations](../b10/ProofHandoff.lean). A local extraction is
evidence about that configuration only.

| Interface | May trust, with a versioned contract | Thor still owes |
| --- | --- | --- |
| Installation, OS and libraries | Loader identity, primitive process, storage, stream and synchronization operations, library contracts on defined inputs. Include errors, partial effects, resource limits and permitted schedules. | Actual file and tool selection, preconditions, retries, cancellation, worker coordination, cache validity and the disk state at exit. |
| Cargo and rustc | Faithful package resolution, macro expansion, typing, target layout and code generation for supplied inputs. | The selected revision, script logic and emitted directives, package and feature selection, eligibility and buildability for each recipe and supported kit. Never assume that building Thor succeeds. |
| Structured extraction **(additional trust)** | A named, versioned reader faithfully represents compiled items and their dependencies from the same job. It preserves control flow, primitive operations, types, drops, errors, observable effects, divergence and required choices. Reject missing items or report them as gaps. | Match the export to the complete build including dependency bodies, flags, configuration, target, generated inputs, build script and library versions. Prove all relevant starts are defined and that the actual bodies, including unsafe and concurrent code, meet their specifications. |
| Odin and SDK | General judgments on actual Odin syntax, imports, types, checking, execution, effects, linking and reporting. | The Thor parser written in Odin, runtime helpers, source and option selection, well-formed output, preservation, diagnostics and results. No assumption that Odin accepts the emitted program. |
| Proof checking | Lean kernel and the reviewed foundation. | No untracked axiom, invented implementation for an omitted body, or verdict supplied by a compiler log. Keep the [independent implication](ProofHandoff.lean). |

**Admission criterion.** A trusted operation may describe what an arbitrary
program does, including failure. It cannot assert what Thor is supposed
to do. If changing a multiplier in the emitter, deleting a cleanup, or
reversing a vet verdict makes the external premise false just because
the answer is wrong, that premise is circular. On a changed revision,
regenerate the description and leave the bad behavior visible to the proof.

**What must be fixed before C.** A usable export includes the interpretation
of its operations. Raw text, a hash or a table of successful invocations
does not supply that interpretation. The approved interpretation must
be fixed independently of the proof, justify the intended tools and
admit actual executions. Coverage cannot depend on extraction success.
If a tool only accepts a fragment, the uncovered part needs independent
rules or another faithful representation. No unconstrained parameter
named “the real compiler” solves this problem.

## 2. Rust extraction on the Mac

The [production input review](../../part_c/review.json) pins 380 inputs.
I tested copies of those bytes under macOS arm64. The offline locked
release build with stable rustc 1.89.0 produced a working
`thor-rust version` command (0.41.12). This is a control for the inputs. The
[extraction toolchain](https://github.com/pereq-dev/hax/releases/tag/cargo-hax-v0.5.1)
used different options and a different compiler. Its results cannot
automatically be substituted for that release.

| Trial | Observed result |
| --- | --- |
| Whole library, `cargo hax -C --locked --lib ';' into lean` | The driver received SIGKILL. The cause is unknown. No complete export. |
| Isolated Rust modules, same bodies | Charon exported four. Aeneas translated the driver, delivery and dispatch tables. It reported errors on the scalar parser. |
| All three tables selected together in the unmodified library, release profile | Lean checked six selected function definitions. Five used an opaque string comparison. The score function did not. |
| Additional checks on that export | Modelling string equality by byte sequence equality left only `propext`, `Classical.choice` and `Quot.sound` in the dependencies reported for those six definitions and the score theorem. |
| Negative control | An isolated copy changed the score for equal types and untyped input from 2 to 3. Its new export elaborated. The same theorem failed at `true true`. |

The [score check](probes/Score.lean.in) is universal over both input flags
and the supplied callback in this extracted model. It compares the
monadic results, without claiming an observable call count or a
theorem about the Rust reader. The [byte comparison](probes/StrEq.lean.in)
is a candidate model. A separate law must justify that representation
for defined Rust strings. Checking dependencies alone cannot prove it.
All three small tables were already generated from Lean. Success here
says little about the cost of a complete frontend.

### Reproducing the selected export

Use an isolated target directory and the reviewed inputs. This trial used
cargo-hax 0.5.1, its Charon nightly-2026.12.03 (0.1.333),
rustc nightly-2026-11-25, Aeneas build-cfd79c8 and the matching
Aeneas Lean library on Lean 4.36.0. From `rust/`, with the tool paths
and a fresh absolute output directory supplied by the caller, run

```sh
"$CH" cargo --preset=aeneas --sysroot default --dest-file "$OUT/incli.llbc" \
  --start-from crate::cli::driver --start-from crate::project::delivery_plan \
  --start-from crate::semantics::dispatch_policy -- --locked --offline --lib --release -j 2
cd "$OUT"
"$AE" -backend lean -dest . incli.llbc
```

With the matching library on `LEAN_PATH`, run
`lean -DwarningAsError=true Incli.lean`. Append the score check in a
copy. Use `#print axioms` on `thor_compiler.` followed by each of
`cli.driver.{route,takes_value,query}`, `project.delivery_plan.{verb,needs_output}`
and `semantics.dispatch_policy.scalar`. Repeat with the sole
`axiom Str.Insts.CoreCmpPartialEqStr.eq` replaced in the copy by the
candidate model. Keep the raw version as a control. For an isolated
control, load the file as a Rust module named `subject` via `#[path]`,
use `charon rustc --preset=aeneas --sysroot default --dest-file mutant.llbc -- --edition=2021 --crate-type lib mutant.rs`,
then use the same backend and change only the theorem's namespace
prefix to `mutant.subject`.

## 3. Classifying the blockers

The two additional in-crate roots use the command above with a single
`--start-from` for each run and a fresh output name. Independent roots
avoid letting one failed dependency obscure another.

| Observation | Smallest reasonable treatment |
| --- | --- |
| The five table functions use `core::cmp::PartialEq` for strings. | Low cost. Give this operation a general byte comparison rule with a validity precondition. Preserve the representation invariant at every use. |
| [Vet flag classification](../../../rust/src/memory_verdict.rs#L324), `crate::memory_verdict::covered_flag`. Charon produced structured output. Aeneas stopped during type translation at `core/src/str/pattern.rs:103`. | A rule about literal prefix testing is plausible. First demonstrate that this version can import the required *type* or use an independent lowering of that library primitive. A rule assigning the classifier's answer would hide Thor logic. |
| [Scalar parser](../../../rust/src/scalar.rs#L44), `crate::project::scalar`. The isolated translation reported loop exits, nested borrowing, lifetime constraints, an array constant and internal errors. The `-loops-to-rec` retry still failed. | These touch program logic. A contract for an external library cannot discharge them. A faithful lower-level representation, extractor changes or source refactoring with renewed review would be needed. |
| Whole library stopped before a complete export. | Treat resource use separately. Splitting roots may help, provided every reachable dependency is represented once with consistent identities. Splitting cannot fix unsupported constructs. |
| The release and extraction builds are different jobs. | Record the exact compiler, target, expanded inputs, features, dependencies, options and script outputs. The [build script](../../../rust/build.rs#L47) consumes the compiler version. Even unchanged source bytes do not establish equal revision identities. |

### Additional obligations found by inspection

These are coverage requirements, not additional observed tool failures.

* [CLI](../../../rust/src/main.rs#L10) handles Unix signals and process
  exit. [Parallel execution](../../../rust/src/parallel.rs#L66) and
  [helper execution](../../../rust/src/evaluationexec.rs#L49) need
  ordering, cancellation and process effects. A pure result definition
  for each helper cannot stand in for a Rust [machine](HostRust.lean)
  with snapshots, undefined operations and required traces.
* The library test excludes the binary and the build script as proof
  subjects. A library export does not establish script execution,
  dependency resolution or any other kit. [Frontend selection](../../../rust/src/frontend.rs#L91)
  also invokes external tools. The contents of the Odin frontend remain
  part of the trusted-language *input* and must be verified as Thor code.
* Before adopting an export, account for every reachable operation,
  all observable exits and every omitted body. Require an independent
  primitive law or a translated definition with checked dependencies
  for each. Keep missing coverage visible even if the generated file
  compiles. Failure to extract a body is evidence about the method,
  never a reason to exclude a valid user program.

The in-crate scalar translation also failed, with 20 error messages
(including follow-on errors), 31 axiom declarations and four textual
`sorry` occurrences in the partial file. Both the isolated and in-crate
runs skipped `capture` and `admissible`. These are **not** extra proof
slots to fill. Some Rust bodies are missing from the representation
altogether. The selected extractor is useful for small computations.
It is unsuitable as the sole source of the production interpretation
in this configuration.

## 4. Minimum Odin contract

Keep the existing [job interface](../P3OdinOperations.lean),
[typed unit](TargetOdin.lean) and [service law](../P3ExternalContracts.lean).
The following specifies what would independently justify their use.
These are proposed obligations on a language description. No Odin
interpreter, production axiom or new correctness premise was added.

For an arbitrary job, fix the installation, executable, working directory,
argument vector, environment, target, roots and available disk. Require a
single independent language description with the following laws.

1. **Select the actual inputs.** Resolve directories, collection paths,
   file conditions, SDK imports, defines and modes under those settings.
   Further reads come from that disk. All observed answers must agree,
   including negative lookups. Equal resolved inputs must agree up to
   public observations, allowing documented choices. Equal entry bytes
   alone imply nothing about the whole job.
2. **Check independently.** On available inputs the static result must
   agree in both directions with Odin name, type and compile-time rules.
   Preserve rejection. Distinguish a failed read transaction from a
   normal diagnostic for an absent import. No arbitrary rejection,
   divergence or interpretation selected by the desired Thor output.
3. **Interpret the same unit.** Successful elaboration fixes exports,
   admissible client calls, allowed outcomes, required alternatives,
   faults, divergence and host effects. Constrain native operations by
   [their supplied operands and preconditions](../audit/trust.md#shared-odin-operations).
   Include initialization, callbacks, cleanup, foreign boundaries and
   the selected safety options. An SDK contract covers the library's
   side. The caller must establish every precondition.
4. **Deliver the actual product.** A check is distinct from a build.
   Use the same job and unit to link. Preserve link failure. For a
   reported product, the product kind must follow the actual mode.
   On executable success, apply `Linked` to the actual bytes.
   [The pilot](rules/OdinMode.lean) covers a subset of modes.
   `requested = none` confers no right to drop a job. Keep other modes
   and observable side files in scope where Thor uses them.
5. **Constrain service and reports independently.** For each resource
   limit preserve normal replies, timeouts, truncation and unavailable
   tools as specified. Require feasible reports and response agreement
   with the actual request. Reports cannot reclassify a decision.
   Neither a normal failure nor absence of a response proves acceptance.

Require these laws on arbitrary inputs to the selected interfaces.
An external semantics must give usable rules for deriving those facts.
A new parameter claiming that answers are “as Odin specifies” just
renames the gap. Share the primitive rules with the source model.
Keep Thor's parser written in Odin, generated helpers, recipe selection,
command construction, source maps, `#run` inputs, standalone output,
ordinary build and run, and vet including apply on the proof side.
Standalone translation may supply the required collection paths only.
Retries and edits in another command cannot discharge this duty.

### Discrimination checks

Run `python3 verification/phase3/b10/probes/odin_jobs.py` on a Mac with
Odin installed. With dev-2026-10 (8169255b9), all 33 checks passed across
checked, assertion-disabled and optimized unchecked configurations.
Changing one dependency changed stdout from 12 to 15 under the same
entry bytes and path. With those entry bytes, object mode reached a
deliberate compile-time diagnostic. Both checking and building rejected
an invalid dependency and then a missing one. These are tests of what
the interface must preserve. They cannot validate arbitrary Odin programs.

I also tested the classifier definitions `Kind`, `argument`, `requested`
and `conforms` with the actual `Contracts.Output` declaration and their
[existing guards](rules/OdinModeCases.lean) in isolation on Lean 4.37.1.
The original guards allowed a change from prefix matching to substring
matching. Appending [four candidate guards](probes/Mode.lean.in) rejected
that change and six others (default mode, object mode, unknown arguments,
interchanged products, link failure and verb). The baseline passed.
This identified a test gap. The original classifier already checks prefixes.
The production proof modules and their review are unchanged.

## 5. Step B reassessment

**Result.** Keep the [checked implication](ProofHandoff.lean#L88).
Completing one observer and 28 proofs would imply the independent
guarantee **for the same fixed external meanings**. The strict criterion
also requires those meanings to denote the deployed tools. The current
assumptions admit [a different Rust interpretation](README.md#why-the-remaining-input-matters)
even if a simple script succeeds. The production completion check must
continue to fail. There is no full Step B ETA from this experiment.

| Remaining definition | Reuse | Minimum missing input |
| --- | --- | --- |
| Deployment | Kit selection, physical service laws, four recipes | Independent interpretation of installations and supported resources, including real failures and all required configurations. |
| B10.2 Rust | Cargo input work, Rust machine, extracted pure calculations | A complete faithful account of the build script and application on those inputs, including dependencies, execution and effects. The current extractor cannot supply this. |
| B10.3 Odin | Typed jobs, inherited operations, product and service laws | Independent static and execution rules sufficient to derive the facts in §4 for the reachable language. This includes the frontend, runtime and emitted programs on arbitrary inputs. |
| Final check | Existing proof implications and controls | Bind those interpretations independently, check consistency and the unchanged guarantee, then repeat the counterexample and release checks. Leave the actual Thor correctness obligations for C. |

**Recommendation.** Stop expanding the hand-written Rust reader.
Keep the small extracted proof as a control. If pursuing strict B, time-box
one alternative to **2–4 active hours** before committing to a project.
Test whether a versioned lower-level representation from the exact
build can enter an existing operational model. Require the same scalar
and vet cases first, then an effectful script or process call. Check that
the representation retains error paths, observable effects and the
identities of dependencies. Require an explicit account of the tool
and libraries relied upon. A successful dump alone fails the test.
Even a successful pilot would still leave Odin and platform coverage.
This is a proposed experiment, not an implementation or completion estimate.

For a smaller guarantee, proofs about a fixed abstract compiler core
or independently checked translations can proceed separately. The
latter protect each accepted translation within the checker's domain.
They do not establish that every valid request succeeds, that all
deployments use the checked path or that vet never issues a wrong
answer. Keep those results separate from the original theorem.
An assumption that the shipped Thor code behaves like our model
would move the central proof into a premise.

**Validation.** All 102 focused workbench, definition audit and
assertion hygiene tests passed. The completion check exited 1 with
unbound deployment, Rust and Odin inputs plus the open observer and
28 proofs. Both the repository and disposable snapshot matched the 380
reviewed inputs. No production claim, implementation or assumptions
changed. This assessment used the Mac only.
