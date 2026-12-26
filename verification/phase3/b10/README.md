# B10 — what the handoff establishes

[Current roadmap](../practical-roadmap.md) · [Conditional Step B and proof priorities](../conditional-step-b.md)

[Trust inventory](../audit/trust.md) · [Current slots](../production-inventory.json) · [Review](review.json) · [Next rules](rules.md) · [Extraction assessment](extraction.md) · [LLVM assessment](lower-level.md)

**The implication is checked. The strict proof-only criterion remains open.**
For fixed external judgments, Lean proves that providing one observer and
the 28 listed proofs is equivalent to the production statement. From them
Lean derives the independent user guarantee with exactly the same external
judgments. The kernel checks these implications without admissions.
The compiler's own correctness is still unproved.

## What the binding fixes

| Input | Derived here | Still needs independent meaning |
| --- | --- | --- |
| [Installation](HostRust.lean) | Unique nonempty bytes from the actual supported host and name, matched to the manifest. Only the original baseline prerequisites are inputs. | Which installations, collections, profiles and resources the selected tools support. |
| [Rust](HostRust.lean) | Separate script and application starts. Only visible script results feed Cargo. Terminal events cannot be hidden as ordinary steps. | Typing, process transitions, required alternatives and the interpretation of script outputs. |
| [Odin](TargetOdin.lean) | Adaptive reads, one checked unit for the program and linker, exact job identity. Reports see the output classification without an expected program. | Checking and executing Odin units, linking, reporting, service limits and primitive ABI operations. |
| [Shared operations](InheritedOdin.lean) | Library origin, declaration identity, retained body precedence, one result per position, value representation and region closure. | Native type, storage and library declaration facts. A successful publication still owes the [source payload and ownership condition](../P3GeneralSpecEntry.lean). |

[ProductionBinding](ProductionBinding.lean) assembles these into
`documented e`. The external input `e` precedes the observer, every
recipe and every provider. [ProofHandoff](ProofHandoff.lean) extracts the
types of the individual duties from the audited field projections.
`exactSlots` goes both ways. `handoff` invokes [sufficiency](../audit/Sufficiency.lean)
and concludes [the user guarantee](../audit/UserGuarantee.lean) directly.
The consistency and nonempty-domain proofs remain outside the implication
from the provider laws. A provider used to establish consistency cannot
restrict who must satisfy the remaining obligations.

## Why the remaining input matters

The [controls](HandoffCases.lean) prove more than failure of two empty
readers. Take any interpretation and keep its build scripts and all
other operations, but refuse application entry paths containing a slash.

* Every provider obeying the six original laws still obeys them under this
  change. Rust and Cargo have fewer inputs on which they must deliver.
* If there was a top-level Rust example at the baseline, it can still
  witness the Rust domain. The same provider and Odin witnesses still work.
  This is conditional on the example, not a claim that one was constructed.
* The revised interpretation cannot satisfy the production statement.
  This follows already from the offline recipe. The selected entry must
  be `rust/src/main.rs`.

This is a counterexample to the strength of the formal assumptions.
It makes no claim that a real Rust implementation rejects this path.
A premise that the Thor crate compiles would move a production obligation
into the trust boundary. Proving a positive theorem for arbitrary
`Imports` would include the counterexample. Choosing the imports inside
the proof would let the proof choose its own standard. None is a valid fix.

## Independent rules pilot

The [Cargo pilot and follow-up plan](rules.md) are separate from the
frozen handoff. The phase 3 audit also compiles the modules in
`rules/`, checks [their dependencies](rules/audit.lean.in) in both
directions and includes them in the kernel walk. The pilot has a
consistency witness and excludes the flat-only reader. Its own witness
still fails the production requirement on nonempty configuration.
The [follow-up selection rules](rules.md#cargo-input-assessment) handle
the pinned configuration in local controls and derive a two-way
preparation criterion. The [script rules](rules.md#complete-script-assessment)
now account for the entire pinned script in a restricted grammar. Even
keeping those rules and the original path rules leaves room for the
application checker to reject multi-argument crates. The
[application input assessment](rules.md#application-input-assessment)
isolates that decision. The normalized crate reaches the typechecker
intact under the preparation and decoding conditions. The [static rule](rules.md#rust-static-assessment) excludes both
earlier refusals. It still allows refusing the unclassified production
entry. The [coverage condition](rules/RustStaticEntry.lean) gives a
necessary test for all four build recipes. Correct production typing
and agreement with host and Rust operations remain open.
The [artifact assessment](rules.md#artifact-assessment) preserves the
physical provider, exact resolution and the original typed programs
while varying an unspecified execution. A source-linked static receipt
works within the independent rules' domain. The [finite call rules](rules.md#rust-call-and-exit-rules)
supply an independent execution judgment for a restricted subset.
The production entry still lacks a full source and execution derivation.
The [Odin review](rules.md#what-the-installed-odin-tool-determines)
shows that the same provider constrains public behavior and receipts
but can still allow an executable to be treated as an ordinary file.
A proposed rule excludes that change for recognized build modes.
See [the remaining work](rules.md#consequence-for-the-roadmap).

## Review procedure

The phase 3 check recomputes the [previous review](../audit/review.json),
compiles the eight binding and control modules, checks the [dependencies
and exact slots](audit.lean.in), and compares them to the separately
elaborated [worksheet](../production-theorem.lean.in). The [review
record](review.json) pins the adapter, controls, signature, worksheet,
trust inventory and prior review. The worksheet with placeholders is
excluded from the kernel audit. The draft cannot export a theorem.

Inspect the status with `python3 -m verification.phase3.check --production-inventory`.
The adapter is recorded separately from the missing interpretation.
`--require-complete` must continue to fail until actual production proofs
are available. A frozen conditional statement cannot authorize a release.
