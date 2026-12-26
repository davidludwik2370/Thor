# Core 8.2 · Composing initializers and local declarations

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Generic proof](../../proofs/ThorComposition.lean) ·
[Pilot](../../proofs/ThorCompositionPilot.lean) ·
[Kernel examples](../../tests/translation_composition_local.lean) ·
[Native tests](../../tests/test_translation_composition_local.py)

## What changed

```odin
value :> calculate(items[-1])
```

The local declaration proof in 8.1 knew how to install `value` once it
had a correct initializer. It required two facts from the caller. A successful
initializer must supply the expected number of values, and its Odin
translation must preserve its effects and result. Core 8.2 derives both
facts for a family of expressions. A parent declaration can use that family
without knowing how calls or negative indexes work.

For example, take the view `[7, 12]` within the storage `[3, 7, 12, 17]`.
The initializer reads **12**, invokes `calculate` once, and installs only
the result. A failing read prevents the call and the binding. If this is
the second operand in a group, earlier effects remain visible and later
operands do not run. Two occurrences of the same expression can have
different results.

## The proof boundary

The main theorem is `ThorCompositionPilot.pilot`. It quantifies over
selected source declarations in the 8.1 grammar, their old lexical scope,
a permitted build history and typed inputs. Each initializer must have a
source derivation in `Supports`. The source declaration must pass the 8.1
admission judgment, which includes the original permission and origin
checks. Use `ThorTyped.Contexts.canonical` for the standard lowering or
`replacement` for independently certified local rewrites.

The conclusion gives a successful local build and an ordered list of
typed Odin terms. It relates the parser result, scope, destination slots,
storage origins and permissions to the same declaration. For every
starting state, runtime and list of pending cleanups, the source and
target yield the same effect. Success includes the complete batch of
writes and deferred actions. Abrupt results preserve the return or fault,
its site where applicable, and prior effects. Divergence preserves the
entire tail, including productive infinite output.

The generic proof works for any list length and any result arity.
The source and target have separate expression languages and evaluators.
The target executes its emitted operands without rereading the source.
The 8.1 printer covers the declaration edits. Inside those edits the
child translation is represented by typed Odin terms. A byte-level
correspondence proof for the complete generated file remains work for
8.12.

### How to extend the proof

| Component | Obligation |
| --- | --- |
| `Family`, `Domain` | Define the source action, partial emitter, independent target inspection and execution, typed result relation and legal exits. Include every observable effect in the state. |
| `Contract`, `Ready` | For each supported source form, derive the source facts and bindings, access summary, successful emission, exact ordered result types, result conformance and execution equality for every state. Require a source derivation that does not mention a successful target run. |
| `union`, `dispatch` | Select a family by the source form. Failure of the selected emitter stays a failure. A new family cannot silently claim an older form through fallback. |
| `available`, `layout`, `scopeArity` | Produce one code object per occurrence. Match the actual local facts using determinism of inference. Derive arity from typed value lists only where it is needed. The restricted evaluator used for the 8.1 arity lemma disappears from the conclusion. |
| `stack`, `executes`, `compose` | Run the target operands left to right. Relate its reversed value stack to the source result list, then use the unchanged declaration proof. Blank destinations consume a value. They still contribute effects. |
| `schedule`, `delivered`, `history` | Require both type inspections to succeed and agree group by group. Carry the result through the local build and every modeled history. Retain the original access policy when the immutable marker is erased. |
| `replacement` | Supply per-position laws for types, legal exits, execution and register presence where needed. The existing context proof lifts them under arbitrary expression nesting. |

For a new family, add a positive source derivation and an independent native
observation. Include a well-typed wrong translation and an abrupt path.
Run the earlier clients again. A successful type comparison alone cannot
establish correct evaluation order or behavior.

### Pilot coverage and remaining assumptions

* `Spells` resolves the nearest lexical binder. Keys distinguish file,
  declaration and specialization. It covers integer and integer-slice
  references, representable integer literals, parentheses, negation,
  indexed reads and nested direct one-word calls. Ordinary top-level
  scalar initializers in the pilot yield a typed `int`. Untyped literals
  can appear inside them. Core 8.3 extends operator and conversion coverage.
* The policy, view, memory and oracle follow the existing typed model.
  The proof distinguishes a checked bounds failure from an undefined
  unchecked access. Neither result gives permission to read invalid storage.
  Richer places and slices belong to 8.4, and general control flow to 8.5.
* Ordered external calls take one integer. The example ABI admits word,
  Boolean and dynamic-int-array results. A dynamic owner is represented
  by a token. The common ABI must satisfy its result contract. Scalar
  imports use the common typed oracle. [Core 8.6](translation-invocations.md)
  derives these interfaces for returning bodies in the pilot's domain
  and proves concrete scalar and named-result instances. Operand
  equivalence is proved even when a call depends on earlier events.
* Supplied scopes, layouts, conversion primitives, access summaries and
  cleanup operations have the 8.1 meaning. Agreement preserves the tokens,
  captured allocators and cleanup order. Proving allocator behavior, fresh
  ownership, lifetime safety and all permission diagnostics requires
  further work in 8.7–8.10.
* Selection, parser serialization and the surrounding compiler still have
  the [8.1g boundary](grammar-audit/README.md#core-81g--local-declarations-across-builds).
  [8.11](translation-projects.md) supplies normalized project scopes.
  Core 8.12–8.13 must connect the full project and production implementation,
  discharge remaining assumptions and prove completeness over the grammar.

## Regression evidence

The Lean tests construct derivations for both the scalar and two-owner
cases. They exercise a valid nested rewrite and reject changes to a
specialization, index normalization and call count. Further mutations
alter result packs, drop cleanups, reverse operands, hide a binding or
supply missing type information. Tests compare finite prefixes of infinite
outputs, while the theorem retains the full output.

The native test reads five real parser packets and Rust binding reports.
It compares the complete emitted files to an independent formatting
oracle for those examples, checks cached and uncached deliveries, and
runs the programs in checked, assertions-disabled and unchecked release
modes. Lean checks the corresponding packet, resolver entries and
execution against expected values. A deliberately altered binding must
fail replay. The checks are bounded evidence about production.

```sh
python3 tools/test_compiler.py --match '^tests\.test_translation_composition_local\.'
python3 tools/check_vet_proof.py
python3 tools/check_semantics.py
python3 tools/translation_gate.py check
```

The new theorems count as supporting evidence. The scope of the existing
rule obligations has not changed.
