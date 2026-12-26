# 8.13a · From source forms to proof obligations

For each occurrence, what does the language specification require us to
prove? The [coverage theorem](../../proofs/ThorGrammarClosure.lean)
answers this question before a lowering strategy is chosen. It includes
the obligations that still lack a proof.

For example, the spelling `**` occurs both in `x ** y` and in
`a, b := **point`. The operator case requires the power rule. The
prefix role requires the unpacking rules. Looking up only the spelling
yields both contexts. Assigning the expansion role to `++` yields no
plan. A comparison that counted forms without checking their assignments
could miss this error.

## What the kernel checks

| Input | Checked property |
| --- | --- |
| Pinned Odin SDK | The [two inventories](../../tools/scope_ast/language.py) distinguish the compiler's 89 AST alternatives from the tooling library's 90 nodes. All three tooling unions have destinations. Enum separators and count sentinels cannot become ordinary nodes. The compiler and tooling have 109 and 108 non-marker token entries respectively, including diagnostic tokens. |
| Thor grammar | The [tables](../../proofs/ThorGrammarTables.lean) include the 83 named forms, a separate fallback, parser features, lexical roles and contract members. [Coverage](../../proofs/ThorGrammarCoverage.lean) checks the domains in both directions, unique keys, nonempty destinations, all 31 operator spellings and the keyword table. Precedence and guards use the real parser context. |
| Rule inventory | Each of 741 context and form pairs has a contract. The 332 contracts have 614 links to the 94 judgments. Every judgment is reached, every link names an existing judgment, and all 626 obligations appear, including extent and interaction for every rule. |
| Dialects and settings | [Project classification](../../proofs/ThorGrammarProject.lean) distinguishes Thor, native Odin and migrated Odin per file. The migration marker is recognized immediately after the package name with only spaces or tabs before it. All 11 policy dimensions are compared with the inventory. The proof works over arbitrary lists of effective choices, including repeated or simultaneous options, independent of the build profiles used by tests. The settings judgment checks the vocabulary. The launcher still controls defaults and legality of combinations. |
| Selection and interactions | For arbitrary configuration values, headers and nested conditional trees, classifying before selection and after selection give the same active sequence. Every candidate remains in the full inventory, including disabled branches. Guard errors, unreachable tests, order, repeated items and arbitrary ordered sublists are preserved. The [file theorem](../../proofs/ThorGrammarClosure.lean) retains all file identities, even repeated ones. |
| Parser observations | [Source classification](../../proofs/ThorGrammarSource.lean) retains original and normalized nodes, roles, edits and feature occurrences through the modeled cache. The byte theorem characterizes exactly the successful results of the local reader. For every validated normalized wire, the packet theorem gives a nonempty rule plan for each row. The original row is recovered by projection. |

An unknown symbol, an invalid parser node, an unresolved packet and an
external operation have separate dispositions. For example, an Odin
branch uses the wire tag `Other` and the operation `break`, `continue`
or `fallthrough`. A bare `Other` stays unresolved. Its plan requires
review under `effect/unclassified`. A nonempty plan can require rejection.
It never establishes that the source is legal or the emitted Odin is correct.

## Where the proof starts and ends

The independent inputs are the [reviewed specification](../language-rules.md),
[case inventory](translation-cases.json), pinned SDK declarations and
existing Lean syntax and selection models. The release check compares
the declarations, native visitor choices, spelling tables, Rust kinds and
generated Lean data. Source extraction and the fidelity of the written
specification to the intended language remain review responsibilities.
The kernel checks the relations between these data and the classifiers.

`complete` gives an equivalence for each syntax name, contextual use or
rule and obligation pair. `wholeFile` lifts it to all candidate occurrences
in a conditional tree. `files` lifts it to lists of files. These statements
do not require successful parsing, resolution or lowering. The separate
`bytes` theorem relates a concrete result to the local grammar in both
directions. `packet` uses the resolver's validity predicate. Neither claims
that the production parser accepts every legal program or that the
production compiler always constructs the intended tree. The raw SDK
declarations alone cannot establish those claims.

Use these plans to choose the component proofs for 8.13b. An interaction
between two individually recognized constructs still needs its behavior
proved. Keep file discovery, SDK selection, actual effective settings,
source reconstruction, native implementation correspondence and progress
obligations visible through the [final audit](translation-core.md#813--whole-language-composition).
The 189 open obligations remain open.

## Rechecking the boundary

Run from the repository root with the pinned Odin source checkout.

```sh
python3 tools/translation_scope.py --sdk /path/to/Odin
python3 -m tools.scope_ast.language
python3 tools/check_vet_proof.py --premises /tmp/thor-premises.json
python3 -m unittest tests.test_translation_language tests.test_translation_syntax
python3 tools/translation_gate.py check
```

When the language changes, inspect the proposed case inventory first.
After approving it, regenerate with `python3 -m tools.scope_ast.language --write`
and review the changed assignments. The release checks compare the result
byte for byte and audit the proof dependencies and signatures. The
[regressions](../../tests/test_translation_language.py) include incorrect
visitor guards, altered role and rule links, extra SDK cases, changed
spellings, removed dependencies and swaps that preserve the totals.
