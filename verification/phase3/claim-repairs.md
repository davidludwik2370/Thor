# B6 — repairs from the statement audit

The [B5 audit](claim-audit.md) identified six questions about the source
side of [Shipped](P3FinalShipped.lean). The [worksheet](step-b-progress.md)
still has six coverage and eleven command obligations. None was moved into
the assumptions. This pass changes the formal definitions and tests only.

## What changed

1. **Compound assignments.** [Written syntax](P3FinalSyntax.lean) keeps
   one destination and one right operand. [Update](P3GeneralSpecSurface.lean)
   captures the place once. In an ordinary strict update the right operand
   runs before the old value is loaded. Boolean updates load first and skip
   the right operand and write when the answer is already determined.
   Exact numbers snapshot the old value before evaluation and retire the
   replaced owner. The existing operator rules still govern selection,
   typing and special cases. [Syntax tests](P3FinalSyntaxCases.lean)
   cover all 15 spellings and both orders. In the [command test](test_pilot.py)
   the right operand replaces 2 with 5 and contributes 3. Thor and Odin
   both produce 8, with the index and operand each evaluated once.
2. **Interpolated arguments.** The [parent form](P3GeneralSpecComposition.lean)
   supplies the argument context. An evaluated plain f-string in that
   position registers cleanup on the enclosing expression. No synthetic
   expression can supply an arbitrary continuation. The
   [control machine](P3GeneralControl.lean) unwinds in reverse order,
   including on a structured exit. A callee cannot register with its
   caller. Skipped arms, named or returned strings and explicit `f!`
   transfers have no such registration. The [control](P3GeneralControlCases.lean)
   and [composition tests](P3GeneralSpecCases.lean) check these distinctions.
3. **Syntax errors.** [Files](P3FinalFiles.lean) now recognizes adjacent
   expressions missing a separator at a statement or operand boundary.
   It requires evidence for both expressions and locates the second atom
   in the original bytes. [Tests](P3FinalFilesCases.lean) cover comments,
   nested blocks, argument lists, valid continuations and incomplete
   updates. Parser failure alone cannot justify a diagnostic. The rules
   still need a totality proof for arbitrary input.
4. **Library contexts.** [Entry](P3FinalEntry.lean) exposes each selected
   public specialization under a logical call identifier. Ordinary symbols
   are unchanged. The identifier distinguishes substitutions by name,
   type, value bytes and references, independent of binder discovery order.
   The public template keeps its written signature. [Tests](P3FinalEntryCases.lean)
   include private names, argument order and reference generations.
   [Link.Required](P3FinalLink.lean) still needs a source occurrence for
   each specialization. A new Thor client supplies that occurrence in its
   own request. An external Odin client instantiating a previously unseen
   type after translation is outside this direct-call model.
5. **Static choices.** [A log and its reading](P3FinalClaim.lean) must
   agree on public names, permitted calls, possible and required outcomes,
   safety and fault traces before the log can be collected. A different
   execution result cannot borrow a convenient log. [Controls](P3FinalClaimCases.lean)
   check the pairing. The agreement obligation is still universal. If
   the language permits incompatible runtime meanings for one fixed
   request, that would require a richer result relation.
6. **Early rejection.** [Preliminary diagnostics](P3FinalDiagnostics.lean)
   check duplicate active declarations before requiring a unique link
   table. Duplicating a key in a proposed table supplies no evidence of
   a source error. [Read-only permissions](P3GeneralSpecEffects.lean)
   are a [mandatory check](P3GeneralSpecProgram.lean). A known write can
   [justify rejection](P3GeneralSpecOutcomes.lean) without first requiring
   the program to respect that permission. Uncertainty by itself cannot
   justify a write diagnostic. [Tests](P3FinalAuditCases.lean) cover
   conditional declarations, private names, duplicate positions, discards
   and helpers that read or write through a forwarded parameter.

## Compiler discrepancies

The observations here describe the B6 revision. [B7](compiler-repairs.md)
addresses this parser example and the four B5 compiler counterexamples.

On this Mac, with these exact bytes and a final newline,

```odin
package main
main :: proc(){ x y }
```

the model locates the unexpected `y` at byte range `[31,32)`.
`thor check -json-errors` points at the space at `[30,31)` and also
reports an error at the end of the file despite the balanced braces.
Both reject this program. The diagnostic obligation still requires
the original cause and position. This is an additional compiler issue
alongside the [B5 counterexamples](claim-audit.md#independent-compiler-counterexamples).
No compiler fix or proof of production correspondence is claimed here.

## B6.7 — results on the Mac

- Lean accepted the 871 modules checked through the final statement
  and seven further affected source test modules with warnings as errors.
  Importing all 878 together and running the [dependency audit](audit.lean.in)
  checked 23,589 theorem declarations and their dependencies. This checks
  for unapproved assumptions in existing declarations. The draft proof
  worksheet is intentionally outside that audit.
- The [structural inventory](claim-dependencies.md#b6-result) and both
  worksheets passed. The negative controls rejected each of 17 omitted
  fields, five weakened statements and five changes to obligation types.
  All 380 embedded compiler inputs matched the checkout.
- 125 selected Python tests passed, including 104 supporting tests,
  19 local command tests and two slice permission tests. The new
  compound assignment comparison ran in checked, assertions-disabled
  and unchecked optimized modes.

The next work is to correct the compiler counterexamples independently
and establish source coverage and agreement. A passing audit leaves all
17 proof obligations open. No estimate for the proof follows from the
duration of this repair pass.
