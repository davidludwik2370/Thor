# Core 8.7 · From type decisions to procedure execution

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Progress](translation-progress.md) ·
[Kernel cases](../../tests/translation_elaboration.lean) ·
[Native cross-checks](../../tests/test_translation_elaboration.py)

## Claim

Start with a lexical environment, a catalog of declarations and an ABI.
Give the source and target the same body templates, constant facts and
saved operand values. For the fragment below, elaboration agrees on
rejection or produces the same bindings, layouts, procedure identities,
call interface and arguments. For a successful closed request,
[`ThorElabProgram.composition`](../../proofs/ThorElabProgram.lean)
then relates source execution to the generated 8.6 instruction image.
The observations agree at every loop and call depth, including state,
events, stops and unfinished evaluations. Completion and divergence agree.

The source judgment and target algorithm share the language's primitive
type and conversion rules. They differ in lexical search, type
substitution, ranking, layout construction, operand retrieval and the
execution of calls. Agreement alone cannot establish that a shared rule
is right. The separate source judgments, counterexamples, independent
expected packets and comparisons with native Odin check that boundary.

For example, one kernel test registers two bodies with the same
declaration, parameter types and result size. One descriptor also carries
a known callback. The first body returns its argument, the second a fixed
value. With input 42, the two requests must return 42 and 84 respectively.
Reordering the registry must preserve the replies. Removing the requested
instance or duplicating a registry entry fails elaboration.

## What the proofs cover

| Module | Decision and connection to earlier stages |
| --- | --- |
| [Types](../../proofs/ThorElabTypes.lean) | Lexical access by column index returns the nearest declaration in the 8.1 scope. A nearer value can hide a type. A compiled descriptor built from typed constructors and slots agrees with recursive substitution for every type tree, including unbound names, maps, arrays, nominal types and nested argument lists. |
| [Layout](../../proofs/ThorElabLayout.lean) | Source offsets advance in field order. Target offsets use independently computed alignment and a reversed field table. Both agree for every field list. Fields stay within the result, and ordinary fields cannot overlap. The model tracks physical bytes separately from logical cells. |
| [Fields](../../proofs/ThorElabFields.lean) | Earlier declarations supply by-value sizes. Pointer recursion terminates at the pointer. Alias normalization precedes table lookup. A selected member denotes a bounded subarea in 8.4, array access uses the element stride, and 8.3 unpacking consumes the complete sequence of field cells. Explicit blank fields advance the layout and participate in expansion. Field arithmetic skips padding. |
| [Generic parameters](../../proofs/ThorElabGeneric.lean) | Bind from explicit arguments, inference or defaults in that order. Only earlier parameters are visible in defaults. Constant and type slots have different checks. A callback result query consumes a signature without invoking the callback. One result retains its type. A group preserves result order and names, using positional names for unnamed entries. |
| [Candidates](../../proofs/ThorElabRank.lean) | Applicability requires valid names, complete grouping, compatible types, satisfied constraints, a score and determined result types. Grouping preserves all occurrences. The target ranking policy retains exactly the families containing a maximal candidate, then selects enabled declarations. A unique request fails on zero or multiple survivors. This retains the existing distinction between conditional family membership and configuration selection. |
| [Specialization](../../proofs/ThorElabSpecialize.lean) | Registry keys distinguish package, declaration, enclosing specialization, ordered type and value arguments, known callbacks and the ABI. Successful addresses are injective and stable under append. Callback decoding retrieves the same descriptor. Reflection retrieves the original spelling and ordered parameter names independently of the generated link name. |
| [Calls](../../proofs/ThorElabCall.lean) | The nearest callable selects the overload set. Call-site labels and omitted values come from the static interface even for reassigned callbacks. Saved operands are read by occurrence, then passed to the 8.6 name binder or move plan. Stored aliases keep their cells. Literals retain contextual conversion. Whole-slice spreads and variadic elements have different grouping rules. |
| [Programs](../../proofs/ThorElabProgram.lean) | Dependency-ordered type declarations determine result storage and zero values. Every registered specialization in a successful link has emitted code with the expected body and ABI. The program may contain recursive edges. The execution theorem uses the earlier place, statement, cleanup and recursive call proofs. |
| [Clients](../../proofs/ThorElabClient.lean) | Indexed declaration checking is equivalent to the 8.1 typing judgment. For all expressions over the linked scalar, place and procedure operations, independently inspecting lowered code succeeds with a given shape exactly when the source has that shape. The reverse direction covers malformed expressions, short-circuit branches and recovery as well as nested applications. |

## Inputs and limits

- A source site denotes one saved result occurrence. Producers and
  evaluation order come from 8.2–8.6. A multi-result producer needs a
  distinct identity for each projected result. Raw token offsets alone
  do not identify them. Layout sizes apply to the resolved representation.
  Fixed arrays, ordinary records, packing, explicit alignment, overlapping
  storage, scalar widths and pointer, view and procedure descriptors are
  modeled. Target-specific opaque types require trusted size entries.
  The byte and cell layouts deliberately differ. A logical procedure
  handle has three cells and occupies one native pointer.
- This stage starts with typed pattern constructors, active flags,
  structural family IDs, ordered parameters, resolved body templates,
  original names and static captures. The descriptor uses a logical
  image-local index. Reflection here returns a structured name and
  argument list. Native symbol mangling, RTTI printing, ABI validity and
  foreign layouts still need production correspondence.
- The formal candidate rule reuses the front-end score and predicate
  algebras. It covers structural and nominal matches, type membership
  and the supported integer and Boolean constant forms. Unknowns do
  not establish a constraint. Each primitive conversion, operation
  signature, machine mode and preexisting body operation must already
  be the appropriate one for the source construct. The expression
  theorem checks their composition. It cannot tell whether an arbitrary
  parser attached the right operation to a token.
- [8.8](translation-permissions.md) checks permissions, purity, storage and
  promotion for resolved ownership paths and interfaces. [8.9](translation-staging.md)
  covers resolved compile-time requests. [8.10](translation-helpers.md)
  covers helper instructions. [8.11](translation-projects.md) derives the
  catalog and configuration membership for normalized snapshots. Arbitrary
  compile-time predicates and concrete variadic packing still need a
  production connection. Step 8.12 covers Rust, native layout mapping, printing and
  delivery. 8.13 must discharge the remaining interfaces across the
  valid grammar. A failed model request alone is insufficient to
  diagnose a source program.

## Reproduction

Run `python3 tools/check_vet_proof.py` for the accumulated proof audit.
Run `python3 tools/test_compiler.py --match '^tests\.test_translation_elaboration\.'`
for the kernel and native cases. The generated expectations enumerate
500 layouts checked against both native compilers, eight constant boundary cases, 96 permutations of overloads
and 81 conditional configurations. The fixed cases include malformed
signatures, stale or colliding identities, dropped defaults, reversed
results and wrong offsets. Native checks use checked builds, disabled
assertions and optimized unchecked builds. They compare cold and warm
output and invoke Odin directly for shared syntax. The release check
`python3 tools/translation_gate.py check` detects inventory drift.
