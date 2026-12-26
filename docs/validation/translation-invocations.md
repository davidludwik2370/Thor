# Core 8.6 · Calls, callbacks and returning across frames

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Expressions](translation-expressions.md) · [Places](translation-places.md) ·
[Control and cleanup](translation-regions.md) · [Progress](translation-progress.md)

## What is proved

For any resolved program in the call model, translating its procedure
bodies preserves the outcome of each modeled invocation. The source runs
statement bodies. The target executes lowered instructions using saved
operands, argument moves and a cleanup stack. They agree on the complete
result tuple, observed state, effects, faults and divergence. Calls can
recur directly, mutually or through callbacks. No acyclic call graph or
fixed maximum recursion depth is required.

For example, suppose `f` initially holds a procedure that adds 10.
`replace(&f)` installs one that adds 20 and returns 5.

```odin
a := f(replace(&f))
b := f(5)
// a == 15, b == 25
```

The first call saves the callback before evaluating its argument. Reloading
it after the argument would give 25 twice. The tests compare both versions
in Lean and run the original program through Thor and direct Odin.

## Where the assumptions went

[The top-level theorem](../../proofs/ThorInvokeLink.lean) is
`ThorInvokeLink.canonical`. It instantiates the arithmetic and place
operations from 8.3–8.4 and takes the scalar library interpretation.
Procedure behavior is derived from the program. `ThorInvokeHistory.complete`
is the reusable variant for additional primitive operations. It requires
their separate source-to-target correspondence. Supplying an unproved
primitive for a user call would leave an assumption at that boundary.

| Module | What to check |
| --- | --- |
| [Call plans](../../proofs/ThorInvokePlan.lean) | `parameters` equates source binding by name with target moves from saved positions and literals. `identity`, `distinct`, `width` and `dynamicTarget` cover code identity and replaceable callback slots. |
| [Frames](../../proofs/ThorInvokeFrame.lean) | `initialized`, `slot` and `copied` relate flat initialization to a reversed target stack. `outer`, `retired` and `survive` isolate the call's storage while retaining writes through references to other live storage. `typed` checks successful delivery. |
| [Programs](../../proofs/ThorInvokeProgram.lean) | `dispatch` relates source lookup to the compiled image. `activation` uses the 8.5 statement and cleanup theorem. `crossing` checks binding, entry and delivery. `recursion` links the engines at every call depth. |
| [Expressions and places](../../proofs/ThorInvokeOrder.lean) | `expressions`, `addresses`, `assignment` and `compound` preserve settled results when a deeper evaluation is available, including calls in destinations. |
| [Nested control](../../proofs/ThorInvokeControl.lean) | `protectedAt`, `iterations` and `regions` lift stability through deferred actions, switches, branches, loops and posts. |
| [Histories](../../proofs/ThorInvokeHistory.lean) | `deeper`, `unique`, `diagonal`, `outcome` and `complete` establish agreement and stabilization for independent loop and procedure depths. |
| [Earlier clients](../../proofs/ThorInvokeLink.lean) | `region` supplies the expression link required by 8.5. `interface`, `implementation`, `clientLink` and `initializer` substitute actual bodies into the earlier direct-call interface, checking site, key and signature. `repeatEntry` and `infinite` prove an endless recursive example for every depth. |
| [Original pilot](../../proofs/ThorInvokePilot.lean) | `agreement` and `total` realize the 8.2 pack interface from returning bodies. `realized` supplies an instance with two named results. `scalarImport` and `echoReply` connect isolated one-word computations to the pilot's scalar import. |

## Compatibility with earlier clients

The 8.2 pilot has a narrower result vocabulary. Its returning pack adapter
requires a completion witness for each advertised input. It takes the
actual completed world and ordered integer, Boolean or owner-token
results. The proof derives the 8.2 result types from the body and shows
that compiling the body gives the same adapter. No shared fixed depth
is required. The named-result instance establishes the witness for
every integer input, call site and initial world.

The pilot's one-word oracle exposes only a reply and a call log for an
isolated returning computation. The adapter supplies the history to a
body with private storage and exposes the wrapped reply. The identity
example proves that the body reads its actual parameter and returns it
for every input and log. Effectful internal calls use the full invocation
model so caller memory, deferred writes, stops and divergence remain
visible. A primitive import still needs its own justification.

The pilot adapters use Lean's choice operator to refer to proved
completions. The compiled call interpreter needs no such selection.
The 8.3 initializer link applies to resolved procedure ports whose site,
key and signature agree. Other leaves, such as reads, still depend on
their own operation semantics.

## Conventions and limits

- Expression evaluation supplies a saved pack in written order. An indirect
  call supplies the callback first. Forwarding multiple results consumes
  the one producer's pack. Named arguments change binding order only.
  Omitted arguments use resolved constants, specialized callback values
  or static metadata taken from the original source. An ordinary caller
  default can be overridden. An automatic `:>` slot cannot. A capture of
  an input uses its formal position, allowing a compatible callback to
  rename it. See [caller metadata](../attributes-and-directives.md#param-automatic-caller-metadata).
- A runtime identity includes the package, declaration and specialization.
  The all-zero triple denotes nil. Offsetting the package index by one
  keeps the first valid identity distinct. The three cells are logical
  storage units. This representation makes no claim about native pointer
  size. Nil invocation stops at the call site without entering a body.
  Profiles include argument and result shapes, purity, convention,
  contract identity and automatic captures.
- One fresh logical generation holds the activation's parameters, backed
  results and locals. Ordinary values are copied. References still denote
  the original storage. The caller observes mutations through those
  references, including deferred writes. A successful return retires
  the callee generation after taking its result snapshot. As in 8.5,
  promoted results read backed slots after user cleanup. The logical
  heap keeps retired cells for observations.
- Observation depth counts nesting. Sibling calls share the same
  available depth. Loop observations vary separately. A suspension
  leaves the active frames pending and cannot trigger an enclosing
  defer. Internal codes 0–3 represent leaf exits, 4 suspends observation
  and 5 upwards route local statuses. This distinguishes a stopped
  operation from incomplete evaluation and from a propagated status.
  A finite outcome persists at every greater pair of depths. Divergence
  means that every pair remains suspended or a primitive diverges.
  Source and target agree even at the unfinished observations.
- The input already contains resolved bodies, keys, call profiles,
  argument grouping, default values, metadata, result mode and typed
  storage layouts. Validation of malformed combinations in the model
  is defensive. It does not decide the validity of raw Thor syntax.
  [8.7](translation-elaboration.md) derives type, layout, candidate and
  specialization decisions for the modeled interfaces. 8.8 must
  establish permissions, promotion, valid references and ownership,
  including which storage may outlive a call.
- 8.9–8.11 justify resolved compile-time choices, helper instructions and
  [normalized project inputs](translation-projects.md).
  8.12–8.13 must connect production parsing, dispatch, rendering and
  delivery to these semantics across all valid sources. Native stack
  exhaustion, external library internals and foreign behavior are outside
  this model. The tests against the installed compiler are separate evidence.

## Regression checks

The [Lean fixtures](../../tests/translation_invocations.lean) exercise
invalid signatures, status routing, omitted arguments, frame retirement,
mutual recursion and callback changes. Deliberate changes to the target
redirect a callee, transpose moves, reload the callback too late, drop
a deferred write, swap the result positions or snapshot a promoted
tuple too soon. Each changes an expected observation.

The [Python tests](../../tests/test_translation_invocations.py) generate
341 named argument sequences and 112 loop and recursion combinations.
Their independent expectations include entry and reply order, return
values, live generations and the visible cell written by cleanup. A
separate 22-case matrix checks the names and defaults of the callback
type before and after reassigning it to a different implementation.
Native programs exercise checked, assertion-disabled and optimized unchecked builds,
cold and warm emission, direct Odin where syntax is shared and source
locations on invalid calls.

```sh
python3 tools/test_compiler.py --match '^tests\.test_translation_invocations\.'
python3 tools/check_vet_proof.py
python3 tools/translation_gate.py check
```
