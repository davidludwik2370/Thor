# Core 8.5 · Nested control flow, return values and cleanup

[Roadmap](translation-core.md#core-82813--cumulative-verification) ·
[Expressions](translation-expressions.md) · [Places](translation-places.md) ·
[Progress](translation-progress.md)

## What is proved

Take a resolved statement tree, a starting world and matching expression
implementations. Lower the tree to structured target instructions. The
target and source agree at **every observation depth**, including the
visible effects, memory, return values, jumps, faults and exit sites.
The result holds for arbitrary nesting. A loop can run forever.

For example, consider this fragment of a labeled loop.

```thor
outer: for i := 0; i < 2; i = advance(i) {
    defer mark(8)
    for j in 0..<1 {
        defer mark(5)
        switch route {
        case 0: defer mark(2); continue outer
        case 1: defer mark(2); break outer
        }
    }
}
```

Both transfers execute `mark(2)`, `mark(5)` and `mark(8)` in that order.
Only the continue reaches `advance(i)`. Neither transfer runs cleanup
registered outside the loop. That cleanup waits for its own scope to
exit. A defer that uses `#branch_location` sees the transfer that actually
leaves its scope. Once a boundary consumes a break, an enclosing scope
that falls through uses its own end location.

## Proof map

| Module | Source and target agreement |
| --- | --- |
| [Exits](../../proofs/ThorRegionExit.lean) | `unwind` relates lexical protection of a suffix to popping the target stack. `stacked`, `lifo` and `interrupts` cover nested cleanup and nonreturning actions. `located` preserves the triggering site. `nativeSnapshot`, `lateSnapshot` and `propagated` distinguish return protocols. |
| [Switches](../../proofs/ThorRegionSwitch.lean) | `selection` relates a row search to a flat sequence of tests and a final default jump. `switchWrite` composes first-match selection with 8.4 destination capture, result conversion and ordered stores. |
| [Loops](../../proofs/ThorRegionLoops.lean) | `fallthrough` enters the next physical arm without running its tests. `iteration` compares the source continuation with target back edges. `matchingContinue`, `matchingBreak` and `outerJump` isolate each transfer. `checkedVisit` and `noVisit` cover index narrowing. |
| [Statements](../../proofs/ThorRegionCode.lean) | `scheduled` proves agreement with any existing cleanup stack. `canonical` supplies the concrete 8.2–8.4 lowering, including expressions, assignments, places and compound updates. |
| [Histories and replacement](../../proofs/ThorRegionProof.lean) | `allDepths` equates histories. `more`, `unique`, `disjoint`, `outcome` and `complete` characterize finite outcomes and divergence. `ambient` and `contextual` lift validated local substitutions through arbitrary control contexts and active defers. |
| [Declarations](../../proofs/ThorRegionLocal.lean) | `declaration` connects the 8.1–8.3 initializer and scoped-owner interface to a statement continuation. `scope` agrees with the earlier lexical semantics. `infinite` proves that an always-true loop with an empty body never triggers its enclosing defer. |

### Control and result conventions

- A resolved defer wraps the remaining suffix of its lexical scope.
  A skipped branch registers nothing. A reached cleanup evaluates against
  the world at exit. A scoped binding carries the allocator captured on
  registration. An escaping initializer registers no new owner.
- A statement switch may fall through the whole switch on a miss. A
  required exhaustive selection traps on a fabricated unmatched value.
  The empty row has a lexical position for fallthrough, but becomes the
  automatic default only after every test misses. A subjectless switch
  uses a true selector. A result arm continues with its resolved consumer.
  For an entire assignment RHS, the bare `break` arm skips every store
  after the left-hand addresses have been evaluated. It leaves the
  surrounding loop active.
- A matching continue reaches the post statement before the next guard.
  A matching break skips the post. A typed index is converted only
  after a successful guard. The conversion remains checked when bounds
  checks and assertions are disabled.
- Explicit returns evaluate and convert their tuple before unwinding.
  A normal native return snapshots the tuple then. A Thor `fn` with an
  owned result samples the backed slots after user cleanup, including
  scalar siblings. A failed `or_return` writes the trailing status and
  preserves preceding named slots. Status handlers also route
  `or_continue`, `or_break` and panic. A nonreturning failure aborts the
  continuation. The model makes no promise of cleanup on a trap.

See the rules for [exit](../language-rules.md#eval-exit),
[defer](../language-rules.md#eval-defer), [locations](../language-rules.md#names-location),
[typed loops](../language-rules.md#loop-typed),
[switch results](../language-rules.md#switch-result),
[skipped assignments](../language-rules.md#switch-skip) and
[optional returns](../language-rules.md#optional-return).

### Divergence and substitution

Depth counts available guard checks per loop. Depth zero suspends at
the next guard, retaining the effects so far. The suspension leaves
pending cleanup alone. At greater depths the model starts again from
the same initial world. A settled observation is stable at every greater
depth. There are two ways to diverge. Every finite observation can
suspend, or a reached primitive can report divergence directly. The
latter settles the observation without completing execution. A completed
execution, including an abrupt exit or a fault, is incompatible with
either kind of divergence.

For substitution a local target rewrite must agree for all initial worlds
and depths at an empty cleanup boundary. Agreement includes pending exits
and the entire world, even where a final return value would hide a change.
The proof lifts that equality through pending actions, both sides of a
sequence or conditional, switch arms, loop bodies and posts. An arbitrary
rewrite still needs its own local equivalence proof.

## Assumptions and follow-up

This is a theorem over **resolved** operations. The proof takes the
lexical suffix, selected compile-time branches, end locations, label
identities, loop header and binder operations, return slots, types,
handlers, and ownership mode as inputs. A missing or invalid derivation
cannot certify a source file. The statement model uses the earlier
expression and store semantics and assumes corresponding primitive
operations agree. It does not infer a memory safety verdict.

- [8.6](translation-invocations.md) supplies the call interface from
  resolved bodies, including recursion, defaults, callbacks and cross-call
  result delivery. It reserves exit code 4 for a pending call observation.
- 8.7–8.8 must derive the layouts, permissions, owner and allocator
  behavior and promotion validity. The late snapshot proves which
  values get selected. It assumes their backing storage remains valid.
- 8.9–8.11 cover resolved compile-time requests, helper instructions and
  [project resolution](translation-projects.md) for normalized snapshots. 8.12–8.13 must connect these inputs and target
  instructions to production source, output and arbitrary combinations.

## Regression checks

[Lean cases](../../tests/translation_regions.lean) include changed labels
and locations, reordered or missing cleanup, premature snapshots,
duplicate selectors, altered case order, redirected defaults and
confusion between suspension and a primitive that diverges.
[The Python suite](../../tests/test_translation_regions.py) compares
both interpreters to an independent event oracle over 400 combinations
of trip count, exit kind, guard and depth. The same oracle supplies
expected event sequences for 56 terminating cases compiled and run
with Thor and directly with Odin. Additional native fixtures check
cold and warm emission, diagnostic sites, and runtime versus `#run`
tuple selection.

Run the focused tests locally with
`python3 tools/test_compiler.py --match '^tests\.test_translation_regions\.'`.
Run `python3 tools/check_vet_proof.py` for the accumulated proof audit.
