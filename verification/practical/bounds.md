# Bounded ownership checks

[Roadmap](../phase3/practical-roadmap.md) · [Enumerator](bounded.py) · [Regression tests](../../tests/test_practical_bounds.py)

Step 6 asks two finite questions about checked functions. Both start with two
distinct owned two-element slices of integers. Both arms of one Boolean
branch are reachable. Arm choices are independent, including identical arms.
Only the valid programs run. Invalid function bodies go through ordinary
compilation with an empty main procedure.

| Family | Choices | Functions | Accepted | Rejected |
| --- | --- | ---: | ---: | ---: |
| Read a view | 8 × 8 arms, 4 calls, 2 cleanup forms, 2 exits | 1,024 | 256 | 768 |
| Transfer a named result | 10 × 10 arms, 2 exits | 200 | 32 | 168 |
| Total | | 1,224 | 288 | 936 |

For a read each arm selects the surviving allocation, selects either allocation
as the view backing and takes a whole header or a tail. The arm deletes the
other allocation. Read directly, through a callback argument, through a generic
forwarder, or through a runtime selection. Clean up the survivor explicitly
after the read or register deferred cleanup before it. Read and return in
each arm or after their join. The oracle evaluates each path separately by
backing identity. Exactly four choices per arm are live. The two outputs
distinguish first and last element and the two allocations where possible.

For a transfer each arm chooses the result owner and one of five actions.
Do nothing, delete either allocation immediately, or defer deletion of either.
A normal exit must release the unreturned allocation and preserve the returned
one. Exactly four choices per arm satisfy both. Return explicitly in each arm
or via a bare return after the join. The caller reads the result and frees it.
For a rejected case check the complete set of predicted diagnostics. Missing
cleanup belongs on the original binding. A released read or return belongs on
the use. The checker must report every required site and no extra errors, even
when one path introduces more than one problem.

The standalone comparison uses 76 batches per profile of at most 20
functions, separated by expected outcome. The [release runner](replay.md)
uses three positive and 18 negative batches per profile for the same cases.
Run both inputs for every accepted function. Check a cold and warm
history with the normal compile-time policy. Reproduce with
`python3 -m verification.practical.bounded run "$D/bounded.json"` and
`python3 -m verification.practical.bounded verify "$D/bounded.json" --raw "$D/bounded.jsonl"`.
The fast sample uses the first and last function in each outcome group.

## Boundary

A third owner or branch, a second deletion in one transfer arm, nested
callback forwarding, data-dependent slice offsets, growth and loops are
outside these products. Dedicated loop regressions check a one-iteration
exit and a second iteration, with both source orders and explicit continue.
They do not add to the exhaustive counts. The tests leave the existing
analysis limits intact. In particular, a two-way join can keep both paths
when the same binding identifies the whole surviving owner in each arm.
Additional alternatives still widen. A proof that a view is readable does
not authorize its deletion.

## Issues found

* If the two arms released opposite owners, the join could merge their
  lifetimes while retaining a single cleanup target. This could reject a
  correct shared defer followed by a read through a view. The checker now
  retains the two complementary owner states within its existing allowance.
* A known-length loop could take only the first continuing state. A branch
  that stored an allocation at a runtime index and forgot to transfer it
  after the loop could escape diagnosis. In the opposite order a read
  after release could be missed. The final iteration now keeps every
  continuing state. Earlier iterations merge all continuations into the
  next loop head. Tests vary arm order, explicit continue, whether the
  caller receives the array, and the site of the next read.

See [the release report](bounded.json) for the per-family and per-mode
outcomes. A successful complete campaign accounts for 2,880 executed
two-route functions and 9,360 rejected functions, including repeated
profiles and cache histories.
