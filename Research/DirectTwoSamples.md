# Two samples decide universal transfer dominance

## Pick the endpoints asymmetrically

For a fixed length n, width w and history limit c compare
a proposed distance x with incumbent y. Let Dx and Dy be
their first-period capacities. Compute the [charge split](DirectTransferShape.md)
of one side using the backward update at empty suffix.

* If Dx ≥ Dy, test the ends of y's charge levels, at
  max(1,Ry) and w. An empty first interval adds a harmless
  check at 1.
* Otherwise test the starts of x's charge levels, at 1
  and Rx+1. The same position can serve both tests.

At each sample use the [whole-match jump](DirectPeriodJump.md)
with the same incoming occupancy and compare counts, then used
lanes. `exact` in [TwoSamples](../RCompress/Algorithms/Waves/TwoSamples.lean) applies the appropriate endpoint lemma
to every position of each level. Necessity is immediate since
the test positions are themselves in [1,w]. This gives a fixed
number of arithmetic operations regardless of w or n.
It is insufficient to check just the closed occupancy.
`notJustClosed` supplies one witness.

## Comparison

[PTwoStudy](../PTwoStudy.lean) reuses the grid of [the sufficient test](DirectGraphEnvelope.md)
without relying on its answer. There are 126,942 safe directions
out of 185,220. All 421 previously missed directions are
recovered. The first test alone would accept 23,618 unsafe
directions and the second alone 117. Counting distinct sample
positions per comparison gives 349,768 versus 3,311,136
full-domain positions. Reproduce [PTwo](Data/PTwo.csv) with `lake exe PTwoStudy | cmp - Research/Data/PTwo.csv`.
These are domain sizes. The Boolean tests short-circuit
and an implementation may want to cache the split, so they
are not executed instruction totals.
