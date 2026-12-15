# A canonical suffix order

## When is it safe to discard a continuation?

The [profile](DirectReverseCarry.md) (P,R) represents a price P
or P−1. If one P is smaller, the worse case for that summary
still ties or beats its rival. At equal P a larger R has a
superset of the saving occupancies. Conversely closed occupancy
tests the price. If prices tie but the proposed replacement has
less room, test the competitor's positive threshold itself.
`exact` in [ReverseOrder](../RCompress/Algorithms/Waves/ReverseOrder.lean) proves this characterization. `unique`
shows the representation is canonical and `Better.prepend`
preserves comparison after a common earlier operand.

For every R below w, the operation word consisting of a read
at distance R+1 followed by n distance-one reads realizes
(n+1,R). These are active operand tests with sufficient initial
history. They do not require that an individual one-byte copy
be a legal format match. `erased` supplies a byte-equivalent
price tie where prepending a literal distinguishes the charges.
Thus a DP that stores only closed prices risks losing an optimum.
For a constrained earlier parse space there may be additional
safe comparisons.

## Replay

[DBackOrderStudy](../DBackOrderStudy.lean) generates all profiles of prices one through five at
twelve widths. It compares 111,225 ordered pairs of the 805
summaries within their respective width groups to every
incoming occupancy. There are 22,245 ties on closed price,
including equality. In 10,720 directions the first candidate
cannot replace the other. Reproduce [DBackOrder](Data/DBackOrder.csv) with `lake exe DBackOrderStudy | cmp - Research/Data/DBackOrder.csv`.
