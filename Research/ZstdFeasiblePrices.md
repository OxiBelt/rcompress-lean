# Compare only feasible incoming shapes

## A separate terminal test

At position i the only zero-copy prefix has i literals
and all i are adjacent to the suffix. Compare the prices
at (i,0,i) directly. No earlier sequence will use the
resulting entropy class. The known raw payload cost of
the prefix is the same on both sides. For all other
[feasible triples](ZstdPrefixWitness.md), retain the
class-penalized comparison. Require equal terminal status
only if an earlier match is even possible, starting at i=4.

[FeasiblePrices](../RCompress/Formats/Zstd/Joint/FeasiblePrices.lean) proves transitivity, inclusion of the previous
[box order](ZstdPriceContext.md) and reduction to the
single direct comparison when i<4. The brute-force test
is an executable specification of this new relation.
It still loops over the box and masks impossible triples.

## Additional opportunities

[ZShapeTestStudy](../ZShapeTestStudy.lean) keeps the same 1,876 ordered candidate pairs as
the earlier comparison grid. The new test accepts 1,078
against 851. Of the 227 additional successes, 62 pass
across different raw or nonempty tags. This gain includes
both the new terminal comparison and the smaller active
set. Reproduce [ZShapeTest](Data/ZShapeTest.csv) with `lake exe ZShapeTestStudy | cmp - Research/Data/ZShapeTest.csv`.

For a fixed input there may be still fewer reachable
prefixes. Even the feasible-shape test can overcharge
the entropy penalty because it does not constrain the
precise number or symbols of earlier transitions.
