# A two-sided prefix proposal

Construct the [feasible-side book](PrefixCapacityPass.md)
and the optional [overfull-side repair](PrefixReverse.md)
at the same price threshold. Complete both when possible.
Retain the lower weighted cost with the original
proposal first on ties.

[BidAlternative](../RCompress/Algorithms/BidAlternative.lean)
proves completeness and the earlier book's augmented
price condition. [TwoSidedBid](../RCompress/Cost/TwoSidedBid.lean)
proves that every result keeps the previous strict
error bound and is no worse than either available
choice. The cost of an overfull trial plus the
rounded-up slot correction supplies another exactness
test. This comparison excludes header prices.

## Two sharp tests

On the [adverse family](PrefixBidSharp.md), the
overfull book needs one slot. Its final leaf can
move to the maximum depth to release that slot at
a cost of two bits. The earlier certificate proves
that every feasible competitor needs at least two
bits. [CombRepair](../RCompress/Cost/CombRepair.lean)
proves the combined method is exact for the entire
family, removing the previous M−b loss.

This success is specific to the family. With weights
[1,6,12,12] and maximum depth three, the first feasible
slot price is 48. Both paths together achieve only
62 bits. The alternative [3,3,2,1] costs 57. It is
complete and satisfies every local test at 48, so
no feasible competitor costs less. The kernel checks
both prices and the optimality argument in
[PriceCorrection](../RCompress/Experiments/PriceCorrection.lean).

## Sweep and implementation limits

Run `lake exe PFixStudy` or append `--quick` for the
[short sweep](Data/PFixQuick.csv). The [full sweep](Data/PFix.csv)
uses depth caps three through five, three through seven
symbols and integer frequencies starting at one. Upper
limits are twelve up to four symbols, seven for five
or six symbols and five for seven symbols. The separate
adverse inputs cover depth caps 3 through 32.

Over 705,135 small histograms there were 49,614 strict
improvements to the first path and 19,794 misses of
the true optimum. The largest remaining gap was five
bits. Sorting by descending frequency before evaluating
the combined method reduced the number of misses to
9,032. The number of profiles missed by both also
equaled 9,032. Sorting adds another cost and the
frequency order and symbol order must be distinguished
when scattering widths back to symbols.

Reuse the bisection result across both construction
passes. Skip the other proposal whenever the feasible
one is certified exact, unless header or another cost
depends on tie choices. Reference evaluation of two
total functions can repeat the same pure work.
An implementation can instead share the initial two
vectors and compare the completed prices in the same
traversal that emits the widths.
