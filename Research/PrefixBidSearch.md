# Finding the first feasible prefix price

[Independent depth choices](PrefixBidDepth.md) turn
each candidate slot price into a total demand. Fix
a depth cap b > 0, n positive frequencies with
2 ≤ n ≤ 2^b, and maximum frequency M. Consider the
integer prices from zero through 2^b M. The last
one always fits.

## Bisection

[BidSearch](../RCompress/Algorithms/BidSearch.lean)
searches a closed interval [L,H]. The price H is
known to fit. Either L is zero or L−1 is known not
to fit. Probe the lower midpoint. Keep it as the
new H when it fits. Otherwise use its successor
as L. A singleton interval needs no further test.
Both intervals strictly contract. The result carries
its number of probes, excluding any precomputed
upper-end certificate.

[FirstPrice](../RCompress/Prefix/FirstPrice.lean)
proves the returned threshold exact. A price fits
if and only if it is at least the returned price.
[BidCount](../RCompress/Cost/BidCount.lean) bounds
the number of passes by

```text
b + floor(log2 M) + 1.
```

Each full pass performs n local depth calculations.
The bound excludes the initial maximum and later
construction. Prices are sequentially dependent,
with a reduction available inside each probe.

## Avoiding general division

For p and f positive, let s be the nonnegative
difference of their integer logarithms, truncating
at zero. The logarithm of floor(p/f) is either
s or s−1 with the same truncation. Compare
f shifted left by s with p. Keep s when it fits.
Otherwise decrement s. Clamp the result to the
legal interval for depths. [BidCut](../RCompress/Experiments/BidCut.lean)
also handles p = 0. The chosen threshold and the
exact number of probes remain unchanged.

## Evidence

Run `lake exe PCutStudy` for the [exhaustive scan](Data/PCut.csv).
It covers 3,393 histograms with up to six symbols
and prices induced by weights 1 through 3, at depth
caps 1 through 5. The linear search used 55,442
probes compared with 18,429 for bisection, with
a maximum of seven bisection probes in this grid.
They found the same least feasible price. The
initial book left some capacity unused on 2,278
profiles.

Hardware-specific timing is open. The shift test can
use one precomputed logarithm per frequency and one
per step for the shared price. The list reference
does not model memory traffic or cache misses.
High precision and large multiplicities require
explicit integer-width checks. The next step is to
resolve ties to spend the remaining capacity.
