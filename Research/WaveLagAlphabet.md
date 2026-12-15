# The exact observable alphabet of a cached jump

## Cached values have a weaker contract than fresh values

Let a = 2^j. The uncompressed lag x is at least min(W,a)
and at most W. A future query adds an age d that is itself at
least a and returns min(W,d+x). If d+a ≥ W, the lookup is
omitted under the [history rule](WaveRollingLimits.md). Thus
only x up to W−a is distinguished. When W ≤ 2a there are no
queries. Otherwise save

    index = min(W−2a,x−a).

On a read, add a to the index and perform the usual saturated
sum with d. Never use this **cached** value as the fresh
current jump when its unsaturated magnitude is still needed.

## Exact information requirement

[LagAlphabet](../RCompress/Algorithms/Waves/LagAlphabet.lean) defines equivalence as agreement for all numerical
queries allowed by that rule. Testing at d = a alone separates
distinct indices whenever queries exist. Every index has a
representative. `exact` proves necessity and sufficiency for any
numbered cell space. `minimum` gives the fixed bit count, and
`admits` characterizes the valid images of the bit-vector codec.
A single-value alphabet takes zero bits.

These are independent cells with no other state available to the
reader. The proof does not rule out correlations among cells,
recomputation, restricted reachable inputs, or age-dependent
encodings. The [age witness](WaveRelativeWitness.md) addresses
a different question about historical coverage.

## Evidence and costs

[WCodeStudy](../WCodeStudy.lean) explicitly builds each candidate's function table over
valid ages, removes duplicates and checks the count and every
fixed-width code. It covers 225 width and depth pairs and
971,199 observations. Reproduce [WCode](Data/WCode.csv) with `lake exe WCodeStudy | cmp - Research/Data/WCode.csv`. Width 64
needs 1,704 payload bits across all independent retained slots,
excluding cursors and unrelated state. Lean's physical storage
of an array of bit vectors can be considerably larger. A future
implementation should compare the benefit of dense packing with
the cost of extracting individual entries.
