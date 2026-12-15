# Exact ranks and a sharp square-root bound

## Two parts of the curve

Use the [normalized costs](WaveQuotientPrices.md)
F(k) = max(M,⌈N/k⌉), where N,M > 0. Let s = ⌊√N⌋,
j = min(s,⌈N/M⌉). Positions one through j are strictly
descending because a < s implies a(a+1) ≤ N and the
floor is reached only at ⌈N/M⌉. After j either the floor
has been reached or the quotient can drop by at most one.

To see the latter take a ≥ s and q = ⌈N/(a+1)⌉. Then
N < (a+1)² and q ≤ a+1. If q ≤ a,

    N ≤ q(a+1) ≤ (q+1)a.

If q = a+1, integrality sharpens the square bound to
N ≤ (a+2)a, giving the same result. This seam case is why
rounding an informal derivative bound would be insufficient.

## Exact count

[QuotientRanks](../RCompress/Algorithms/Waves/QuotientRanks.lean) counts k records when k ≤ j, including zero for the
empty range. Otherwise it counts j+F(j)−F(k). `advance`
proves the count increases precisely at the first key or a
strict decrease. `count` identifies the result with a dense
filter. `root_bound` gives 2s+1, using F(s) ≤ s+2 in the
unsaturated case. `extremal` attains this at N=s(s+2), M=1
and limit N, for every positive s. The formula uses an integer
square root once per curve and a constant number of integer
operations per subsequent rank query. This bound counts terms,
without treating arbitrary-width division as fixed time.

## Replay

[WRankStudy](../WRankStudy.lean) tests every N from 1 to 624 with nine floor controls.
It checks the running record count at each prefix through N+1,
then checks the dense terminal filter and the maximum for each
square range. 1,766,232 prefix queries cover 1,760,616 positive
keys yielding 117,889 records. Reproduce [WRank](Data/WRank.csv) with `lake exe WRankStudy | cmp - Research/Data/WRank.csv`.
The largest tested grid has 49 distinct fees. Ties in unrelated
hardware prices are outside this scalar issue model.
