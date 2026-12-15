# A probe-free inverse for isolated copies

## Normalize before searching

Fix a single match of positive length n, distance d, one positive
width w and r substitution stages. Define

    M = ceil(n/w)
    N = ceil(n/(2ʳ d))
    k = floor(c/d) for a history limit c ≥ d.

The [one-mode optimum](WaveHistorySpectrum.md) is exactly
max(M,⌈N/k⌉). `product` uses the equivalence of the two integer
upper-bound tests for ⌈n/(ab)⌉ and ⌈⌈n/a⌉/b⌉.
`narrower` moves a minimum capacity to a maximum price.
These are equalities on naturals, so no fractional rounding model
enters the argument.

## Inversion

A budget b below M is impossible, including zero. Otherwise
⌈N/k⌉ ≤ b exactly when ⌈N/b⌉ ≤ k. The least possible distance
limit is d⌈N/b⌉. [QuotientPrices](../RCompress/Algorithms/Waves/QuotientPrices.lean) proves `affordable` and `least_spec`
against the existence of an admissible program and legal schedule,
including lower limits that cannot accommodate the original d.
Intersect the result with the actual permitted history before
using it. The permitting format may impose further constraints.

This is a constant number of integer operations once the parameters
are known. For finite arithmetic use division on positive operands
and 1+floor((n−1)/a) for positive n. Saturate reach products at n
when only their ceiling quotient is needed. Check bounds before
multiplying the final count by d. Logical history remains distinct
from memory traffic and allocation costs.

## Checks

[WQuotStudy](../WQuotStudy.lean) varies nine widths, five depths, seven distances and
twelve lengths, with nine budget probes per combination, including
repeated boundary controls. The 21,595 feasible results are
checked at the returned distance and its predecessor whenever
applicable. The 12,425 failures are below the width floor.
9,720 small cases are checked against the interval search with
a total of 18,447 schedule probes. Cases up to 2⁴⁰+7 are arithmetic
only. Reproduce [WQuot](Data/WQuot.csv) with `lake exe WQuotStudy | cmp - Research/Data/WQuot.csv`.
