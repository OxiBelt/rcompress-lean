# Minimal constant-distance operand runs

## A minimal representation within one match

Let n > 0, d > 0 and c ≥ d. Write
q = min(⌊c/d⌋−1, ⌊(n−1)/d⌋). The maximal period rule spells
q full runs of length d with distances d,2d,…,qd and one
final run of length n−qd at distance (q+1)d. This is valid for
a short tail, a very long saturated tail and an exact multiple
of d. The empty input gives no runs.

[ShortcutBands](../RCompress/Algorithms/Waves/ShortcutBands.lean) proves `atIndex` by locating each byte in the ramp or
tail. `exact` gives list equality with the original address
formula, and `valid` proves positive counts and the distance
bound. There are at most min(n,⌊c/d⌋) runs. For the total
mathematical function when c < d, the unchanged original
distance is retained. The history policy must reject this
case before execution.

The map from nonempty runs to their distinct distances is
injective in the constructed list. Any equal expansion has to
contain every one of those distances at least once.
`minimal` uses that subset argument. This does not exclude a
smaller representation with a periodic opcode or merging
equal runs from adjacent tokens. These are executor operands,
never instructions to emit short matches on a wire.

## Checks and tradeoff

[WBandStudy](../WBandStudy.lean) compares an independent adjacent-change count and
the exact byte program across 27 distances, eight limits and
54 lengths. The grid has 517,320 operands and 34,246 runs.
In 337 nonempty cases the counts agree one for one. At unit
distance and a long available history a run array could cost
more memory than the original list. Stream runs or choose a
direct formula when setup dominates. Reproduce [WBand](Data/WBand.csv) with `lake exe WBandStudy | cmp - Research/Data/WBand.csv`.
