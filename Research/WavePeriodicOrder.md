# Periodic jumps preserve ancestor order

## Comparing ceilings

In a match at offset i the chosen extra hop count is
min(floor(C/d)−1,floor(i/d)) with truncated subtraction.
It cannot increase by more than one between i−d and i.
Increasing the ceiling C never decreases the count. [PeriodicOrder](../RCompress/Algorithms/Waves/PeriodicOrder.lean)
turns these arithmetic facts into the two hypotheses of
[chain order](WaveChainOrder.md).

If the new immediate edge does not skip an extra period, its
source is the original parent and the next jump is already
known to lie on the same chain. Otherwise i ≥ d, so the
previous token does not intervene in the local comparison.
The continuity inequality implies the required ancestry for
successive original neighbours. All of this holds across
arbitrary literal and match boundaries.

`monotone` preserves a legal ordered schedule at any larger
ceiling. `useful` compares the optimal weighted plans.
`covers` is the corresponding partial-order result. The
earlier byte proof and history preconditions are required
before using the result to decode. Increasing the ceiling
can increase actual live history and operand-generation
costs even when the scheduling price goes down.

## Checks and transfer

[WMonStudy](../WMonStudy.lean) sweeps consecutive ceilings on 48 combinations of
token patterns and menu widths. It reuses each previous
weighted plan on the next stream and checks price coverage
of the full preceding antichain. There are 126 strict changes
and all 3,176 prior prices are covered. Reproduce [WMon](Data/WMon.csv)
with `lake exe WMonStudy | cmp - Research/Data/WMon.csv`. This monotonicity permits searching for a
threshold. Computing the minimum useful history also requires
accounting for the original mandatory distances.
