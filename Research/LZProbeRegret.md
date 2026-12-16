# Bound the cost of choosing the first test

Regret is the excess of distinct-key cost over the
[hindsight optimum](LZProbeMinimum.md). Use an additive gap
because a denominator can vanish. Occupancy-first consults the
header and stops if it is false. The full edge-first pass can omit
the header only if every edge is false.

[ProbeRegret](../RCompress/Algorithms/Waves/ProbeRegret.lean) proves the two upper bounds and identifies circumstances
where paying for all keys exposes the full regret. A live suffix
with no enabled edge makes the shared observation redundant.
A dead suffix with an enabled edge makes every individual
observation unnecessary in hindsight.

[JRegretStudy](../JRegretStudy.lean) records maxima and sums separately. On ten independent
edges with unit weights the sums are one and 10,239 across 2,048
assignments. The two maxima are one and ten. Reproduce [JRegret](Data/JRegret.csv) with
`lake exe JRegretStudy | cmp - Research/Data/JRegret.csv`. This comparison keeps the complete edge-first pass as a
baseline. A different ordering may stop partway through those keys.
