# Prove exact minimax regret for shared occupancy

Choose the shared test first when H ≤ nA. Otherwise test all
edges first. Combine the [upper bounds](LZProbeRegret.md) with
the [one-bit adversary](LZProbeAdversary.md). [ProbeMinimax](../RCompress/Algorithms/Waves/ProbeMinimax.lean) gives the
exact maximum and a direct comparison with every deterministic
competitor. This concerns additive excess over the least evidence,
with a charge per distinct key. It does not minimize total probes
on each input.

[JCompareStudy](../JCompareStudy.lean) enumerates the whole cube through eight edges at seven
weight pairs. The expensive-header reversal at n = 8 gives the
chosen strategy peak eight. The cheaper aggregate strategy has a
peak of 32. Reproduce [JCompare](Data/JCompare.csv) with `lake exe JCompareStudy | cmp - Research/Data/JCompare.csv`. No workload frequencies
are inferred from this exhaustive enumeration.

For a future port use this closed form when a deterministic
worst-case bound is the intended objective and correlations are
unknown. Actual price tables with shared fields can invalidate the
independence premise behind the lower bound.
