# Project a workload onto its order-sensitive samples

Filter the workload to empty suffixes with some enabled edge.
Keep duplicates in their original order. Summarize the remaining
samples by the maximum and sum of first-success ranks. Compute
the fixed residual pair separately.

[ProbeWorkloads](../RCompress/Algorithms/Waves/ProbeWorkloads.lean) proves reconstruction by induction on the source list. At
each sample at most one of the two components in the
[penalty formula](LZProbePenalty.md) is nonzero. This explains
why adding the two peaks would generally overcharge the result.
Multiply the rank coordinates by A, take a maximum for the peak,
and add the totals.

[JWorkloadsStudy](../JWorkloadsStudy.lean) compares reconstruction with original tree scoring for
every order through five edges and five price settings. At n = 5
and 113 synthetic samples there are 58 order-sensitive cases.
Ranks vary on both axes. Reproduce [JWorkloads](Data/JWorkloads.csv) with `lake exe JWorkloadsStudy | cmp - Research/Data/JWorkloads.csv`. A zero
coefficient may make formerly distinct points equal. Prune again
after reconstruction.
