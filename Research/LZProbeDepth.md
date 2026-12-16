# Bound execution even on unseen query vectors

A scan order is a permutation of fee keys, which excludes the
header. When the first fee succeeds, the suffix bit can therefore
be checked once without repeating a prior observation. Remaining
keys are still distinct. Induction on the order proves that the
whole path is duplicate-free.

[ProbeDepth](../RCompress/Algorithms/Waves/ProbeDepth.lean) recovers the form of any retained tree from the candidate
list before the last prune. In both forms all observations are
among n+1 keys. This bounds the deployment path independently
of the size of the offline table or the workload on which the
strategy was selected.

[JDepthStudy](../JDepthStudy.lean) optimizes on empty, singleton and skewed sample lists
and then evaluates every possible assignment. Reproduce [JDepth](Data/JDepth.csv)
with `lake exe JDepthStudy | cmp - Research/Data/JDepth.csv`. Exact answers and the query bound hold off-sample.
The efficient workload score is conditional on the actual sample
list and prices used during training.
