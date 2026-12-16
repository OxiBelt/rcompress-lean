# Prepend a probe to a ranked suffix

Suppose m samples remain and key j is next. Remove every sample
that succeeds at j. For the rest let the child ranks have maximum
R and sum T. The new pair is (1+R,m+T) when m is positive, and
the peak is zero when there is no sample. Empty lists and
assignments that never succeed are included in the statement.

[ProbeTransfer](../RCompress/Algorithms/Waves/ProbeTransfer.lean) derives the recurrence from the definition of the first
hit by induction over the samples. The new coordinates are
monotone in the child coordinates. Prefix extension therefore
preserves weak dominance even if it collapses several prices.

[JTransferStudy](../JTransferStudy.lean) takes all assignments, the order-sensitive subset,
singleton inputs, the empty set and a positive-fee subset.
It checks the transfer against directly evaluating the order
beginning with j. Reproduce [JTransfer](Data/JTransfer.csv) with `lake exe JTransferStudy | cmp - Research/Data/JTransfer.csv`.
