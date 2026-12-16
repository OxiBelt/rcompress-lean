# Counting the full distribution space with two rows

[HistogramSize](../RCompress/Formats/Zstd/Huffman/Alternating/HistogramSize.lean) sets C(0,k)=1 and C(m,0)=0 for m>0. For each positive m sum C(m−|x|,k−1) over all allowed signed choices x. This preserves the distinct contribution from −1. Only the preceding row is read. With capacity M and K slots the numeric recurrence uses O(KM²) additions and O(M) live row entries, ignoring natural-number bit costs. The list of summands is also linear in M.

The displayed multiple-symbol estimate subtracts K for the two positive masses studied. There are K placements for the sole nonzero count, which must consume the whole mass and terminate the list. The kernel result concerns the full mass census. The large numbers are computed in executable Lean.

[KMCensusStudy](../KMCensusStudy.lean) also compares direct enumeration through three slots in [KMCensus](Data/KMCensus.csv). Reproduce with `lake exe KMCensusStudy | cmp - Research/Data/KMCensus.csv`.
