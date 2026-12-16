# Compact occupied slots in increasing key order

[SkylineSorted](../RCompress/Formats/Deflate/Learned/SkylineSorted.lean) filters the optional array without reordering it.
Every emitted element has a physical index equal to its key.
The strict order of two array indices therefore gives the
required strict key order. The proof uses the original array
invariant to retain membership and coverage through compaction.

[JAscendingStudy](../JAscendingStudy.lean) reverses band endpoint lists and compares the surviving
keys with the full pairwise prune. Reproduce [JAscending](Data/JAscending.csv) with `lake exe JAscendingStudy | cmp - Research/Data/JAscending.csv`.
Distinct cells need not be incomparable. This is why the bank
alone can retain extra candidates while remaining a correct cover.

A future implementation may visit only occupied entries in
ascending slot order or carry validity bits through a padded scan.
An unstable gather which reorders them needs a separate ordering
step.
