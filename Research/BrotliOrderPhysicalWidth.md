# Transporting rank order through the page splitter

[ExactWidthSum](../RCompress/Formats/Brotli/Snapshots/Order/ExactWidthSum.lean) commutes the map of label positions through each array slice and identifies the physical page widths with the previous objective. The cumulative index stores one field per page. Its stride is monotone in the width sum, so a width optimum is also a directory optimum.

The payload is more delicate. A page ending the row can hold fewer labels than the others. Spending a larger width on that page can be cheaper than spending it on a full page. At five labels, four units of eight entries per page and 129 labels, the selected order took 35 bytes against a 24-byte optimum. Both costs count label data and endpoint storage only.

[MNRankStudy](../Experiments/MNRankStudy.lean) compares actual bytes against every small order with and without a short remainder. The cases in [MNRank](Data/MNRank.csv) explicitly retain the gap. Directory minimization alone gives no permission to claim unrestricted byte optimality. Reproduce with `lake exe OrderPhysicalStudy MNRank | cmp - Research/Data/MNRank.csv`.
