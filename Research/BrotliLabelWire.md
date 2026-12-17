# A three-byte descriptor for each label page

[FieldDirectory](../RCompress/Formats/Brotli/Snapshots/Pages/FieldDirectory.lean) records the page period and logical row count separately from the byte arrays. A successful build gives the same page sequence as independent compression of the slices. The verified bit reader can extract any live label, since the stride times one more than its within-page index fits the stored bits.

The three-byte cost covers the directory array alone. The exact byte formula adds each packed label block and excludes the outer record containing count, period and two array references. The metadata belongs to an internal lookup structure and changes no compressed stream.

[MLLoadStudy](../Experiments/MLLoadStudy.lean) uses all-zero, periodically increasing and scattered labels, including single-label pages and partial tails. It compares both the physical byte count and every position with a direct array in [MLLoad](Data/MLLoad.csv). Reproduce with `lake exe LabelPagesStudy MLLoad | cmp - Research/Data/MLLoad.csv`.
