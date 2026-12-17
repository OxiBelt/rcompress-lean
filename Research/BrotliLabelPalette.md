# Separating the support table from local ordinal widths

[GroupedRow](../RCompress/Formats/Brotli/Snapshots/Pages/GroupedRow.lean) keeps a single representative table for a whole row. Pages differ only in the local width of their labels. Reading first locates an ordinal within the packed page, then indexes the common table. A page with a small maximum never pays for rarer high labels outside that page.

Short pages reduce exposure to outliers and increase the number of directory entries. On a frequently used layout, budget the dependent mask read and compare against direct UInt64 arrays. Byte counts in this study exclude those external storage and execution choices.

[MLMapStudy](../Experiments/MLMapStudy.lean) checks discovery, reversed and descending-frequency order at eight page sizes for all built-in rows in [MLMap](Data/MLMap.csv). The global unpaged representation costs 5,275 bytes. The best fixed choice under these trials has a 1,772-byte directory and ordinal total plus 291 representative bytes. The reference frequency comparator rescans its input, an offline cost addressed later. Reproduce with `lake exe LabelPagesStudy MLMap | cmp - Research/Data/MLMap.csv`.
