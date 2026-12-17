# Joint optimization over arbitrary period menus

[UnalignedMenu](../RCompress/Formats/Brotli/Snapshots/Order/UnalignedMenu.lean) starts with the unpaged book, so the set is nonempty. It suppresses unit zero duplicates and positive sizes covering the entire row. Such a page cannot cost less than unpaged. The guard accepts every remaining choice within the envelope, independently of the tail length.

This reference enumerates candidates and keeps a list of built rows until the minimum is selected. Space is therefore greater than the eventual retained payload and can grow with the number of tested periods. A prospective optimized scan should keep only an incumbent or price a candidate before emission, and must preserve the same comparison against the unpaged row.

[MPUseStudy](../Experiments/MPUseStudy.lean) uses units 1, 2, 3, 4 and 7, as well as unpaged. [MPUse](Data/MPUse.csv) checks the final selection on 1,185 decoded stamps. Reproduce with `lake exe TailLayoutsStudy MPUse | cmp - Research/Data/MPUse.csv`.
