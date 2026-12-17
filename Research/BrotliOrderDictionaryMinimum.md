# A minimum across stored mask tables

[AlphabetBridge](../RCompress/Formats/Brotli/Snapshots/Order/AlphabetBridge.lean) compares the complete resident arrays. Uniformly packed representatives have a permutation-invariant size. The ranking bridge rewrites the remaining charge in terms of numeric IDs. The optimizer can therefore compare against every list containing exactly the observed mask values once each, independently of how a competitor obtained its order.

The minimum is conditional on the representation. Other directory schemes, bitplane dictionaries, nonuniform page lengths and variable-width codebooks are outside the competitor set. A different page period can also beat the fixed-period optimum.

[MNBookStudy](../Experiments/MNBookStudy.lean) physically constructs every competing table for one to six mask values at three periods and checks the selected reads. The byte comparison in [MNBook](Data/MNBook.csv) retains both the unpaged and exact paged costs. Reproduce with `lake exe OrderPhysicalStudy MNBook | cmp - Research/Data/MNBook.csv`.
