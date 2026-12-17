# Four fewer counter-scan stages

[ShortPrefixCost](../RCompress/Formats/Brotli/Segmentation/ShortPrefixCost.lean) counts composition of counter functions, selection of a counter digit and dependent scan stages. The tree height is the least h whose power of two covers the leaves. A leaf block of size four subtracts two from this height with natural-number saturation. The exact earlier scan counts then apply unchanged to the shorter list.

For any word of length at most 31 there are at most eight quartets, four merges, seven digit reads and five scan stages. The input classifier, logical table reads, unpacking, final gather and synchronization outside the prefix network are additional work. Eight flat reads or 24 split reads at length 31 could outweigh the saved compositions. This model cannot choose between them on a physical machine.

[MGWorkStudy](../Experiments/MGWorkStudy.lean) lists the counts separately in [MGWork](Data/MGWork.csv) through length 256. The extension beyond dictionary bounds checks the general height law. Reproduce with `lake exe BrotliSnapshotsStudy MGWork | cmp - Research/Data/MGWork.csv`.
