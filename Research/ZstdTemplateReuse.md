# Prioritize exact tree reuse when compatible

[ReuseFirst](../RCompress/Formats/Zstd/Templates/ReuseFirst.lean) identifies the predecessor and then checks membership. The entire stream price depends only on n and layout. This removes the origin from the comparison between reuse and fresh installation. Even if another origin would have a cheaper fresh tree, the full tree charge is avoided by reuse.

This is a local dominance rule between these paired plans. A raw or run-length section may cost less. Replacing the current book can also help future blocks. Keep both effects outside the local claim.

[KPReuseStudy](../KPReuseStudy.lean) includes absent predecessors and an outlier for each prior tree in [KPReuse](Data/KPReuse.csv). Reproduce with `lake exe KPReuseStudy | cmp - Research/Data/KPReuse.csv`.
