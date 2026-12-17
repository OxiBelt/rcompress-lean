# The smallest support for one row

[ObservedMasks](../RCompress/Formats/Brotli/Snapshots/ObservedMasks.lean) asks a narrower storage question than the universal ordinal study. A known row needs to answer only the pairs occurring in that row. The exact paired-mask representation permits direct UInt64 equality when both words have the same length. Take the distinct image of the row's stamps. Each entry is necessary if the table must directly contain a representative for each attainable pair.

The logical count is independent of mask classification layout. It does depend on word data. Rebuild the mapping after changing the word source. Never infer identical original dictionary words from equal flags. For mixed lengths retain the length supplied by the word lookup.

[MKBookStudy](../Experiments/MKBookStudy.lean) compares actual integer stamps with a separate direct scalar flag image and both physical table layouts in [MKBook](Data/MKBook.csv). Counts of distinct entries are per length. Equal integers from two lengths have no implicit common interpretation. Reproduce with `lake exe PaletteDiscoveryStudy MKBook | cmp - Research/Data/MKBook.csv`.
