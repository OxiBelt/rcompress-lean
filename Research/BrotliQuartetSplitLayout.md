# A 1,215-byte split layout

[TileReadback](../RCompress/Formats/Brotli/Segmentation/TileReadback.lean) uses one byte from the code table and a separate mixed-radix address computed directly from the tags. They form a two-byte logical token. A token selects one of the 235 transition words and one of the 60 mask words. The latter read can begin before the transition rank returns.

The table stores 625 + 470 + 120 bytes of logical entries. Retrieving both results takes three indexed reads, two of them on a dependency chain. This accounting excludes classification, mask expansion, entry validation and runtime array representation. A future experiment should compare the mixed-radix arithmetic against the extra table traffic saved.

[MFReadStudy](../Experiments/MFReadStudy.lean) checks 6,875 selected masks and compares each projected summary directly with its scalar construction in [MFRead](Data/MFRead.csv). The executable uses default reads only behind proved legal indices. Reproduce with `lake exe BrotliTilesStudy MFRead | cmp - Research/Data/MFRead.csv`.
