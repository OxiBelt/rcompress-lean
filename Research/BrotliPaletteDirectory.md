# A packed directory of minimum-width labels

[PackedLabels](../RCompress/Formats/Brotli/Snapshots/PackedLabels.lean) takes the completed stable stream, computes the number of significant bits in its largest label and packs all labels at that stride. Every label in the feasible range occurs. This converts the maximum-label formula to the information bound based on distinct count. Empty streams and singleton supports use a zero-width payload, with explicit entry count.

Logical space for N entries of width w is ceil(Nw/8) bytes. The proof calls the earlier random-access field reader. It assumes the packed bytes were produced by this constructor. Imported metadata requires separate shape and index validation.

[MKPackStudy](../Experiments/MKPackStudy.lean) compares actual array sizes with the width formula for every built-in length in [MKPack](Data/MKPack.csv). The table of distinct masks is charged separately. Reproduce with `lake exe PaletteLayoutsStudy MKPack | cmp - Research/Data/MKPack.csv`.
