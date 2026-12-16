# Reconstruct a payload-optimal literal book

[UnitGap](../RCompress/Formats/Deflate/Coupled/UnitGap.lean) reconstructs the vector by extensionality, using the
[two-leaf bound](DeflateTwoLeaves.md). For a byte i and literal
count n it consists of i zeros, a one, 255 − i zeros, a one,
then n − 257 zeros. This form includes the case i = 255 with
adjacent ones. The length and index equations are independent of
any compressor's choice of header.

An implementation can describe this book with two positions and
the transmitted count. Keep the trailing zero count available to
the width optimizer. Extra trailing widths may change how the
first distance entries are encoded. [KCGapStudy](../KCGapStudy.lean) checks every allowed
count and byte in [KCGap](Data/KCGap.csv). Reproduce with `lake exe KCGapStudy | cmp - Research/Data/KCGap.csv`.
