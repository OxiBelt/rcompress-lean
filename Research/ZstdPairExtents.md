# Separating structural cuts from payload legality

[FourLengths](../RCompress/Formats/Zstd/Huffman/Pairs/FourLengths.lean) records only byte concatenation and four lengths in the split witness. Every slice includes its own end byte, even when the corresponding literal count is zero. Given the known total, take the first three payload slices at width L(ceil(n/4)) and assign the residual bytes to the fourth.

Keeping this structural premise separate avoids assuming a valid stream in a validator. Use sufficiently wide checked arithmetic before forming native slice offsets. Enforce the outer block bound even when a jump would fit.

[KLLayoutStudy](../KLLayoutStudy.lean) reports the final inclusive index of each range in [KLLayout](Data/KLLayout.csv). Reproduce with `lake exe KLLayoutStudy | cmp - Research/Data/KLLayout.csv`.
