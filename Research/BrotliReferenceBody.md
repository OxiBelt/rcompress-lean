# Execute the static copy with its transformed extent

[DictionaryBlock](../RCompress/Formats/Brotli/Reference/DictionaryBlock.lean) subtracts the empty history, LZ prefix and one-based distance origin to recover the static ID. It then uses the actual source relation to construct the transformed copy and ends the block at the resulting byte count.

The first two four-byte entries in [LUCopy](Data/LUCopy.csv) from [LUCopyStudy](../LUCopyStudy.lean) each produce six bytes. This is why the command length and output extent must be kept distinct. Empty transform results can exist, but cannot by themselves fill a positive final block. Reproduce with `lake exe LUCopyStudy | cmp - Research/Data/LUCopy.csv`.
