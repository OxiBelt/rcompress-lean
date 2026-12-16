# A legal no-growth replacement of a compressed weight field

[RewriteCost](../RCompress/Formats/Zstd/Huffman/Reduction/RewriteCost.lean) checks multiplicity explicitly. If the first count is zero, the original distribution needs positive residual mass to provide a second active symbol. Any fitted new suffix of that same mass also contains an active symbol. The slot bound follows from nonincrease in length.

Now keep the old two-state payload, replace the count bytes and re-emit the size tag. Monotonicity preserves the 127-byte inner cap. This proof compares against any original legal count spelling by invoking the prior minimal count writer. It does not require the competitor to have used that writer.

[KOTableStudy](../KOTableStudy.lean) checks serialized outputs and the byte identity of their payloads in [KOTable](Data/KOTable.csv). Reproduce with `lake exe KOTableStudy | cmp - Research/Data/KOTable.csv`.
