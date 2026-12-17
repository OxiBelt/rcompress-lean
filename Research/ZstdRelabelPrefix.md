# Keep the compressed blocks and trailer byte for byte

[PrefixRewrite](../RCompress/Formats/Zstd/Catalogue/Relabel/PrefixRewrite.lean) reads only a complete header, emits its minimum-ID alternative, and attaches the same remaining list. A grammar proof ensures this suffix has precisely the original blocks and trailer on a valid single frame. It does not require recalculation of the decompressed checksum. An invalid original checksum is not repaired by this operation.

[NIPatchStudy](../Experiments/NIPatchStudy.lean) varies zero and nonzero labels, checksummed and unchecked frames, and raw payload lengths through 255. [NIPatch](Data/NIPatch.csv) records cases where the new header expands as well as shrinks. The symmetric test grid happens to leave total bytes unchanged. A change in one direction cannot be applied without arranging compatible receiver selection. Reproduce with `lake exe RelabelHeaderStudy NIPatch | cmp - Research/Data/NIPatch.csv`.
