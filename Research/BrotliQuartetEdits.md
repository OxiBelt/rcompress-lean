# Applying starts to original bytes

[SafeTail](../RCompress/Formats/Brotli/Segmentation/SafeTail.lean) sends the recovered flags to two existing edit kernels. Ferment updates just the affected byte of each active unit. Shift stages edited fragments at the leaders, then gathers by owner. Both read the original unpadded source. The leading-unit shortcut skips quartet setup entirely when the transform targets just one unit.

This is an abstract parallel schedule. Lean lists and arrays give executable semantics for each stage. They do not supply a bound on native vector instructions, temporary allocation or shuffle throughput. A future implementation can retain the shortcut for short first-only requests and apply the full classification schedule to longer whole-word requests.

[MGMaskedStudy](../Experiments/MGMaskedStudy.lean) checks the tiled and hybrid engines independently against scalar application in [MGMasked](Data/MGMasked.csv), including partial units and the sign boundary of the Shift field. Reproduce with `lake exe BrotliSnapshotsStudy MGMasked | cmp - Research/Data/MGMasked.csv`.
