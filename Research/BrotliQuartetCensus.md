# Exact numbers of observable four-byte behaviors

[TileCardinalities](../RCompress/Formats/Brotli/Segmentation/TileCardinalities.lean) forms an integer key by multiplying the paired exit code by 2²⁸ and adding the seven nibbles. The lower field bound makes equality of keys equivalent to equality of signatures. Canonical representatives cover the full image. The projection to exits is cross-checked by the earlier state-transition construction, which does not inspect the interior rows.

The two remaining counts are evaluated separately in the kernel, using the proved sort and support equivalence. The split replay trial used 2,237,432 KiB peak resident memory locally. Keep this check in offline table certification. A runtime implementation only needs a validated table.

[MFExactStudy](../Experiments/MFExactStudy.lean) recomputes class populations from the 625 samples in [MFExact](Data/MFExact.csv) and requires the weights to sum to 625. Using the product of the marginal cardinalities as a lower bound would overcount the attainable pairs. Reproduce with `lake exe BrotliTilesStudy MFExact | cmp - Research/Data/MFExact.csv`.
