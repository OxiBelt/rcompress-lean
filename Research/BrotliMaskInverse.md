# Exact inversion without a mask list

[MaskUnrank](../RCompress/Formats/Brotli/Snapshots/MaskUnrank.lean) recovers a child and its residual ordinal. Recurse with the remaining length decreased and prepend the head flags associated with the parent. For an empty word accept exactly zero. The induction uses child validity and indexed language equivalence to cover all successful and unsuccessful branches.

At most one descent is made per input position. With a sound table this replaces an exponential search with linearly many bounded branch groups. Producing the two lists also costs output space. Later proofs separate lookup traffic from assembling the masks and do not claim a specific machine execution time.

[MJReadStudy](../Experiments/MJReadStudy.lean) tests entries at every valid position and three positions outside the language. The column of additional witness checks in [MJRead](Data/MJRead.csv) samples every 37th code. Reproduce with `lake exe MaskRankStudy MJRead | cmp - Research/Data/MJRead.csv`.
