# Two exact read envelopes

[PeakReads](../RCompress/Formats/Brotli/Snapshots/PeakReads.lean) uses the same twelve states as the counting program. Instead of adding child masses, add the local read fee to each child's worst continuation and take the largest value. The zero-length row is all zeroes. The upper-bound proof chooses the actual next child and uses the inductive bound on its suffix.

There are at most five child scores per state. The abstract cost is linear in length when arithmetic and transition formation are bounded. Peak reads in each direction are a projection onto one objective. Neither the sum of these maxima nor a shared witness should be assumed attainable without an additional argument.

[MJMaxStudy](../Experiments/MJMaxStudy.lean) checks both maxima against all canonical mask witnesses through length ten in [MJMax](Data/MJMax.csv). Separate columns count how often each maximum and their intersection occur. Reproduce with `lake exe MaskPeakStudy MJMax | cmp - Research/Data/MJMax.csv`.
