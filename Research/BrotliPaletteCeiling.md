# A conditional 9,440-byte upper bound

[PaletteCeiling](../RCompress/Formats/Brotli/Snapshots/PaletteCeiling.lean) takes the smaller of raw masks and the half-byte label bound rounded upward plus 128 representative bytes. At 2,048 entries per length all built-in rows saturate. Their counts are even, so the label allowance sums to 6,752 bytes. At most 21 nonempty rows add 2,688 bytes. Empty rows charge zero through the guard.

The kernel checks the population arithmetic and the implication from the support premise. The observed support is an executable check on the supplied dictionary. The type of an arbitrary standard-sized table does not compel that same content. When the premise fails the unconditional raw bound and the normal fallback still apply.

[MKTierStudy](../Experiments/MKTierStudy.lean) checks both tile layouts. It obtains the independent support by removing duplicates from scalar flag pairs, then compares the bound with the materialized banks in [MKTier](Data/MKTier.csv). Reproduce with `lake exe PaletteSharingStudy MKTier | cmp - Research/Data/MKTier.csv`.
