# Exact directory and data size for a short final page

[PartialSize](../RCompress/Formats/Brotli/Snapshots/Order/PartialSize.lean) first applies the full-page charge identity to the preceding groups. The last contributes exactly its rounded bit length, with no assumption of alignment. Relabeling commutes with splitting, and the header reads the sum of widths over precisely these same groups. The existing emitted-length theorem then identifies the formula with the two arrays. The empty case directly reduces to zero bytes.

For a future implementation, charge the directory for the sum including the terminal width, even when the terminal payload fits in one byte. Keep byte rounding at the tail separate from rounding across all directory entries. Combining the two roundings can change the selected winner.

[MPAddressStudy](../Experiments/MPAddressStudy.lean) checks cyclic order permutations and independently loads every emitted field. [MPAddress](Data/MPAddress.csv) concerns ordinal fields only. Book storage is included separately. Reproduce with `lake exe TailSearchStudy MPAddress | cmp - Research/Data/MPAddress.csv`.
