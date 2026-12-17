# Why the branch counts add

[DisjointTails](../RCompress/Formats/Brotli/Snapshots/DisjointTails.lean) strips the two leading flags and recovers the successor from the initial false runs of the tails. Consequently equal full pairs from two different children would expose two different arrivals. Within a child, removing the two known heads is a left inverse of insertion. Induction gives uniqueness over the entire list.

Coverage comes from the independent existence predicate on byte strings. Either duplicate removal or image counting alone could hide errors if it used the same transition model on both sides. The proof connects the two directions explicitly and supplies a list-cardinality comparison theorem.

[MIUniqueStudy](../Experiments/MIUniqueStudy.lean) encodes each pair temporarily as a little-endian natural of known width and checks uniqueness within the current arrival and length in [MIUnique](Data/MIUnique.csv). The minimum and maximum branch sizes show that the sublanguages can be quite unequal. Reproduce with `lake exe MaskLanguageStudy MIUnique | cmp - Research/Data/MIUnique.csv`.
