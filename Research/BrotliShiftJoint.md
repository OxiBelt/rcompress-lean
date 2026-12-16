# Individual solvability does not imply a common shift

[QueryComposition](../RCompress/Formats/Brotli/Scalars/QueryComposition.lean) relates the list of group constraints to the whole-word action. For first-only mode the unshifted suffix must agree exactly. Unequal group counts also reject.

To change [0,0] into [1,2], a parameter would need two distinct residues modulo 128. To change [0,192,0] into [1,192,2], the second group forces low eleven bits equal to 2, contradicting the required low seven bits equal to 1. [LTMergeStudy](../LTMergeStudy.lean) enumerates the full mixed grid in [LTMerge](Data/LTMerge.csv), with only sixteen compatible wider deltas for each smaller delta. Reproduce with `lake exe LTMergeStudy | cmp - Research/Data/LTMerge.csv`.
