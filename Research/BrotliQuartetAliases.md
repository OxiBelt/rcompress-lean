# Exactly 32 hidden final digits

[InvisibleDifference](../RCompress/Formats/Brotli/Segmentation/InvisibleDifference.lean) exploits an asymmetry. Shift gives the same request to classes 0 and 4. Ferment distinguishes them only if the last position can be a start under some incoming counter. With initial three digits a,b,c in input order this position is hidden precisely when a is below 2, b differs from 1 and c differs from 0. The local test has 2 × 4 × 4 solutions.

For a code of at least 500 apply the test to its low three digits. Subtract 500 on success. Each such reduction is sound. The 593 representatives cover the joint image of size 593, so they cannot leave any additional aliases. This rule gives an equality key with holes. Packing it to a contiguous range would take extra arithmetic with no fixed-width saving.

[MFCollisionStudy](../Experiments/MFCollisionStudy.lean) checks the reachability test and the equality rule at every prefix in [MFCollision](Data/MFCollision.csv). Codes 0 and 1 share an exit but differ on flags. Codes 0 and 125 exhibit the converse. These witnesses reject using either projection as a complete key. Reproduce with `lake exe BrotliTilesStudy MFCollision | cmp - Research/Data/MFCollision.csv`.
