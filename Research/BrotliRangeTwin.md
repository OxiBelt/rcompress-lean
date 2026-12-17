# Two reads at one scale for any positive unit

[TwinLookup](../RCompress/Formats/Brotli/Snapshots/Order/TwinLookup.lean) chooses the largest power of two at most the current period. The two equal-width spans cover the desired interval with no gap. They overlap by 2w−u groups. The identity for overlapping keys removes the duplicate contribution and works at truncated final pages as well.

When scanning increasing integer units the current scale can be carried explicitly. Only the boundary at twice the current scale requires building another level. This removes a per-query logarithm and eventually removes the need for a fully resident sparse table.

[MRCoverStudy](../Experiments/MRCoverStudy.lean) compares the carried scale with an independent integer logarithm and all page answers with direct chunk keys. See [MRCover](Data/MRCover.csv). Reproduce with `lake exe RangeMasksStudy MRCover | cmp - Research/Data/MRCover.csv`.
