# Exact inverse from prefix score to physical variables

[AnchorDecoding](../RCompress/Formats/Brotli/Snapshots/Order/AnchorDecoding.lean) sets the credit to 5B times W plus kW for B preceding groups, W the alphabet width and k equal to four or one. The earlier reward identity says that the score plus the weighted cost equals that credit. Subtraction cannot underflow under these hypotheses. Applying the two inverses therefore recovers the same point that would have required ranking every page.

Do not divide the reward itself or reconstruct a charge from an arbitrary truncated score. The packed score theorem and the correct number of preceding groups are prerequisites. At length at most 32,768, both adjusted credits stay below 2^17. The middle goal uses a different credit below 2^15.

[MTInverseStudy](../Experiments/MTInverseStudy.lean) evaluates prefix rewards independently for each enumerated order and compares the recovered point to ordinal reranking in [MTInverse](Data/MTInverse.csv). Reproduce with `lake exe RootChoiceStudy MTInverse | cmp - Research/Data/MTInverse.csv`.
