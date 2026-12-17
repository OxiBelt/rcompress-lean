# Prune the terminal merge from an exclusive prefix network

[TreePrefixes](../RCompress/Formats/Brotli/Segmentation/TreePrefixes.lean) contracts adjacent transition tables. If the last two positions are a pair, the final aggregate is discarded. Its start state still supplies the first output, and applying the pair's first table gives the second. Unpaired final positions retain their original summary.

The downward pass uses the first table at each pair with its incoming state. It does not construct another composite table. This distinction allows the model to charge full compositions separately from single-digit reads.

[MDTreeStudy](../Experiments/MDTreeStudy.lean) records the checks in [MDTree](Data/MDTree.csv). Reproduce with `lake exe BrotliLanesStudy MDTree | cmp - Research/Data/MDTree.csv`.
