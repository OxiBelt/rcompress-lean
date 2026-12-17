# Stream acceptance from mask-only order search

[MaskDecode](../RCompress/Formats/Brotli/Snapshots/Order/MaskDecode.lean) rewrites the frozen-row builder through installer equality. The stream theorems quantify over inputs, contexts and resource limits, with the same assumptions as the baseline representations. Neither success nor refusal depends on the order in which the mask lists are collected.

[MTReadStudy](../Experiments/MTReadStudy.lean) runs the ordinary dictionary and the repeated Shared bank at full capacity. Each mode checks 826 positions for each decoder under two output limits. The pool size in [MTRead](Data/MTRead.csv) repeats once per word length for comparison. The total concerns mask and book payload for one pool. Reproduce with `lake exe RootLoopStudy MTRead | cmp - Research/Data/MTRead.csv`.
