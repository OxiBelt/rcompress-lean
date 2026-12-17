# Preserve every capped optimum through the reduction

[FrontierReduction](../RCompress/Formats/Shared/Search/Trade/FrontierReduction.lean) lifts coverage through both solver stages and reconstructs the compact assignment against the original fee function. It uses the existence of the all-scan fallback to eliminate the optional result when a concrete selector is needed.

Agreement is on all efficient bills, including those no linear weighting can reach. Two different assignments can realize one bill. A port should preserve the bill and minimum-ID semantics before relying on any particular policy tie order.

[MAFenceStudy](../Experiments/MAFenceStudy.lean) records the checks in [MAFence](Data/MAFence.csv). Reproduce with `lake exe BrotliLimitsStudy MAFence | cmp - Research/Data/MAFence.csv`.
