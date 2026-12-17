# Collapse single-rank groups to conditional extrema

[DictionaryFrontiers](../RCompress/Formats/Shared/Search/Trade/DictionaryFrontiers.lean) uses T=1. Posting has WQ query operations, identical to the complete direct scan in this cost model, and incurs additional writes and storage. With the shared setup already paid the projected route has Q query operations for positive W. Zero populations and zero projected extents have zero cost.

The comparison is specific to these normalized charges. An implementation with unequal event costs, an early-stopping scan or a different storage layout should re-establish the componentwise inequalities.

[MABankStudy](../Experiments/MABankStudy.lean) records the checks in [MABank](Data/MABank.csv). Reproduce with `lake exe BrotliLimitsStudy MABank | cmp - Research/Data/MABank.csv`.
