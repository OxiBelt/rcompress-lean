# Bound the final scan by the smaller representation

[SparseDecision](../RCompress/Formats/Zstd/Templates/Schedule/Robust/SparseDecision.lean) checks the logical active count and chooses a scan. The equality case may use either list. Unsupported states have zero benefit. The fold accepts duplicates and resolves tied winners independently of the traversal order, so this choice does not affect the final recommendation.

Count E while generating proposals. A bounded implementation can stop recording keys after the dense threshold and then scan all states. The list prototype recomputes this count. Limit the claim to score visits and model bookkeeping separately.

[KRCutStudy](../KRCutStudy.lean) compares both scans on identical profiles in [KRCut](Data/KRCut.csv). Reproduce with `lake exe KRCutStudy | cmp - Research/Data/KRCut.csv`.
