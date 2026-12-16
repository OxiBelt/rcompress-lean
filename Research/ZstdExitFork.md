# Two continuations force opposite exit choices

[ConflictingExits](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ConflictingExits.lean) takes B then C from the [nested counterexample](ZstdNestedRegression.md). If the committed exit is 239, append C. Otherwise append A. The necessary single-block continuation costs at least 41. The oracle that knew the continuation selects the compatible tied prefix, then pays 27.

The proof allows every legal prefix path, including a deliberately more expensive one. The future is optimized after the commitment. This is an adversarial deterministic model. It does not give an expected loss for a random process or a lower bound on algorithms allowed to defer the last decision.

[KRConflictStudy](../KRConflictStudy.lean) records separate prices for both suffixes in [KRConflict](Data/KRConflict.csv). State 241 in these tables denotes no installed book. Reproduce with `lake exe KRConflictStudy | cmp - Research/Data/KRConflict.csv`.
