# An installation that benefits the next block

[ReusedPair](../RCompress/Formats/Zstd/Templates/ReusedPair.lean) starts with empty tracks, installs the selected origin, then decodes the second section against that exact predecessor. The first last-block flag is false and the second is true. The second transition receives the full first output as prior history.

The construction exposes the gain from inheritance without assuming the pair beats storage. Both chunks must be within the block limit and inside the same sixteen-symbol interval. Compare the joint price against the best plain and coded alternatives before using it.

[KPTwoStudy](../KPTwoStudy.lean) compares equal-output frame lengths against paying twice for the same book in [KPTwo](Data/KPTwo.csv). Reproduce with `lake exe KPTwoStudy | cmp - Research/Data/KPTwo.csv`.
