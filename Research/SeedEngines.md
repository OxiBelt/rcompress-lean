# Separate compact and full-capacity engine contracts

[ReachEngine](../RCompress/Algorithms/Seeds/ReachEngine.lean) requires a copy theorem whenever the snapshot is staged, the positive distance fits policy and the current tape can supply it. The previous theorem assumed a base with the full window. This distinction is observable on a window of one, with one local literal, an empty base and a copy of length three.

[NEModeStudy](../Experiments/NEModeStudy.lean) enumerates legal distances at 150 configurations, with four positive lengths per distance. [NEMode](Data/NEMode.csv) also checks that the number of skipped calls equals the available legal distance count beyond the actual base, multiplied by four. Keep the separating implementation solely as a negative control. Future optimized engines need a proof or independent differential test for this stronger invariant. Reproduce with `lake exe SeedReplayStudy NEMode | cmp - Research/Data/NEMode.csv`.
