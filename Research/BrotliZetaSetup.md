# Memory-constrained selection with workload frontiers

[SetupMode](../RCompress/Formats/Brotli/Snapshots/Order/SetupMode.lean) tests direct scanning, a complete byte grid and a complete word grid. The latter two have the same work formula and distinct memory and capacity limits. Prefer the narrow feasible width when a grid saves work. Equality favors scanning because its extra counter payload is zero. Fall back to scanning if both tables fail the width or space tests.

This is a constrained decision for one rate vector and one workload. The model excludes any rate distinction between word and byte operations. The stored page masks, optimizer and output are outside the extra budget. The frontiers project onto modeled work and additional counter bytes since the selected order and final representation are unchanged. Native execution could reorder the tradeoffs.

[MOChooseStudy](../Experiments/MOChooseStudy.lean) independently enumerates feasible modes and filters dominated points at each cap. [MOChoose](Data/MOChoose.csv) covers the exact capacity changes at 255 and 256 pages and at 65,535 and 65,536 pages. Reproduce with `lake exe ZetaSetupStudy MOChoose | cmp - Research/Data/MOChoose.csv`.
