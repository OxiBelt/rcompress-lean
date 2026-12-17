# A bounded exact solver for page widths

[CompiledRewards](../RCompress/Formats/Brotli/Snapshots/Order/CompiledRewards.lean) freezes a precomputed summary, then supplies its reward function to the UInt32 optimizer. The maximum score per step is bounded by the page count. The resulting label order both covers its alphabet and minimizes total width over the page sample, provided the declared alphabet covers each page.

The guards control this solver's resources. They leave the underlying compression grammar unchanged. For larger supports use the original raw-mask fallback, a smaller page-local problem, or an independent solver with its own resource proof. Even inside the admitted range the reference work can be substantial at a large page count.

[MNRewardStudy](../Experiments/MNRewardStudy.lean) includes zero pages and varying repetitions, checks the returned score equation and compares with factorial search where tractable. Rejected rows in [MNReward](Data/MNReward.csv) use zero counts as placeholders for unperformed work. Reproduce with `lake exe OrderPagesStudy MNReward | cmp - Research/Data/MNReward.csv`.
