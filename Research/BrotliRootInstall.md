# A bounded installer using root prices

[MaskInstall](../RCompress/Formats/Brotli/Snapshots/Order/MaskInstall.lean) forms ranks for initialization, runs the search on masks and emits a book from its final proposal. The capped support scan precedes any subset allocation. Inputs exceeding 32,768 positions bypass support construction. A final comparison with raw storage still bounds retained payload.

Since the winning proposal is unchanged, there is no storage penalty on successful rows. The cost question concerns how much speculative gathering occurs, which can be evaluated separately from the read interface.

[MTInstallStudy](../Experiments/MTInstallStudy.lean) varies the support, row length and spill path. Both schedules are compared with the rolling reference and with every original stamp in [MTInstall](Data/MTInstall.csv). Reproduce with `lake exe RootLoopStudy MTInstall | cmp - Research/Data/MTInstall.csv`.
