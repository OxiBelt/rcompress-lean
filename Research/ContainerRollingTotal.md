# Cancel intermediate transfer debt across the archive

[ArchiveTraffic](../RCompress/Formats/Container/Rolling/ArchiveTraffic.lean) combines the local inequality with the corresponding state after the first step. Induction cancels each interior queue balance, even across decoder starts, padding and state inheritance. This yields a bound independent of how many times the same underlying channel was revisited.

[OEFoldStudy](../Experiments/OEFoldStudy.lean) varies the first three requested counts and uses the last continuation to collect the remainder. The maximum pending queue is recorded independently of reads in [OEFold](Data/OEFold.csv). At 4,096-byte groups and zero early demand, queue length can reach 11,280 despite a history horizon of 1,008. Reproduce with `lake exe ChannelUnionStudy OEFold | cmp - Research/Data/OEFold.csv`.
