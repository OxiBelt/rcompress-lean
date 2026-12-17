# Presets in one scheduled commit

[SeedScheduled](../RCompress/Algorithms/Reservation/SeedScheduled.lean) first takes the suffix addressable by the window. It then makes a single [fused transfer](ReservationCombine.md) into the destination selected by the growth policy. Processing the original history through the reference start operation has precisely the same observation. The identifier of a supplied preset must be checked against the entire dictionary before applying this step.

[NYSeedStudy](../Experiments/NYSeedStudy.lean) compares actual occupied size, held size and materialized slot counts in [NYSeed](Data/NYSeed.csv). For 32,768 target slots and a full dictionary, the rounded policy's nominal 98,272 write bill reduces to one 32,768-slot allocation. Suffix extraction and conversion to an array are separate costs. This proof does not claim zero-copy setup. Reproduce with `lake exe ScheduledRawStudy NYSeed | cmp - Research/Data/NYSeed.csv`.
