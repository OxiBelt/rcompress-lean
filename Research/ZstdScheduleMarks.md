# Unambiguous sparse reconstruction

[LogOrdering](../RCompress/Formats/Zstd/Templates/Schedule/LogOrdering.lean) uses the remaining job count to distinguish the current action from every suffix action. If the next mark equals the current suffix count, consume it. Otherwise keep the current block plain and leave the list untouched. An alleged alternative reading of the first decision contradicts the strict suffix bound.

Reconstruction requires one forward pass over the blocks and at most one consuming mark operation per block. This representation is generated internally. Arbitrary external logs would need separate validation.

[KQOrderStudy](../KQOrderStudy.lean) exports each countdown and its assigned origins in [KQOrder](Data/KQOrder.csv). Reproduce with `lake exe KQOrderStudy | cmp - Research/Data/KQOrder.csv`.
