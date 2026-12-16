# Exact minimax selection with a hard immediate byte allowance

[NoPenalty](../RCompress/Formats/Zstd/Templates/Schedule/Robust/NoPenalty.lean) treats the allowance as bytes above the ordinary minimum on the same input and initial state. If the better terminal decision is unaffordable, no permitted path can reach the strongest exit. Every path therefore faces its full exposure. The reverse common minimum attains that bound without spending extra.

The zero-byte policy can replace a tie even when it cannot accept a higher price. Use this policy when a surrounding system needs a no-growth guarantee against the current batch minimum. The future can still differ from an ordinary tie break.

[KRKeepStudy](../KRKeepStudy.lean) records the ordinary optimum, selected price, attained risk and unrestricted risk in [KRKeep](Data/KRKeep.csv). Reproduce with `lake exe KRKeepStudy | cmp - Research/Data/KRKeep.csv`.
