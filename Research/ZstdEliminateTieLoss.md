# Removing the entire fourteen-byte-per-cut loss

[EliminateLoss](../RCompress/Formats/Zstd/Templates/Schedule/Robust/EliminateLoss.lean) reuses the exact partition theorem for the adverse source and its independent global price. The new policy's accumulated risk is zero. The whole-frame lower and upper bounds then coincide. This proves exact length equality, without needing byte-for-byte identity of tied plans.

The original short-sighted schedule and the minimax rule see exactly the same information at each boundary. The improvement comes from the state carried across that boundary. The [opposing-suffix lower bound](ZstdExitFork.md) prevents generalizing this to arbitrary mixtures of candidate origins.

[KRReverseStudy](../KRReverseStudy.lean) records both caps, the global comparison and the older path in [KRReverse](Data/KRReverse.csv). Reproduce with `lake exe KRReverseStudy | cmp - Research/Data/KRReverse.csv`.
