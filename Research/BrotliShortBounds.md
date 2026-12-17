# Packed headroom for every terminal objective

[ShortBound](../RCompress/Formats/Brotli/Snapshots/Order/ShortBound.lean) uses the fact that one page can earn at most one unit per mask. If B includes the last group, the two extreme prices are bounded by 5(B−1) + 4. The conditional price is bounded by (B−1) + 4(B−1) + 1. Both stay below 5B. Requiring 5B ≤ 2^24 discharges the verified score headroom condition of the 32-bit link encoding.

This is a sufficient common contract. A particular input can have substantially smaller scores. The count limit is distinct from the 8-bit and 16-bit reward-grid limits, which can force a direct scan even when the packed order search remains valid. No truncation of prices is a valid fallback.

[MPCompactStudy](../Experiments/MPCompactStudy.lean) reports peak mask reward, proven ceiling, final score and exact witness agreement in [MPCompact](Data/MPCompact.csv). Reproduce with `lake exe TailObjectivesStudy MPCompact | cmp - Research/Data/MPCompact.csv`.
