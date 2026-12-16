# An executable single-ledger minimax encoder

[RobustSolve](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RobustSolve.lean) gives the following implementation order.

1. Initialize the single optional virtual entry for the predecessor.
2. Fold the jobs in source order, preserving the old common ticket for each update.
3. Read the best two distinct exit benefits over the shorter scan.
4. Apply the strict premium rule, recover the immediate price and keep the selected log.
5. Drop the probe decision and reflect the countdown positions. Render forward on the original chunks.

Store the certified risk separately from the price. The price is paid now. The risk bounds total excess over a fully informed plan once an exact continuation is attached. It can be positive even when no extra bytes were paid at this boundary.

[KRSolveStudy](../KRSolveStudy.lean) checks body lengths, route lengths and premium limits in [KRSolve](Data/KRSolve.csv). Reproduce with `lake exe KRSolveStudy | cmp - Research/Data/KRSolve.csv`.
