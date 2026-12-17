# Reverse the loops and preserve the smallest global ID

[RankDriven](../RCompress/Formats/Shared/Search/RankDriven.lean) computes the target summary outside the rank loop. Each rank requests the earliest original position from the word directory. For fixed r the mixed-radix score i+Wr increases with i. Folding minima over ranks gives the same specification as the opposite loop order.

The proof accepts a list with ranks out of order. An early exit on the first successful probe would additionally require an ordered enumeration. [LWBackStudy](../Experiments/LWBackStudy.lean) includes duplicate parameters at different ranks and tests the signed endpoint on actual built-in words in [LWBack](Data/LWBack.csv). Reproduce with `lake exe BrotliSearchStudy LWBack | cmp - Research/Data/LWBack.csv`.
