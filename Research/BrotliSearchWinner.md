# Price length and address jointly

[CheapestMatch](../RCompress/Formats/Shared/Search/CheapestMatch.lean) uses the full bit charge, including the chosen window, the length tail and distance extras. Address monotonicity justifies using the retained ID within each base length. Comparing the complete charges handles candidates at different lengths. Rounding up to bytes preserves this order.

For output length 31 an earlier ID at base 31 can take ten bytes while a later four-byte base needs only nine. For length twelve and an affix at rank 200 the direct identity needs nine bytes and the smaller base ten. [LXWinnerStudy](../Experiments/LXWinnerStudy.lean) fully decodes both alternatives and the chosen winner for every row in [LXWinner](Data/LXWinner.csv). Reproduce with `lake exe BrotliLengthsStudy LXWinner | cmp - Research/Data/LXWinner.csv`.
