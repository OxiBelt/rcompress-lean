# Grouping decoded literal and copy commands

[TokenGrouping](../RCompress/Algorithms/Reservation/TokenGrouping.lean) takes at least one token before each recursive step. It caps the number of groups by the token count and treats a width of zero as one. Combined with the expansion size theorem, a DEFLATE group needs at most 258 times its nominal positive width in output bytes, subject also to remaining output credit.

[NYSplitStudy](../Experiments/NYSplitStudy.lean) checks the reconstructed token stream and the largest token and byte groups in [NYSplit](Data/NYSplit.csv). The adapter operates after token parsing. A bound on private replay output does not bound memory for a fully materialized token list or the caller's returned output. Reproduce with `lake exe ScheduledRawStudy NYSplit | cmp - Research/Data/NYSplit.csv`.
