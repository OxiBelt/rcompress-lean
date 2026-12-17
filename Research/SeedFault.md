# Preserve the first failed token and output priority

[BorrowedRun](../RCompress/Algorithms/Seeds/BorrowedRun.lean) applies induction to the same running tape with its base fixed and its logical history extended by each accepted output. The credit comparison occurs before the range and distance checks. This priority matters for a token that is both invalid and too large. In particular, an optimization that prevalidates tokens must preserve the first error if errors are visible.

[NERunStudy](../Experiments/NERunStudy.lean) compares the complete tape and remaining credit on success and the specific fault otherwise. [NERun](Data/NERun.csv) varies windows, partial starts, pairs of adversarial tokens and eight grants. A final literal exercises a limit just beyond the preceding pair. Reproduce with `lake exe SeedReplayStudy NERun | cmp - Research/Data/NERun.csv`.
