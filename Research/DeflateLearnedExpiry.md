# Bypass expansion on a failed intersection

Test the two [masks](DeflateLearnedMask.md) before entering the
edge loop. [LearnedExpiry](../RCompress/Formats/Deflate/Learned/LearnedExpiry.lean) proves the fast path against the existing solver.
An enabled token with a marked suffix would witness an overlap.
An unsupported token has a zero quote and contributes nothing.
Therefore the whole proposal list and its pruned row are empty.
The terminal position is excluded from this rule.

[JBreakStudy](../JBreakStudy.lean) checks three source families, five models and four history
caps, comparing every row with the non-skipping recurrence. The
experiment still enumerates the reference edges on skipped positions
to count what the candidate avoids. Reproduce [JBreak](Data/JBreak.csv) with `lake exe JBreakStudy | cmp - Research/Data/JBreak.csv`.
The 43 remaining empty rows illustrate that a true mask test is
only necessary. Byte values, available distances and the candidate
search can still prevent a match.

The measured reduction is in calls to the edge loop. Any separately
constructed input index and its maintenance are outside these counts.
When overlap is frequent the up-front test may be redundant.
