# Recover eight bit prices and the stored-size frontier

A legal pair determines its copy count k by the bit length.
The [issue lower bound](DeflateLearnedRunIssues.md) and
[constructive witnesses](DeflateLearnedRunOptima.md) together
supply a covering price at that same k. Increasing k strictly
decreases the bit coordinate and strictly increases direct work.
Thus no constructed price can dominate another, proving
completeness in both directions.

[LearnedRunFront](../RCompress/Formats/Deflate/Learned/LearnedRunFront.lean) derives the rounded frontier by observing that all bit
prices from 225 through 232 cost 29 bytes. The all-literal
solution then dominates every higher issue count. This is
a statement for the stated header, input, history allowance and
mode set. Comparing against stored or fixed blocks is a different
optimization.

[JLongFrontStudy](../JLongFrontStudy.lean) executes all twelve combinations and checks the full
ordered count, price membership, encoded size and the sole
rounded point. Reproduce [JLongFront](Data/JLongFront.csv) with `lake exe JLongFrontStudy | cmp - Research/Data/JLongFront.csv`.
