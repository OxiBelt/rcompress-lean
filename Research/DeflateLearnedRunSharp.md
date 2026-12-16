# Attain maximum issue loss at fixed output size

Combine the [complete frontier](DeflateLearnedRunFront.md)
with the general [schedule ceiling](DeflateLearnedIssueGap.md).
The first and last copy counts differ by seven bits, the maximum
range within one byte bucket. The shorter spelling consumes
one direct issue per output byte. The longest efficient bit
spelling is literal-only and can use the entire lane width.

[LearnedRunSharp](../RCompress/Formats/Deflate/Learned/LearnedRunSharp.lean) proves the endpoint statements and the disappearance of
every positive copy count from the stored-size frontier. Each
verified joint schedule method inherits the characterization.
The result concerns a one-byte allowance for direct rebasing.
A different decoder operation set can change the issue prices.

[JLongSharpStudy](../JLongSharpStudy.lean) selects the minimum actual bit length and the unique
byte-efficient solution independently, then measures their issue
difference. Reproduce [JLongSharp](Data/JLongSharp.csv) with `lake exe JLongSharpStudy | cmp - Research/Data/JLongSharp.csv`. The example is a reason
to expose storage and decoder work together. The ratios of issue
counts do not predict hardware throughput.
