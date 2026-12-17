# Checking a candidate in the token domain

[ChecksumGate](../RCompress/Formats/Zlib/Preset/ChecksumGate.lean) uses the previously verified demand scheduler with paired Adler recovery and the appropriate initial state. It computes a digest of the output without retaining a regenerated output vector for that candidate. The digest projection removes any preset contribution. The check compares all four trailer bytes.

This avoids a speculative complete output buffer but still pays for the demand analysis and its sparse summaries. Equality of digest values alone does not identify equal output. The two-success example is a regression against merging candidates solely on this statistic.

[NDDigestStudy](../Experiments/NDDigestStudy.lean) varies histories, output limits and windows, including small abstract windows that cannot cover the source distance. [NDDigest](Data/NDDigest.csv) records valid expansions and successful trailer comparisons separately. Reproduce with `lake exe ProjectTraceStudy NDDigest | cmp - Research/Data/NDDigest.csv`.
