# Prove a grammar witness for every successful scan

[NibbleInversion](../RCompress/Formats/Deflate/Coupled/NibbleInversion.lean) reasons in the reverse direction on the remaining input
list. If an index differs from 15, the four-bit bound puts
it strictly below 15. Restoring it gives a member of the
window with exactly the original index. The two-sided byte
bijection recovers each consumed octet even when the other
half was ignored.

[KNParseStudy](../KNParseStudy.lean) unpacks the bits, reverses each group of four and
finds the first terminator. It splits the original bytes
at the implied consumption. This independent oracle avoids
the loop and its branch order. At window start 241 the
experiment checks the top end of the byte domain. [KNParse](Data/KNParse.csv)
shows 14,911 successful prefixes at both budgets three and
four, including 7,936 ending after one byte. Reproduce with `lake exe KNParseStudy | cmp - Research/Data/KNParse.csv`.
