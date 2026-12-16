# Lower bounds for a two-bit body

[TinyMetadata](../RCompress/Formats/Deflate/Coupled/TinyMetadata.lean) uses the transmitted order of the code-length alphabet.
The presence of width one forces at least 18 fields, costing
at least 68 metadata bits including the three count fields.
After the two unit symbols and the nonempty tail, equality at
92 leaves at most 16 bits for the two gaps. The
[capacity calculation](DeflatePairCapacity.md) gives the only
possible positions.

For 253, the large gap needs at least two long commands if the
header is competitive. The other gap needs two direct zeros.
Symbols 18, 1 and 0 must all be active. Any two have combined
width at least three. Counting both copies of each, extra bits
and the tail proves a floor of 98. This covers all admissible
transmitted counts, including optional trailing widths.

[KCMetaStudy](../KCMetaStudy.lean) enumerates all fitting positive triples at depth seven.
The remaining Kraft space in [KCMeta](Data/KCMeta.csv) is allowed to be occupied
by other leaves. The check is a relaxation of the wire grammar. Reproduce with `lake exe KCMetaStudy | cmp - Research/Data/KCMeta.csv`.
