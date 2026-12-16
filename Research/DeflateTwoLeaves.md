# Two unit leaves exhaust a tree

[TwoLeaves](../RCompress/Formats/Deflate/Coupled/TwoLeaves.lean) takes a subset of three distinct indices of a valid width
vector. Each unit leaf occupies half the Kraft space. A positive
third width would add a strictly positive scaled term. The argument
needs neither a complete tree nor any assumptions about unused
entries outside the chosen subset.

For a compiler, this is a constant-size pruning certificate. If a
candidate uses two one-bit leaves, a third active symbol is
impossible. Apply the certificate separately in the literal tree
and in the alphabet describing code lengths. A unit leaf in the
distance tree consumes no literal-tree space.

[KCTwoStudy](../KCTwoStudy.lean) enumerates triples as an independent check. The counts
in [KCTwo](Data/KCTwo.csv) allow the third width to be absent in the total column
and require it to be present in the live column. Reproduce with `lake exe KCTwoStudy | cmp - Research/Data/KCTwo.csv`.
