# Synthesize a short witness for every pattern

## Constructing the missing flags

Introduce up to three targets as length-three copies.
Insert a literal before each copy whose positive flag
is set. If the last listed record is nonterminal, follow
it with a literal and another copy of that distance.
The later charge settles when the target reappears,
and the earlier record remains nonterminal. For reversed
orientation, insert a copy of the first distance after
the second and before the third introduction.

[DeferredWitness](../RCompress/Formats/Zstd/Reverse/DeferredWitness.lean) proves this construction inverts the scan.
It uses at most five copies and four literals. The
extra literal before the terminal duplicate avoids
an adjacent equal-distance pair. This theorem concerns
the syntactic fold. It imposes no illegal assumption
that any distance can be read at an empty history.

[UReachableStudy](../UReachableStudy.lean) checks all patterns through seven possible
distances. The largest sample reaches 7,085 patterns,
with a longest witness of nine tokens. Reproduce
[UReachable](Data/UReachable.csv) with `lake exe UReachableStudy | cmp - Research/Data/UReachable.csv`.
