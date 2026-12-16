# Prove the exact gap-program lower bound

[GapPrice](../RCompress/Formats/Deflate/Coupled/GapPrice.lean) combines the [cost profile](DeflateResidualBounds.md)
with [placement](DeflateMissingSeed.md). Beyond 99 bits,
the existing writer already has a matching upper bound
of 100. Below that, a repeat needs the actual larger gap to
be short enough. The zero-command alternative needs sufficient
slack. Both branches yield the ordered [price cases](DeflatePairCosts.md).
Endpoints attain the universal 92-bit floor.

The proof ranges over the independently specified header and
single-literal payload. It allows arbitrary admissible distance
trees, count fields and command programs, including a continuation
that crosses the tree boundary.

[KCMinPairStudy](../KCMinPairStudy.lean) separately assigns the retained command counts to
two gaps under length and first-zero constraints. The oracle
starts at 100 and minimizes the relaxed prices. [KCMinPair](Data/KCMinPair.csv) shows
that even this relaxation agrees with the constructed sizes.
The theorem supplies the unbounded lower bound independently. Reproduce with `lake exe KCMinPairStudy | cmp - Research/Data/KCMinPair.csv`.
