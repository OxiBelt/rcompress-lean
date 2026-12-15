# A tighter maximum without directories

## Why the upper bound changes

The [admission theorem](ContainerSparseDirectory.md) excludes a
directory at these caps. No directory means an extended reader
continues remembering prior headers through the footer. Every
incoming queue amount L is bounded by the final header volume. The
footer still requires at least two bytes of interrupted storage above
that volume, even if padding comes later. The compact profile has no
such queue but the mandatory first resource already needs at least
two interrupted bytes.

Thus the streamed maximum S is at least L+2 at every visit, in the
sense that the maximum over the whole frame dominates each L+2.
It need not happen at the visit under consideration. After equalizing
length fields, the buffered body contributes at most B−1 over L.
Consequently the total differential for this component is at most
B−3. [SparsePeak](../RCompress/Formats/Container/SparsePeak.lean) proves the monotone queue, the required final plateau,
and this bound without assuming where the peak is attained.

## Matching lower bound

Emit one compact empty raw resource followed by B padding octets
in a single body. Use nine length groups for that padding chunk.
The charged peaks are B+8, B−1, and 2 for B ≥ 3. All policies
accept the construction with a sufficient body cap and zero
decoded credit. This shows the tighter inequality is sharp in
the small-cap regime.

[KSparseStudy](../KSparseStudy.lean) includes the compact tail, an initial padding chunk, and
three extended placements. At B = 7 the compact case reduces
15 to 6 to 2 bytes. In an extended file with leading padding the
fixed-field and streamed peaks both equal six, since the header
and footer determine the final maximum. Reproduce [KSparse](Data/KSparse.csv) with
`lake exe KSparseStudy | cmp - Research/Data/KSparse.csv`. The nine-byte spelling is deliberate. If a producer always
writes a shortest field, use the smaller observed field bound.
