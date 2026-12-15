# Check all moving address bounds with a single suffix maximum

For the selected split, the existing [directory solver](ContainerDirectoryMinimum.md)
can validate every shifted row. Repeating that scan at each
cut can erase the advantage of [computing all spans together](ContainerAllPlacements.md).
Only a few shared facts and two local numbers are needed.

[PlacementLimits](../RCompress/Formats/Container/PlacementLimits.lean)
proves that a selected directory exists exactly under these
conditions, where x is the independently solved span.

1. The original directory with no displacement is writable.
2. If a listed row moves, its largest original pointer plus
   x is less than 2^63.
3. The candidate extent x is at most 2^63 + 8.

A shifted valid directory would imply original writability
by downward monotonicity. In the converse direction, copied
header bytes and their lengths stay fixed. Every later address
moves by the same amount, so the largest is decisive. A moving
repeat field names the first repeated content chunk. That chunk
already has an entry in the suffix. The proof of this coverage
is essential. It would be invalid for an arbitrary fabricated
template with a moving repeat pointer outside its row list.

For the last test let H be the directory payload length. The
total H+W(H) fits 2^63+8 exactly when H is less than 2^63,
where W is the shortest varint width. First establish the
pointer ranges, then the solved extent equals this actual
encoded length. Clipping increments during the earlier sweep
alone would not prove legal addresses. The final emission
test additionally needs a valid insertion position and order.

## Experiments and transfer

[OLimitStudy](../OLimitStudy.lean) compares these checks with
the direct choice for 2,800 templates near the 63-bit limit.
1,251 passed, 326 failed originally and 1,223 became invalid
when shifted. It also checks payload lengths around 2^63
and compares the original and reduced selection tests on
all 282 cuts of the structural grid. Replay
[the table](Data/OLimit.csv) with
`lake exe OLimitStudy | cmp - Research/Data/OLimit.csv`.

Compute the original checks once and the suffix maxima in
a reverse pass. Preserve a distinct empty-suffix marker.
Check the sum in a wider type or compare against remaining
space before addition. The bound here counts the required
checks and does not constrain allocation, execution of
resource references or machine-word conversion costs.
