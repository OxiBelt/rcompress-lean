# Exact width for the mixed-length index

The [population through n](ContainerTileAggregate.md)
equals (A(n+4)−1)/2. One might therefore reserve
the [fixed width](ContainerTileExact.md) at n+4
minus one bit. A power-of-two boundary can make
that rule waste one bit. [TileAggregateWidth](../RCompress/Formats/Container/TileAggregateWidth.lean) proves the exact
rule for n+4 below 2^63.

    fixed(n+4) − 2   for n in {0,1,3}
    fixed(n+4) − 1   otherwise

## Excluding larger exceptions

The hazard is A(m) = 2^b+1 for b the width at m
minus one. For m ≥ 463 the affine inequalities give
b ≥ 157. With a = 2^b and q = 2^156, we have
2q ≤ a. A natural-number induction proves

    (a−k)(a+1)^k ≤ a a^k   for k ≤ a.

Thus (a+1)^q ≤ 2 a^q. Substituting this in the
[block correction](ContainerTilePlane.md) shows
that A(m) ≤ a+1 would imply L m ≤ K+1+b q.
The exact quotient for the width rules out this
last inequality throughout the remaining 63-bit
domain. In particular division by two and subtraction
of one from the odd count introduce no extra drop
there. The proof separately checks all 459 smaller
aggregate extents. `sufficient_bits` links the result
to acceptance under the serialization hypotheses.

## Use

A port only needs the original fixed-width routine,
an extent adjustment and a small-input correction.
The hypotheses on n+4 must be checked before calling
the routine. The very high powers are proof devices.
The runtime query never constructs them.

[TAWidthStudy](../TAWidthStudy.lean) checks 32,896 extents against exact windows.
It compares the resulting width with separate fields
sized for the largest rank and for the extent. The
last group through 262,207 shows savings of up to
18 bits. Actual allocator granularity can erase them.

Replay [TAWidth](Data/TAWidth.csv) with `lake exe TAWidthStudy | cmp - Research/Data/TAWidth.csv`.
