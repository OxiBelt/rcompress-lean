# Two affine constraints on the exact rank width

A systematic one-bit excess remains after bounding
the exponential [growth rate](ContainerTileEstimate.md).
[TilePlane](../RCompress/Formats/Container/TilePlane.lean) accounts for the ratio between the count and the
product over independent blocks.

## Combining the certificates

Let q = 2^156. The rounded shift construction at
precision 208 verifies 2^L ≤ A(q) and A(q+3) ≤ 2^H
for the source constants `lowerRate` and `upperRate`,
which differ by three. Let J,K denote the adjacent
[correction exponents](ContainerTilePowers.md). For
n ≥ 463 the [product inequalities](ContainerTileProducts.md)
and cancellation of the positive denominator give

    2^J A(n)^q ≤ 4 A(nq)
    A(nq) ≤ 2^K A(n)^q.

Count the same extent by the other order, obtaining
2^(Ln) ≤ A(nq) ≤ 2^(Hn). The least rank width w
obeys 2^(w−1) < A(n) ≤ 2^w in this range. Combining
the two estimates proves

    L n ≤ K + q w
    J + q w < 2 + H n + q.

These are the fields of `Plane`. No enormous power is
needed to use or check them. The finite rate calculation
processes 157 binary digits. The correction uses 156
scalar squarings. The algebraic implications keep
powers symbolic. At query time the constants could
be used directly with wide multiply, add, subtract
and shift operations.

## Decision and remaining ambiguity

The lower and upper tests differ by a scaled uncertainty
of 3n+3 before rounding. A small uncertainty alone
does not preclude crossing an integer boundary.
[TPlaneStudy](../TPlaneStudy.lean) compares both endpoints against exact count
windows from 463 through 32,767 and two more ranges
of 128 extents each. All 32,561 width decisions
were unique. The distance column records the smaller
scaled distance to the preceding grid point at the
lower edge or the following point at the upper edge.
An independent argument is needed outside this sample.

Replay [TPlane](Data/TPlane.csv) with `lake exe TPlaneStudy | cmp - Research/Data/TPlane.csv`.
