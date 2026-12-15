# A sixteen-cell certificate for joining extents

Cutting a byte extent into two independent histories
loses every arrangement with a four-byte tile straddling
the cut. This loss is visible in the systematic excess
of the [first estimate](ContainerTileEstimate.md).
Track the factor A(m+n)/(A(m) A(n)) directly.

## Two-dimensional induction

[TileProducts](../RCompress/Formats/Container/TileProducts.lean) uses nonnegative integers l, h and d and proves

    l A(m) A(n) ≤ d A(m+n) ≤ h A(m) A(n).

For fixed m all three expressions satisfy the same
positive recurrence in n. The two inequalities therefore
propagate from four consecutive n values. Exchange the
two indices and apply the same argument again. A four
by four square starting at i proves the property for
all m,n ≥ i. No convergence or approximate floating
point calculation is needed.

At d = 2^200, `square463` checks sixteen cells using
the original recurrence. Its upper and lower numerators
differ by one. The step for concatenating the first
block has no internal boundary. For q positive,
`powers` absorbs this exception once, yielding

    l^q A(n)^q ≤ 4 d^q A(nq)
    d^q A(nq) ≤ h^q A(n)^q.

The assumptions l ≤ 4d and d ≤ h justify those endpoint
charges. The factor four occurs once regardless of q.
These expressions are mathematical intermediates. An
implementation must avoid materializing the powers.

## Reproduction and use

[TProductStudy](../TProductStudy.lean) generates counts by the binary technique,
scans starting positions from zero through 500 and
takes the floor and ceiling of all sixteen rational
values. It cross-checks the first interval of width at
most one numerator unit against the direct recurrence.
At one fractional bit the first square begins at 11,
at 64 bits it begins at 157 and at 200 bits it begins
at 463. The search order is experimental. The stated
inequality on the infinite quadrant is proved.

Precompute the constants, retain the small-extent
fallback, and charge neither the offline search nor
an enormous count table to each width query.

Replay [TProduct](Data/TProduct.csv) with `lake exe TProductStudy | cmp - Research/Data/TProduct.csv`.
