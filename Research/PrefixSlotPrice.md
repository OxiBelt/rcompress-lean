# Independent lower certificates for capped prefix prices

For maximum depth b, a positive width x occupies
M(x) = 2^(b−x) slots. Price one such slot at λ.
For frequency f the augmented charge of an active
symbol is

```text
T(x) = f x + λ M(x).
```

The adjacent difference T(x+1)−T(x) equals
f−λ M(x+1), increasing with x. Therefore a depth
between one and b minimizes T exactly when it passes
the two available neighboring tests. A missing move
at either boundary imposes no condition.
[SlotSlope](../RCompress/Prefix/SlotSlope.lean)
and [SlotMinimum](../RCompress/Prefix/SlotMinimum.lean)
prove sufficiency by walking in both directions.
Use natural arithmetic and move negative terms to
the other side before comparing.

## Summing independent decisions

[DualAlphabet](../RCompress/Prefix/DualAlphabet.lean)
requires distinct symbol indices and a positive
competing width at each. Competitors may transmit
extra symbols. Their selected mass is still at most
2^b by Kraft capacity. Take independently minimizing
reference widths. Write W for their weighted bit
price and M for their combined slot count. Every
competing weighted price B satisfies

```text
W + λ M ≤ B + λ 2^b.
```

[ForcedSlots](../RCompress/Cost/ForcedSlots.lean)
specializes the result. At full mass the reference
price is optimal. With h slots of excess, the bound
is W+λh. Even an **infeasible** reference can certify
the exact answer if an actual tree attains the corrected
price. With h free slots the bound becomes W−λh.
Fractional slot prices can be tested by scaling all
symbol weights by one common denominator.

[SlotExamples](../RCompress/Experiments/SlotExamples.lean)
takes depth two and frequencies [2m,m,m,1] for
positive m. At λ = 2m use the overfull depths
[1,2,2,2]. One excess slot raises the bound to
8m+2. The four widths [2,2,2,2] attain it.

## Oracle comparison

`lake exe DDualStudy` enumerates positive frequencies
from one to three, depth caps one through four and
two through six leaves where capacity permits. Compare
with exhaustive feasible vectors from the independent
[length oracle](../RCompress/Oracle/LengthVectors.lean).
Scale frequencies by 2^b, try integer prices from zero
through three times that scale and choose the shallowest
minimizing depth per symbol. Check both neighboring
conditions before recording any value.

In the [2,304 profiles](Data/DDual.csv), 773 had a full
reference at a tested price. The maximum lower bound
was exact in 2,069 cases. There were 2,033 individual
tight observations with non-full reference mass.
These counts need not be disjoint. The largest residual
gap was half a bit before rounding the bound up to the
next integer. No general half-bit guarantee follows.
The last two columns use scaled units. Divide by the
row's 2^b before comparing caps.

For fixed λ, the neighboring conditions are independent
per symbol. Search at most b widths per active symbol
with the simple scan or binary search the monotone
difference. A parallel reduction adds weighted price
and mass. Verifying a proposed certificate takes one
pair of local comparisons per symbol plus support
and mass checks. Safe arithmetic needs room for the
scaled products and aggregate prices. This technique
can certify a trial or prune a competing family before
a full [package-merge](PackageMerge.md) solve. It
does not guarantee an exact certificate for every
integer instance.
