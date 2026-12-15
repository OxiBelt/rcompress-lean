# A fixed arithmetic reservation within two bits

A byte extent can be far larger than any practical
count array. For the [tiling family](ContainerTileMinimum.md),
[TileEstimate](../RCompress/Formats/Container/TileEstimate.lean) computes this sufficient checkpoint width with
fixed constants and no count table.

    E(n) = ceil(46218844155206350896 n / 2^66)

The input is the number of variable tile bytes, excluding
the common prefix and all later chunks. At a known
extent, E(n) is sufficient to preserve every suffix
decision for this family, and no such exact code can
use fewer than E(n)−2 bits.

## Proof and cost

At stride 2^66, the [rounded jump](ContainerTileRounding.md)
uses precision 80. Its positive lower endpoint at zero
and its upper endpoint three positions later certify
the [slope bounds](ContainerTileDensity.md) with lower
numerator 46,218,844,155,206,350,893 and upper numerator
three larger. The kernel checks this finite calculation.
The `Room` directory constraint gives
n ≤ 2,635,249,153,387,078,799. Substitution in the
width envelope yields `two`. The entire error
includes the shift of three bytes and the rounding
to a whole number of bits.

For this domain a future implementation may use a
widened product, add 2^66−1 and shift right by 66.
The numerator fits 128 bits since n < 2^62 and the
multiplier is below 2^66−1. The bound concerns the
rank alone. It does not construct an index of the
predicted size or pay for retaining other decoder state.

## Negative result

The sharp three-byte witness needs zero bits but E
reserves two. In [TEstimateStudy](../TEstimateStudy.lean) only one of 8,256 sampled
extents receives the exact width. There are 7,921
one-bit overestimates and 334 two-bit overestimates.
At 103 bytes even one extra bit would incorrectly
discourage the [single-word implementation](ContainerTileRegister.md).
Use the formula for conservative reservations, with
a tighter test near a hard boundary.

Replay [TEstimate](Data/TEstimate.csv) with `lake exe TEstimateStudy | cmp - Research/Data/TEstimate.csv`.
