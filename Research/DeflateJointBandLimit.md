# A logarithmic bound from the fixed distance alphabet

## Use the actual fixed bands

The checked [distance alphabet](../RCompress/Formats/Deflate/Tables.lean)
has a special first region with no extra bits. For every
positive width k, the corresponding d−1 values are at least
2^(k+1) and strictly below 2^(k+2). `extra_eq` in [JointBandLimit](../RCompress/Formats/Deflate/JointBandLimit.lean)
turns the finite table inequalities into an arithmetic
identity. Compute the bit floor on d−1 and subtract one
with saturation, treating d=1 as zero extra bits. Avoid an
out-of-contract leading-zero operation on a zero argument.

For d < w use that number as a key. For d ≥ w use one
special key, one greater than the largest possible short
key. Equal short keys have the same price, so the larger
distance suffices at [saturation](DeflateJointSaturation.md).
All far distances have equal capacity, so the cheaper
price suffices. The proved bound is

    min(w, 14, 2 + extra(min(32768, max(w−1,0)))).

This is an upper bound, not an assertion that every source
achieves it. More comparability can occur between the last
short key and the far key.

## Evidence

[FBandLimitStudy](../FBandLimitStudy.lean) exhaustively checks all d from 1 through 32,768
against the band selection. It checks the injection on 138
repetitive-prefix grids at 23 widths. `near_keys` counts
keys below the width on the complete arithmetic domain.
`small_peak` only measures prefixes up to 128 bytes.
Reproduce [FBandLimit](Data/FBandLimit.csv) with `lake exe FBandLimitStudy | cmp - Research/Data/FBandLimit.csv`.
