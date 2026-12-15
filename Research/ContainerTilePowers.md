# Certifying the block correction at large exponents

The [product estimate](ContainerTileProducts.md)
introduces a factor with adjacent numerators l and h
over d = 2^200. To use a very large stride q we need
the effect of q copies on bit width. Directly forming
l^q or h^q is impractical.

[TilePowers](../RCompress/Formats/Container/TilePowers.lean) starts with the unscaled interval [l,h] and
squares both endpoints k times. As in the
[recurrence calculation](ContainerTileRounding.md),
divide out a shared power of two and round outwards.
Each step doubles the existing exponent before adding
the removed shift. Monotonicity of natural multiplication
proves containment by induction over k. A nonzero
lower mantissa yields a power-of-two lower bound.
Rounding the upper exponent up gives an upper bound.

For q = 2^156, `constant` verifies

    2^J d^q ≤ l^q ≤ h^q ≤ 2^K d^q

where J and K are the adjacent integers `biasLo` and
`biasHi`. The two outer inequalities are the certificate.
The middle one follows by ordering of the numerators.
The kernel evaluates 156 small squarings at precision
208 and checks the symbolic implication. It never
needs the expanded q-th powers.

## Practical limits

Each update needs two wide products, rounding and a
shared exponent. A high precision setting controls the
intermediate mantissa size. The starting integers already
use 202 bits before the first normalization. Small p can
lose the lower endpoint or give an exponent interval
too wide to decide a width query. These certificates
are offline inputs to a later test, so their cost
need not be incurred for each frame.

[TPowersStudy](../TPowersStudy.lean) checks the first ten levels against direct powers
at seventeen settings. At p = 150 the lower endpoint
vanishes before the target. At p = 152 the gap is 36.
At p = 158 it is two. All tested precisions from 160
upward recover the same consecutive pair. This is
a sampled threshold, without a minimality claim.

Replay [TPowers](Data/TPowers.csv) with `lake exe TPowersStudy | cmp - Research/Data/TPowers.csv`.
