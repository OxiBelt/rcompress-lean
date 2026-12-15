# How much periodic history matters

## Match-specific solution

A fully rebased lane at offset i would read at distance

    d × (floor(i/d)+1).

With ceiling C, the realizable distance is the lesser of that value
and max(d, d × floor(C/d)). The original distance d is always
permitted. For the first e = min(W,n) lanes to require no internal
forwarding when the issue starts at the match, the latter limit
must reach e. This gives the formula

    need = 0                         if e ≤ d
    need = d × ceil(e/d)             otherwise.

[ShortcutLimit](../RCompress/Algorithms/Waves/ShortcutLimit.lean) proves necessity and sufficiency in `direct_iff`. More
strongly, `sameIndex` equates the very same inequality with
matching every fully rebased [clipped index](WaveShortcutIndices.md)
throughout the entire match. When n > W, every farther seed
distance already saturates in the scheduling projection.

## Across matches

A positive d below W needs at most W+d−1 ≤ 2W−2.
The case d = W−1 and n = W attains the limit for W > 1.
The zero and one widths have zero additional requirement.
`stable` proves that clipping an arbitrary requested allowance
to this per-token requirement preserves the complete projected
operation list. `preserved` transfers **all** schedules,
including those that start partway through one token and end
inside another. The transformed program has its own byte proof.

This result does not claim that the scheduling indices are the
actual read addresses. Nor does it permit shrinking an original
large distance below the wire requirement. At width 64 the extra
allowance never needs to exceed 126. Apply the configured window
cap before choosing an implementation path.

## Evidence

[WSatStudy](../WSatStudy.lean) tries values around each analytical cutoff. Across 8,648
threshold tests the direct-gather outcome always agrees. In 702
program comparisons the real operands differ from the unrestricted
version even though the clipped lists and outputs agree. Reproduce
[WSat](Data/WSat.csv) with `lake exe WSatStudy | cmp - Research/Data/WSat.csv`. A native planner should compute the ceiling
with checked arithmetic, compare the extra scratch demand and
avoid per-byte division.
