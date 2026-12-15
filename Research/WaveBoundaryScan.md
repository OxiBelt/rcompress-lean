# Updating wave lengths without absolute counters

## Difference coordinates

Let e be the number of operations processed and L(e) the
[lower start bound](WaveLimits.md). Keep A(e) = e−L(e).
The price recurrence then needs the earlier price at age A.
The fresh level distance D computed by the
[circular bank](WaveCompactRings.md) gives the exact update

    A(e+1) = min(mode width, A(e)+1, D).

The stored value never exceeds the mode width. With width zero
it stays zero. Treat zero reach as inability to issue a nonempty
wave. A port with saturated integer arithmetic can compare against
the width before incrementing to avoid wrap.

If the requested level j already has 2^j at least the mode width,
the final distance cannot impose any further restriction. A
missing upper column can return the maximum width. The theorem
`universal` shows that for a global width W the least depth
covering every possible mode under this contract is
max(0,l(W)−1), where l is the ceiling binary logarithm with
zero for the empty case. `contains` computes a suitable
configuration from an arbitrary menu.

## Checks and work

[BoundaryScan](../RCompress/Algorithms/Waves/BoundaryScan.lean) proves the relative update, fallback and restoration to the
absolute boundary used in the original recurrence. Each mode
requires one column read at most, one increment and two minima.
The one-time menu inspection and the cost of producing the fresh
distances are separate. In [WReachStudy](../WReachStudy.lean) even and odd depths request
different widths. The same vector includes three high levels
deliberately omitted from the bank. All 17,080 endpoint comparisons
pass, including the cases W = 0 and W = 1. Reproduce [WReach](Data/WReach.csv)
with `lake exe WReachStudy | cmp - Research/Data/WReach.csv`.
