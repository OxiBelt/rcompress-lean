# When one partial wave saves one charge

## A positive remainder

Take n > 0 and capacity k > 0. Write n=qk+t with
q=⌊(n−1)/k⌋ and 1 ≤ t ≤ k. For 0 ≤ f ≤ k, at most
one issue disappears when f items are removed. The cost
becomes q exactly when f ≥ t and q+1 otherwise. Using
n mod k as the threshold would allow an exact multiple to
save one issue without removing any items.

[ResidueShift](../RCompress/Algorithms/Waves/ResidueShift.lean) proves this by comparing against capacity qk and
bounding the price below by q. If a [suffix profile](DirectReverseCarry.md)
with room R receives the output of a paid run of n lanes,
its saving is precisely [t ≤ R]. Apply the identity with
f = min(k,R). The resulting combined charge above the
incoming and suffix baselines is ⌈(n−f)₊/k⌉.
This converts a postcondition on occupancy into an
arithmetic adjustment of the length.

## Controls

[DShiftStudy](../DShiftStudy.lean) tests capacities through 256, all shifts through
each capacity, several periods of small lengths and explicit
large arithmetic controls. 538,806 checks include 3,524 at
the exact threshold and 270,188 with a one-issue saving.
Reproduce [DShift](Data/DShift.csv) with `lake exe DShiftStudy | cmp - Research/Data/DShift.csv`. No large byte stream needs
materialization for the arithmetic checks.
