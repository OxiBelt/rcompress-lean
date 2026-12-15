# Bounds on retained fixed-price distances

## Two independent finite alphabets

Consider the per-token [exact replacement filter](DirectMatchFilter.md)
at one output position and one match length. At width w, key
a distance d by min(w,d). Equal keys below w imply identical
distances. Equal keys at w give identical issue capacities.
One of the scalar fixed prices is no more expensive than the
other, so the survivors have distinct keys. Positive admitted
distances give the min(width,cap) bound.

When cap ≥ 2w−2, every steady capacity is w. For two copies
of the same length and fixed bit price, the farther distance
has at least as much initial room. Thus there is at most one
survivor per distance extra-bit width. [JointPruning](../RCompress/Formats/Deflate/JointPruning.lean) checks every
[distance band](../RCompress/Formats/Deflate/Tables.lean)
against the limit of thirteen extra bits. The inclusive
range zero through thirteen gives fourteen classes. This
does not bound the number of survivors of a weaker span
selector or a tariff with unrelated coding state.

## Controls and use

[FPruneStudy](../FPruneStudy.lean) makes all length-three distances through a prescribed
prefix available by repetition. It checks slot uniqueness,
and price uniqueness at saturation, at fourteen widths and
three history limits per width. 546 of 6,166 eligible edges
remain over 252 cases. The peak is six because the test
history reaches only 128 bytes. Reproduce [FPrune](Data/FPrune.csv) with `lake exe FPruneStudy | cmp - Research/Data/FPrune.csv`.
A bounded number of survivors does not imply a bounded
discovery cost. Next exploit structure before individual
length comparisons.
