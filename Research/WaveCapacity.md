# Bounding the number of retained prices

## Constructive upper bound

For the menu of all depths from zero to R and width W = 2^R,
write n = qW + t with 0 ≤ t < W. Issue q full waves at depth R.
When t is positive, add one wave of width t and the least exponent
l(t) with t ≤ 2^l(t). Set l(0) = 0. The number of issues is the
minimum possible for width W.

[WaveCapacity](../RCompress/Algorithms/Waves/WaveCapacity.lean) proves `layout` from the success of the scalar reading.
Only the last slice requires a variable depth bound. `price`
gives the pair (ceil(n/W), qR+l(t)). Any nondominated schedule
has total stage count at most qR+l(t). Otherwise the fallback
would strictly dominate it. Distinct nondominated prices have
different stage counts. Therefore the **resident cost set at
this endpoint** needs at most 1+qR+l(t) labels. This does not
bound transient proposals, previous endpoints or traceback links.

## Tests and implementation

[WCapacityStudy](../WCapacityStudy.lean) checks six exponents, seventeen input lengths and four
trace patterns. For n = 64, width 32, the bound is 11 labels.
The unit-distance run reaches 11, distance two gives nine, the
literal program one and the mixed trace eight. Reproduce [WCapacity](Data/WCapacity.csv)
with `lake exe WCapacityStudy | cmp - Research/Data/WCapacity.csv`. At this point the attainment check is an experiment.

A fixed-size pool that must hold every prefix can use the largest
bound for its permitted length range, accounting separately for
the transient pool and predecessor storage. A smaller pool needs
an additional theorem or a checked fallback. The count assumes
one representative per distinct cost.
